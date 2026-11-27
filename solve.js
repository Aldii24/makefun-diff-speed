// High-speed exact drop-in implementation of makefun-diff 1.0.0.
// Uses an inline-assembled WebAssembly core covering the entire ASCII pipeline:
// - 64-bit SWAR single-pass JSON string unescaping + line offset scanning
// - 64-bit SWAR line scanning & i64-accelerated open-addressing line interning
// - Full two-level certified slack decomposition (Patience LIS, crossing pairs,
//   disjoint guarded gap lower bounds, mandatory split refinement, exact Myers)
// - 64-bit SWAR direct raw-patch and JSON-escaped patch formatting
// with exact pure-JS fallback for non-ASCII UTF-16 inputs and huge unsplit chunks.

import { openSync, fstatSync, readSync, closeSync } from 'node:fs';
import { getWasmCore } from './wasm-core.js';

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

// Reusable JS scratch buffers (for non-ASCII fallback & large-chunk JS fallback)
let scratchStartsA = new Int32Array(4096);
let scratchEndsA = new Int32Array(4096);
let scratchStartsB = new Int32Array(4096);
let scratchEndsB = new Int32Array(4096);
let scratchOpKind = new Uint8Array(512);
let scratchOpX = new Int32Array(512);
let scratchOpY = new Int32Array(512);

// Cached WASM memory views (invalidated only if memory.grow occurs)
let wasmCore = null;
let cachedBuf = null;
let cachedNodeBuf = null;
let cachedI32 = null;
let cachedU8 = null;

function ensureWasmMem(needBytes) {
  if (wasmCore === null) wasmCore = getWasmCore();
  const mem = wasmCore.memory;
  if (mem.buffer.byteLength < needBytes) {
    const pages = ((needBytes - mem.buffer.byteLength + 65535) >>> 16) + 32;
    mem.grow(pages);
  }
  if (cachedBuf !== mem.buffer) {
    cachedBuf = mem.buffer;
    cachedNodeBuf = Buffer.from(cachedBuf);
    cachedI32 = new Int32Array(cachedBuf);
    cachedU8 = new Uint8Array(cachedBuf);
  }
  return wasmCore.exports;
}

function align8(x) {
  return (x + 7) & ~7;
}

function ensureI32(arr, need) {
  if (arr.length >= need) return arr;
  let cap = arr.length || 64;
  while (cap < need) cap <<= 1;
  return new Int32Array(cap);
}

function ensureU8(arr, need) {
  if (arr.length >= need) return arr;
  let cap = arr.length || 64;
  while (cap < need) cap <<= 1;
  return new Uint8Array(cap);
}

// ============================================================================
// Core WASM solver + formatter for already-scanned ASCII lines in linear memory
// ============================================================================

function solveAndFormatWasm(
  wasm,
  pCtx,
  ptrA, pStartsA, n, lenA,
  ptrB, pStartsB, m, lenB,
  workBase,
  jsonMode,
  directOutPtr,
  directOutCap,
) {
  let i32 = cachedI32;
  const saBase = pStartsA >> 2;
  const sbBase = pStartsB >> 2;

  // Trim longest common prefix using WASM i64 eqBytes
  let prefix = 0;
  const minNM = n < m ? n : m;
  while (prefix < minNM) {
    const as = i32[saBase + prefix];
    const ae = i32[saBase + prefix + 1];
    const bs = i32[sbBase + prefix];
    const be = i32[sbBase + prefix + 1];
    const l = ae - as;
    if (l !== be - bs || !wasm.eqBytes(ptrA + as, ptrB + bs, l)) break;
    prefix++;
  }

  // Trim longest common suffix using WASM i64 eqBytes
  let suffix = 0;
  const maxSuf = minNM - prefix;
  while (suffix < maxSuf) {
    const ai = n - 1 - suffix;
    const bi = m - 1 - suffix;
    const as = i32[saBase + ai];
    const ae = i32[saBase + ai + 1];
    const bs = i32[sbBase + bi];
    const be = i32[sbBase + bi + 1];
    const l = ae - as;
    if (l !== be - bs || !wasm.eqBytes(ptrA + as, ptrB + bs, l)) break;
    suffix++;
  }

  const midN = n - prefix - suffix;
  const midM = m - prefix - suffix;
  const minMid = midN < midM ? midN : midM;

  let htSize = 64;
  const minHt = (midN << 1) + 16;
  while (htSize < minHt) htSize <<= 1;

  // Persistent arrays for this case
  const pAIds = workBase;
  const pBIds = align8(pAIds + (midN + 4) * 4);
  const pCntA = align8(pBIds + (midM + 4) * 4);
  const pCntB = align8(pCntA + (midN + 4) * 4);
  const maxCh = midN + midM + 4;
  const pChO = align8(pCntB + (midN + 4) * 4);
  const pChP = align8(pChO + maxCh * 4);
  const pChDels = align8(pChP + maxCh * 4);
  const pChIns = align8(pChDels + maxCh * 4);
  const scratchBase = align8(pChIns + maxCh * 4);

  // Region 1: internMiddle scratch
  const pHtId = scratchBase;
  const pHtHash = align8(pHtId + htSize * 4);
  const pIdStart = align8(pHtHash + htSize * 4);
  const pIdEnd = align8(pIdStart + (midN + 4) * 4);
  const pFirstPosA = align8(pIdEnd + (midN + 4) * 4);
  const internEnd = align8(pFirstPosA + (midN + 4) * 4);

  // Region 2: solveCertifiedWasm scratch (reuses scratchBase!)
  const pPosB = scratchBase;
  const pFlags = align8(pPosB + (midN + 4) * 4);
  const pTailsVal = align8(pFlags + midN + 16);
  const pTailsIdx = align8(pTailsVal + (minMid + 4) * 4);
  const pMatchA = align8(pTailsIdx + (minMid + 4) * 4);
  const pMatchB = align8(pMatchA + (minMid + 4) * 4);
  const pPrevM = align8(pMatchB + (minMid + 4) * 4);
  const pAncA = align8(pPrevM + (minMid + 4) * 4);
  const pAncB = align8(pAncA + (minMid + 4) * 4);
  const pLisUsed = align8(pAncB + (minMid + 4) * 4);
  const pOutMc = align8(pLisUsed + minMid + 16);
  const pSmallV = align8(pOutMc + 16);
  const pChunkVP = align8(pSmallV + 8192);
  const pChunkVC = align8(pChunkVP + 8192);
  const pChunkOff = align8(pChunkVC + 8192);
  const pOpKind = align8(pChunkOff + 4096);
  const pOpX = align8(pOpKind + 2048);
  const pOpY = align8(pOpX + 4096);
  const gSlots = minMid + 4;
  const pGX0 = align8(pOpY + 4096);
  const pGY0 = align8(pGX0 + gSlots * 4);
  const pGX1 = align8(pGY0 + gSlots * 4);
  const pGY1 = align8(pGX1 + gSlots * 4);
  const pGC = align8(pGY1 + gSlots * 4);
  const pGU = align8(pGC + gSlots * 4);
  const pGPot = align8(pGU + gSlots * 4);
  const pGLAnc = align8(pGPot + gSlots * 4);
  const pGRAnc = align8(pGLAnc + gSlots * 4);
  const pGW = align8(pGRAnc + gSlots * 4);
  const pTakeL = align8(pGW + gSlots * 4);
  const pTakeR = align8(pTakeL + gSlots * 4);
  const pWideId = align8(pTakeR + gSlots * 4);
  const pWideLo = align8(pWideId + gSlots * 4);
  const pWideHi = align8(pWideLo + gSlots * 4);
  const pNextFree = align8(pWideHi + gSlots * 4);
  const pSplitA = align8(pNextFree + gSlots * 4);
  const pSplitB = align8(pSplitA + gSlots * 4);
  const pSplitG = align8(pSplitB + gSlots * 4);
  // Keep pChunkTr last so its upper pages are never faulted unless a chunk has large d
  const pChunkTr = align8(pSplitG + gSlots * 4);
  const solveEnd = align8(pChunkTr + 2048 * 1024);

  ensureWasmMem(Math.max(internEnd, solveEnd));
  i32 = cachedI32;

  let numCh = 0;
  if (midN === 0 && midM === 0) {
    numCh = 0;
  } else if (midN === 0) {
    i32[pChO >> 2] = prefix;
    i32[pChP >> 2] = prefix;
    i32[pChDels >> 2] = 0;
    i32[pChIns >> 2] = midM;
    numCh = 1;
  } else if (midM === 0) {
    i32[pChO >> 2] = prefix;
    i32[pChP >> 2] = prefix;
    i32[pChDels >> 2] = midN;
    i32[pChIns >> 2] = 0;
    numCh = 1;
  } else {
    const maxId = wasm.internMiddle(
      ptrA, pStartsA, ptrB, pStartsB,
      prefix, midN, midM, htSize,
      pHtId, pHtHash, pIdStart, pIdEnd,
      pAIds, pBIds, pCntA, pCntB, pFirstPosA,
    );

    const cb = pCtx >> 2;
    i32[cb + 0] = pAIds;    i32[cb + 1] = midN;      i32[cb + 2] = pBIds;     i32[cb + 3] = midM;
    i32[cb + 4] = pCntA;    i32[cb + 5] = pCntB;     i32[cb + 6] = maxId;     i32[cb + 7] = prefix;
    i32[cb + 8] = pPosB;    i32[cb + 9] = pFlags;    i32[cb + 10] = pTailsVal; i32[cb + 11] = pTailsIdx;
    i32[cb + 12] = pMatchA; i32[cb + 13] = pMatchB;  i32[cb + 14] = pPrevM;   i32[cb + 15] = pAncA;
    i32[cb + 16] = pAncB;   i32[cb + 17] = pLisUsed; i32[cb + 18] = pOutMc;   i32[cb + 19] = pSmallV;
    i32[cb + 20] = pChunkVP; i32[cb + 21] = pChunkVC; i32[cb + 22] = pChunkOff; i32[cb + 23] = pOpKind;
    i32[cb + 24] = pOpX;    i32[cb + 25] = pOpY;     i32[cb + 26] = pChunkTr; i32[cb + 27] = pChO;
    i32[cb + 28] = pChP;    i32[cb + 29] = pChDels;  i32[cb + 30] = pChIns;   i32[cb + 31] = 0;
    i32[cb + 32] = pGX0;    i32[cb + 33] = pGY0;     i32[cb + 34] = pGX1;     i32[cb + 35] = pGY1;
    i32[cb + 36] = pGC;     i32[cb + 37] = pGU;      i32[cb + 38] = pGPot;    i32[cb + 39] = pGLAnc;
    i32[cb + 40] = pGRAnc;  i32[cb + 41] = pGW;      i32[cb + 42] = pTakeL;   i32[cb + 43] = pTakeR;
    i32[cb + 44] = pWideId; i32[cb + 45] = pWideLo;  i32[cb + 46] = pWideHi;  i32[cb + 47] = pNextFree;
    i32[cb + 48] = pSplitA; i32[cb + 49] = pSplitB;  i32[cb + 50] = pSplitG;

    numCh = wasm.solveCertifiedWasm(pCtx);
    if (numCh < 0) {
      // Exact fallback for huge unsplit chunks or low-LIS inputs
      const upperBound = i32[cb + 51] > 0 ? i32[cb + 51] : midN + midM;
      const aBase = pAIds >> 2;
      const bBase = pBIds >> 2;
      const subA = i32.subarray(aBase, aBase + midN);
      const subB = i32.subarray(bBase, bBase + midM);
      const tmpChanges = myersExactPrunedJs(subA, midN, subB, midM, upperBound);
      const chOB = pChO >> 2;
      const chPB = pChP >> 2;
      const chDB = pChDels >> 2;
      const chIB = pChIns >> 2;
      numCh = tmpChanges.length;
      for (let k = 0; k < numCh; k++) {
        const tc = tmpChanges[k];
        i32[chOB + k] = prefix + tc.o;
        i32[chPB + k] = prefix + tc.p;
        i32[chDB + k] = tc.dels;
        i32[chIB + k] = tc.ins;
      }
    } else if (i32[cb + 52] !== 0) {
      // Splice any oversized (>950-line) leaf chunks solved individually in JS
      const aBase = pAIds >> 2;
      const bBase = pBIds >> 2;
      const chOB = pChO >> 2;
      const chPB = pChP >> 2;
      const chDB = pChDels >> 2;
      const chIB = pChIns >> 2;
      const mergedO = [];
      const mergedP = [];
      const mergedD = [];
      const mergedI = [];
      const pushMerged = (o, p, dels, ins) => {
        const len = mergedO.length;
        if (len > 0 && mergedO[len - 1] + mergedD[len - 1] === o && mergedP[len - 1] + mergedI[len - 1] === p) {
          mergedD[len - 1] += dels;
          mergedI[len - 1] += ins;
        } else {
          mergedO.push(o); mergedP.push(p); mergedD.push(dels); mergedI.push(ins);
        }
      };
      for (let k = 0; k < numCh; k++) {
        const d = i32[chDB + k];
        const ins = i32[chIB + k];
        if (d < 0 || ins < 0) {
          const baseA = i32[chOB + k];
          const baseB = i32[chPB + k];
          const cn = -d;
          const cm = -ins;
          const subA = i32.subarray(aBase + baseA, aBase + baseA + cn);
          const subB = i32.subarray(bBase + baseB, bBase + baseB + cm);
          const tcList = myersExactPrunedJs(subA, cn, subB, cm, cn + cm);
          for (let j = 0; j < tcList.length; j++) {
            const tc = tcList[j];
            pushMerged(prefix + baseA + tc.o, prefix + baseB + tc.p, tc.dels, tc.ins);
          }
        } else {
          pushMerged(i32[chOB + k], i32[chPB + k], d, ins);
        }
      }
      numCh = mergedO.length;
      for (let k = 0; k < numCh; k++) {
        i32[chOB + k] = mergedO[k];
        i32[chPB + k] = mergedP[k];
        i32[chDB + k] = mergedD[k];
        i32[chIB + k] = mergedI[k];
      }
    }
  }

  // Region 3: compute tight upper bound on formatted hunk bytes so direct output rarely overflows
  let hunkRawBytes = 0;
  let hunkLines = 0;
  const chOB = pChO >> 2;
  const chPB = pChP >> 2;
  const chDB = pChDels >> 2;
  const chIB = pChIns >> 2;
  for (let k = 0; k < numCh; k++) {
    const o = i32[chOB + k];
    const p = i32[chPB + k];
    const d = i32[chDB + k];
    const ins = i32[chIB + k];
    const o0 = o > CONTEXT ? o - CONTEXT : 0;
    const o1 = o + d + CONTEXT < n ? o + d + CONTEXT : n;
    hunkRawBytes += (i32[saBase + o1] - i32[saBase + o0]) + (i32[sbBase + p + ins] - i32[sbBase + p]);
    hunkLines += (o1 - o0) + ins;
  }
  const pHunkBounds = scratchBase;
  const maxOutBytes = (jsonMode ? hunkRawBytes * 6 : hunkRawBytes) + hunkLines * 8 + numCh * 80 + 4096;
  const useDirect = directOutPtr > 0 && directOutCap >= maxOutBytes;
  const pOut = useDirect ? directOutPtr : align8(pHunkBounds + (maxCh * 2 + 4) * 4);
  const fmtEnd = useDirect
    ? align8(pHunkBounds + (maxCh * 2 + 4) * 4)
    : align8(pOut + maxOutBytes);
  ensureWasmMem(fmtEnd);

  const outLen = jsonMode
    ? wasm.formatPatchJson(
        ptrA, pStartsA, n, ptrB, pStartsB, m,
        pChO, pChP, pChDels, pChIns, numCh,
        pOut, pHunkBounds,
      )
    : wasm.formatPatch(
        ptrA, pStartsA, n, ptrB, pStartsB, m,
        pChO, pChP, pChDels, pChIns, numCh,
        pOut, pHunkBounds,
      );

  return { pOut, outLen, usedDirect: useDirect };
}

// ============================================================================
// WASM-accelerated fast path for run({ old, new })
// ============================================================================

function runWasmAscii(oldText, newText) {
  const lenA = oldText.length;
  const lenB = newText.length;
  const pCtx = 64;
  const ptrA = 320;
  const ptrB = align8(ptrA + lenA + 16);
  const pStartsA = align8(ptrB + lenB + 16);
  const scanNeed = pStartsA + (lenA + lenB + 64) * 4;
  const wasm = ensureWasmMem(Math.max(scanNeed, 24 * 1024 * 1024));

  if (
    cachedNodeBuf.write(oldText, ptrA, lenA + 4, 'utf8') !== lenA ||
    cachedNodeBuf.write(newText, ptrB, lenB + 4, 'utf8') !== lenB
  ) {
    return null;
  }

  const n = wasm.scanLines(ptrA, lenA, pStartsA);
  const pStartsB = align8(pStartsA + (n + 2) * 4);
  const m = wasm.scanLines(ptrB, lenB, pStartsB);
  const workBase = align8(pStartsB + (m + 2) * 4);

  const { pOut, outLen } = solveAndFormatWasm(
    wasm, pCtx,
    ptrA, pStartsA, n, lenA,
    ptrB, pStartsB, m, lenB,
    workBase, false, 0, 0,
  );
  return cachedNodeBuf.toString('latin1', pOut, pOut + outLen);
}

// ============================================================================
// Zero-JSON.parse / Zero-JSON.stringify WASM fast path for cases.json buffers
// ============================================================================

function skipWs(buf, pos, end) {
  while (pos < end) {
    const b = buf[pos];
    if (b === 32 || b === 10 || b === 13 || b === 9) pos++;
    else break;
  }
  return pos;
}

function skipJsonString(buf, pos, end) {
  if (pos >= end || buf[pos] !== 34) return -1;
  pos++;
  while (pos < end) {
    const b = buf[pos++];
    if (b === 34) return pos;
    if (b === 92) {
      if (pos >= end) return -1;
      pos++;
    } else if (b < 32) {
      return -1;
    }
  }
  return -1;
}

function skipJsonValue(buf, pos, end) {
  pos = skipWs(buf, pos, end);
  if (pos >= end) return -1;
  const b = buf[pos];
  if (b === 34) return skipJsonString(buf, pos, end);
  if (b === 123) { // '{'
    pos = skipWs(buf, pos + 1, end);
    if (pos < end && buf[pos] === 125) return pos + 1;
    while (pos < end) {
      pos = skipJsonString(buf, pos, end);
      if (pos < 0) return -1;
      pos = skipWs(buf, pos, end);
      if (pos >= end || buf[pos] !== 58) return -1;
      pos = skipJsonValue(buf, pos + 1, end);
      if (pos < 0) return -1;
      pos = skipWs(buf, pos, end);
      if (pos >= end) return -1;
      if (buf[pos] === 44) { pos = skipWs(buf, pos + 1, end); continue; }
      if (buf[pos] === 125) return pos + 1;
      return -1;
    }
    return -1;
  }
  if (b === 91) { // '['
    pos = skipWs(buf, pos + 1, end);
    if (pos < end && buf[pos] === 93) return pos + 1;
    while (pos < end) {
      pos = skipJsonValue(buf, pos, end);
      if (pos < 0) return -1;
      pos = skipWs(buf, pos, end);
      if (pos >= end) return -1;
      if (buf[pos] === 44) { pos = skipWs(buf, pos + 1, end); continue; }
      if (buf[pos] === 93) return pos + 1;
      return -1;
    }
    return -1;
  }
  // number, true, false, null
  while (pos < end) {
    const c = buf[pos];
    if (c === 44 || c === 125 || c === 93 || c === 32 || c === 10 || c === 13 || c === 9) break;
    pos++;
  }
  return pos;
}

// Match an unescaped JSON key at pos; returns position after closing '"' or -1.
function matchKey(buf, pos, end, key) {
  const klen = key.length;
  if (pos + klen + 2 > end || buf[pos] !== 34 || buf[pos + klen + 1] !== 34) return -1;
  for (let i = 0; i < klen; i++) {
    if (buf[pos + 1 + i] !== key.charCodeAt(i)) return -1;
  }
  return pos + klen + 2;
}

function runCasesJsonInWasm(wasm, pRaw, rawLen) {
  const pCtx = 64;
  const pMeta = 320;
  const pOutArr = align8(pRaw + rawLen + 64);
  const outArrCap = Math.max(Math.min(rawLen, 4 * 1024 * 1024) + 524288, 2 * 1024 * 1024);
  const pStartsSlot0 = align8(pOutArr + outArrCap);
  const slotMaxLines = 65534;
  const slotBytes = (slotMaxLines + 2) * 4; // 256 KiB fixed hot starts slot
  const pStartsSlot1 = align8(pStartsSlot0 + slotBytes);
  const ptrStr0 = align8(pStartsSlot1 + slotBytes);

  // Reserve enough memory up-front so typical inputs never trigger mem.grow
  ensureWasmMem(Math.max(ptrStr0 + rawLen + 64, 24 * 1024 * 1024));
  let rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);

  let pos = skipWs(rawBuf, 0, rawLen);
  if (pos >= rawLen || rawBuf[pos] !== 91) return null; // '['
  pos = skipWs(rawBuf, pos + 1, rawLen);
  if (pos < rawLen && rawBuf[pos] === 93) {
    pos = skipWs(rawBuf, pos + 1, rawLen);
    return pos === rawLen ? new Uint8Array([91, 93]) : null;
  }

  let outCursor = 0;
  let flushedChunks = null;
  const writeByte = (b) => {
    if (outCursor >= outArrCap) {
      if (flushedChunks === null) flushedChunks = [];
      flushedChunks.push(cachedU8.slice(pOutArr, pOutArr + outCursor));
      outCursor = 0;
    }
    cachedU8[pOutArr + outCursor++] = b;
  };
  const writeAscii = (s) => {
    if (outCursor + s.length > outArrCap) {
      if (flushedChunks === null) flushedChunks = [];
      flushedChunks.push(cachedU8.slice(pOutArr, pOutArr + outCursor));
      outCursor = 0;
    }
    for (let i = 0; i < s.length; i++) cachedU8[pOutArr + outCursor++] = s.charCodeAt(i);
  };

  writeByte(91); // '['
  let caseIdx = 0;

  while (pos < rawLen) {
    if (rawBuf[pos] !== 123) return null; // '{'
    pos = skipWs(rawBuf, pos + 1, rawLen);

    let gotOld = false;
    let gotNew = false;
    let ptrA = 0, pStartsA = 0, n = 0, lenA = 0;
    let ptrB = 0, pStartsB = 0, m = 0, lenB = 0;
    let nextStrPtr = ptrStr0;
    let strSlotIdx = 0;

    while (pos < rawLen && rawBuf[pos] !== 125) {
      const kAfterInput = matchKey(rawBuf, pos, rawLen, 'input');
      if (kAfterInput >= 0) {
        pos = skipWs(rawBuf, kAfterInput, rawLen);
        if (pos >= rawLen || rawBuf[pos] !== 58) return null;
        pos = skipWs(rawBuf, pos + 1, rawLen);
        if (pos >= rawLen || rawBuf[pos] !== 123) return null;
        pos = skipWs(rawBuf, pos + 1, rawLen);

        while (pos < rawLen && rawBuf[pos] !== 125) {
          const kOld = matchKey(rawBuf, pos, rawLen, 'old');
          const kNew = kOld < 0 ? matchKey(rawBuf, pos, rawLen, 'new') : -1;
          if (kOld >= 0 || kNew >= 0) {
            pos = skipWs(rawBuf, kOld >= 0 ? kOld : kNew, rawLen);
            if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipWs(rawBuf, pos + 1, rawLen);
            if (pos >= rawLen || rawBuf[pos] !== 34) return null;

            const rem = rawLen - pos;
            const ptrDst = nextStrPtr;
            let pStartsDst = strSlotIdx === 0 ? pStartsSlot0 : pStartsSlot1;
            ensureWasmMem(ptrDst + rem + 64);
            rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);
            const metaBase = pMeta >> 2;
            cachedI32[metaBase] = slotMaxLines;

            let lineCount = wasm.unescapeJsonAndScan(pRaw, pos, rawLen, ptrDst, pStartsDst, pMeta);
            if (lineCount === -2) {
              // File has >= 65,534 lines: retry with unbounded dynamic starts buffer
              pStartsDst = align8(ptrDst + rem + 64);
              ensureWasmMem(pStartsDst + ((rem >>> 1) + 16) * 4 + 64);
              rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);
              cachedI32[metaBase] = 0;
              lineCount = wasm.unescapeJsonAndScan(pRaw, pos, rawLen, ptrDst, pStartsDst, pMeta);
              if (lineCount < 0) return null;
              nextStrPtr = align8(pStartsDst + (lineCount + 2) * 4);
            } else {
              if (lineCount < 0) return null; // non-ASCII or \uXXXX -> fallback to JSON.parse
              const dstLen = cachedI32[metaBase + 1];
              nextStrPtr = align8(ptrDst + dstLen + 64);
            }

            pos = cachedI32[metaBase];
            const dstLen = cachedI32[metaBase + 1];
            strSlotIdx++;
            if (kOld >= 0) {
              ptrA = ptrDst; pStartsA = pStartsDst; n = lineCount; lenA = dstLen; gotOld = true;
            } else {
              ptrB = ptrDst; pStartsB = pStartsDst; m = lineCount; lenB = dstLen; gotNew = true;
            }
          } else {
            const kEnd = skipJsonString(rawBuf, pos, rawLen);
            if (kEnd < 0) return null;
            for (let q = pos + 1; q < kEnd - 1; q++) if (rawBuf[q] === 92) return null;
            pos = skipWs(rawBuf, kEnd, rawLen);
            if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipJsonValue(rawBuf, pos + 1, rawLen);
            if (pos < 0) return null;
          }
          pos = skipWs(rawBuf, pos, rawLen);
          if (pos < rawLen && rawBuf[pos] === 44) {
            pos = skipWs(rawBuf, pos + 1, rawLen);
            continue;
          }
          if (pos < rawLen && rawBuf[pos] === 125) break;
          return null;
        }
        if (pos >= rawLen || rawBuf[pos] !== 125) return null;
        pos++; // consume '}' of input
      } else {
        const kEnd = skipJsonString(rawBuf, pos, rawLen);
        if (kEnd < 0) return null;
        for (let q = pos + 1; q < kEnd - 1; q++) if (rawBuf[q] === 92) return null;
        pos = skipWs(rawBuf, kEnd, rawLen);
        if (pos >= rawLen || rawBuf[pos] !== 58) return null;
        pos = skipJsonValue(rawBuf, pos + 1, rawLen);
        if (pos < 0) return null;
      }

      pos = skipWs(rawBuf, pos, rawLen);
      if (pos < rawLen && rawBuf[pos] === 44) {
        pos = skipWs(rawBuf, pos + 1, rawLen);
        continue;
      }
      if (pos < rawLen && rawBuf[pos] === 125) break;
      return null;
    }

    if (pos >= rawLen || rawBuf[pos] !== 125 || !gotOld || !gotNew) return null;
    pos++; // consume '}' of case

    if (caseIdx > 0) writeByte(44); // ','

    if (lenA === lenB && wasm.eqBytes(ptrA, ptrB, lenA)) {
      writeAscii(`"${FORMAT} old=${n} new=${n} hunks=0 deleted=0 inserted=0\\n"`);
    } else {
      const res = solveAndFormatWasm(
        wasm, pCtx,
        ptrA, pStartsA, n, lenA,
        ptrB, pStartsB, m, lenB,
        nextStrPtr, true,
        pOutArr + outCursor,
        outArrCap - outCursor,
      );
      rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);
      if (res.usedDirect) {
        outCursor += res.outLen;
      } else {
        if (flushedChunks === null) flushedChunks = [];
        if (outCursor > 0) {
          flushedChunks.push(cachedU8.slice(pOutArr, pOutArr + outCursor));
          outCursor = 0;
        }
        flushedChunks.push(cachedU8.slice(res.pOut, res.pOut + res.outLen));
      }
    }

    caseIdx++;
    pos = skipWs(rawBuf, pos, rawLen);
    if (pos < rawLen && rawBuf[pos] === 44) {
      pos = skipWs(rawBuf, pos + 1, rawLen);
      continue;
    }
    if (pos < rawLen && rawBuf[pos] === 93) {
      pos = skipWs(rawBuf, pos + 1, rawLen);
      if (pos !== rawLen) return null;
      break;
    }
    return null;
  }

  writeByte(93); // ']'

  if (flushedChunks === null) {
    return cachedU8.subarray(pOutArr, pOutArr + outCursor);
  }
  if (outCursor > 0) flushedChunks.push(cachedU8.slice(pOutArr, pOutArr + outCursor));
  return Buffer.concat(flushedChunks);
}

export function runCasesJsonBuffer(rawBuf) {
  const rawLen = rawBuf.length;
  const pRaw = 384;
  const wasm = ensureWasmMem(Math.max(pRaw + rawLen + 64, 24 * 1024 * 1024));
  cachedU8.set(rawBuf, pRaw);
  return runCasesJsonInWasm(wasm, pRaw, rawLen);
}

export function runCasesJsonFile(filePath) {
  const fd = openSync(filePath, 'r');
  let rawLen = 0;
  const pRaw = 384;
  let wasm;
  try {
    rawLen = fstatSync(fd).size;
    wasm = ensureWasmMem(Math.max(pRaw + rawLen + 64, 24 * 1024 * 1024));
    let got = 0;
    while (got < rawLen) {
      const n = readSync(fd, cachedU8, pRaw + got, rawLen - got, got);
      if (n <= 0) break;
      got += n;
    }
    if (got !== rawLen) return null;
  } finally {
    closeSync(fd);
  }
  return runCasesJsonInWasm(wasm, pRaw, rawLen);
}

// ============================================================================
// Pure-JS exact pruned Myers fallback (used for large unsplit chunks & UTF-16)
// ============================================================================

function myersExactPrunedJs(aIds, n, bIds, m, upperBound) {
  if (n === 0 && m === 0) return [];
  if (n === 0) return [{ o: 0, p: 0, dels: 0, ins: m }];
  if (m === 0) return [{ o: 0, p: 0, dels: n, ins: 0 }];

  const unmA = new Int32Array(n + 1);
  for (let i = n - 1, acc = 0; i >= 0; i--) {
    if (aIds[i] < 0) acc++;
    unmA[i] = acc;
  }
  const unmB = new Int32Array(m + 1);
  for (let j = m - 1, acc = 0; j >= 0; j--) {
    if (bIds[j] < 0) acc++;
    unmB[j] = acc;
  }

  const maxEdit = Math.min(n + m, upperBound);
  const offset = maxEdit + 1;
  const size = 2 * maxEdit + 3;
  let VPrev = new Int32Array(size);
  let VCurr = new Int32Array(size);
  VPrev.fill(-1);
  VCurr.fill(-1);

  const traceKLo = new Int32Array(maxEdit + 1);
  const traceOff = new Int32Array(maxEdit + 1);
  let traceCap = Math.max(65536, maxEdit * 64);
  let traceBuf = new Int32Array(traceCap);
  let traceLen = 0;

  let x0 = 0;
  while (x0 < n && x0 < m && aIds[x0] === bIds[x0]) x0++;
  if (x0 >= n && x0 >= m) return [];

  VPrev[offset] = x0;
  traceKLo[0] = 0;
  traceOff[0] = 0;
  traceBuf[0] = x0;
  traceLen = 1;

  let prevKLo = 0;
  let prevKHi = 0;
  const delta = n - m;
  let finalD = -1;

  for (let d = 1; d <= maxEdit; d++) {
    const remBudget = upperBound - d;
    let kLo = prevKLo - 1;
    let kHi = prevKHi + 1;
    const boundLo = delta - remBudget;
    const boundHi = delta + remBudget;
    if (kLo < boundLo) kLo = boundLo;
    if (kHi > boundHi) kHi = boundHi;
    if (((kLo ^ d) & 1) !== 0) kLo++;
    if (((kHi ^ d) & 1) !== 0) kHi--;
    if (kLo > kHi) break;

    let nextLo = 1e9;
    let nextHi = -1e9;

    for (let k = kLo; k <= kHi; k += 2) {
      const idx = offset + k;
      const remX = k - 1 >= prevKLo && k - 1 <= prevKHi ? VPrev[idx - 1] : -1;
      const addX = k + 1 >= prevKLo && k + 1 <= prevKHi ? VPrev[idx + 1] : -1;
      const canRemove = remX >= 0 && remX < n;
      const canAdd = addX >= 0 && addX - k - 1 < m;
      if (!canRemove && !canAdd) { VCurr[idx] = -1; continue; }

      const byDel = canRemove ? remX + 1 : -1;
      const byIns = canAdd ? addX : -1;
      let x = byDel >= byIns ? byDel : byIns;
      let y = x - k;
      while (x < n && y < m && aIds[x] === bIds[y]) { x++; y++; }

      if (x >= n && y >= m) {
        VCurr[idx] = x;
        if (k < nextLo) nextLo = k;
        if (k > nextHi) nextHi = k;
        finalD = d;
        break;
      }

      const uA = unmA[x];
      const uB = unmB[y];
      const diff = (n - x - uA) - (m - y - uB);
      const h = uA + uB + (diff >= 0 ? diff : -diff);
      if (d + h > upperBound) { VCurr[idx] = -1; continue; }

      VCurr[idx] = x;
      if (k < nextLo) nextLo = k;
      if (k > nextHi) nextHi = k;
    }

    if (nextLo > nextHi) break;
    const saveSlots = ((nextHi - nextLo) >> 1) + 1;
    if (traceLen + saveSlots > traceCap) {
      while (traceLen + saveSlots > traceCap) traceCap <<= 1;
      const nb = new Int32Array(traceCap);
      nb.set(traceBuf.subarray(0, traceLen));
      traceBuf = nb;
    }
    traceKLo[d] = nextLo;
    traceOff[d] = traceLen;
    for (let k = nextLo; k <= nextHi; k += 2) traceBuf[traceLen++] = VCurr[offset + k];

    for (let k = prevKLo; k <= prevKHi; k += 2) VPrev[offset + k] = -1;
    const tmp = VPrev; VPrev = VCurr; VCurr = tmp;
    prevKLo = nextLo; prevKHi = nextHi;
    if (finalD !== -1) break;
  }

  if (finalD === -1) throw new Error('makefun-diff: pruned search did not reach end');

  scratchOpKind = ensureU8(scratchOpKind, finalD);
  scratchOpX = ensureI32(scratchOpX, finalD);
  scratchOpY = ensureI32(scratchOpY, finalD);
  const opKind = scratchOpKind;
  const opX = scratchOpX;
  const opY = scratchOpY;

  let k = delta;
  for (let d = finalD; d >= 1; d--) {
    const pLo = traceKLo[d - 1];
    const pOff = traceOff[d - 1];
    const pEnd = d === 1 ? traceOff[1] : traceOff[d];
    const pHi = pLo + ((pEnd - pOff - 1) << 1);
    const kDel = k - 1;
    const kIns = k + 1;
    const remX = kDel >= pLo && kDel <= pHi ? traceBuf[pOff + ((kDel - pLo) >> 1)] : -1;
    const addX = kIns >= pLo && kIns <= pHi ? traceBuf[pOff + ((kIns - pLo) >> 1)] : -1;
    const canRemove = remX >= 0 && remX < n;
    const canAdd = addX >= 0 && addX - k - 1 < m;
    const byDel = canRemove ? remX + 1 : -1;
    const byIns = canAdd ? addX : -1;
    if (byDel >= byIns) {
      opKind[d - 1] = 0; opX[d - 1] = remX; opY[d - 1] = remX - kDel; k = kDel;
    } else {
      opKind[d - 1] = 1; opX[d - 1] = addX; opY[d - 1] = addX - kIns; k = kIns;
    }
  }

  const changes = [];
  for (let i = 0; i < finalD; i++) {
    const kind = opKind[i];
    const ox = opX[i];
    const oy = opY[i];
    const prev = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (prev !== undefined && prev.o + prev.dels === ox && prev.p + prev.ins === oy) {
      if (kind === 0) prev.dels++;
      else prev.ins++;
    } else {
      changes.push({ o: ox, p: oy, dels: kind === 0 ? 1 : 0, ins: kind === 1 ? 1 : 0 });
    }
  }
  return changes;
}

function scanLinesJs(text, isA) {
  const len = text.length;
  let starts = isA ? scratchStartsA : scratchStartsB;
  let ends = isA ? scratchEndsA : scratchEndsB;
  let cap = starts.length;
  let count = 0;
  let pos = 0;
  while (pos < len) {
    const nl = text.indexOf('\n', pos);
    const end = nl === -1 ? len : nl + 1;
    if (count === cap) {
      cap <<= 1;
      const ns = new Int32Array(cap);
      const ne = new Int32Array(cap);
      ns.set(starts); ne.set(ends);
      starts = ns; ends = ne;
    }
    starts[count] = pos; ends[count] = end;
    count++; pos = end;
  }
  if (isA) { scratchStartsA = starts; scratchEndsA = ends; }
  else { scratchStartsB = starts; scratchEndsB = ends; }
  return { starts, ends, count };
}

function runUnicodeFallback(oldText, newText) {
  const aScan = scanLinesJs(oldText, true);
  const bScan = scanLinesJs(newText, false);
  const n = aScan.count, m = bScan.count;
  const aS = aScan.starts, aE = aScan.ends, bS = bScan.starts, bE = bScan.ends;

  let prefix = 0;
  const minNM = n < m ? n : m;
  while (prefix < minNM && oldText.slice(aS[prefix], aE[prefix]) === newText.slice(bS[prefix], bE[prefix])) prefix++;
  let suffix = 0;
  const maxSuf = minNM - prefix;
  while (suffix < maxSuf && oldText.slice(aS[n - 1 - suffix], aE[n - 1 - suffix]) === newText.slice(bS[m - 1 - suffix], bE[m - 1 - suffix])) suffix++;

  const midN = n - prefix - suffix;
  const midM = m - prefix - suffix;
  let changes;
  if (midN === 0) changes = [{ o: 0, p: 0, dels: 0, ins: midM }];
  else if (midM === 0) changes = [{ o: 0, p: 0, dels: midN, ins: 0 }];
  else {
    const map = new Map();
    let nextId = 1;
    const aIds = new Int32Array(midN);
    const bIds = new Int32Array(midM);
    for (let i = 0; i < midN; i++) {
      const s = oldText.slice(aS[prefix + i], aE[prefix + i]);
      let id = map.get(s);
      if (id === undefined) { id = nextId++; map.set(s, id); }
      aIds[i] = id;
    }
    const cntB = new Int32Array(nextId + 1);
    for (let j = 0; j < midM; j++) {
      const id = map.get(newText.slice(bS[prefix + j], bE[prefix + j]));
      if (id !== undefined) { bIds[j] = id; cntB[id]++; }
      else bIds[j] = -2;
    }
    for (let i = 0; i < midN; i++) if (cntB[aIds[i]] === 0) aIds[i] = -1;
    changes = myersExactPrunedJs(aIds, midN, bIds, midM, midN + midM);
  }

  let deleted = 0, inserted = 0;
  for (let i = 0; i < changes.length; i++) {
    changes[i].o += prefix; changes[i].p += prefix;
    deleted += changes[i].dels; inserted += changes[i].ins;
  }
  const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i];
    if (hunks.length > 0) {
      const h = hunks[hunks.length - 1];
      const prev = h[h.length - 1];
      if (c.o - (prev.o + prev.dels) <= 2 * CONTEXT) { h.push(c); continue; }
    }
    hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  const oldBare = n > 0 && oldText.charCodeAt(aE[n - 1] - 1) !== 10 ? n - 1 : -1;
  const newBare = m > 0 && newText.charCodeAt(bE[m - 1] - 1) !== 10 ? m - 1 : -1;
  for (let hi = 0; hi < hunks.length; hi++) {
    const h = hunks[hi];
    const first = h[0], last = h[h.length - 1];
    const oldStart = first.o > CONTEXT ? first.o - CONTEXT : 0;
    const newStart = first.p - (first.o - oldStart);
    const remOld = n - (last.o + last.dels);
    const after = remOld < CONTEXT ? remOld : CONTEXT;
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = 0; ci < h.length; ci++) {
      const c = h[ci];
      for (; at < c.o; at++) out.push(at === oldBare ? '=' + oldText.slice(aS[at], aE[at]) + '\n%\n' : '=' + oldText.slice(aS[at], aE[at]));
      for (let i = 0; i < c.dels; i++) { const idx = c.o + i; out.push(idx === oldBare ? '-' + oldText.slice(aS[idx], aE[idx]) + '\n%\n' : '-' + oldText.slice(aS[idx], aE[idx])); }
      for (let i = 0; i < c.ins; i++) { const idx = c.p + i; out.push(idx === newBare ? '+' + newText.slice(bS[idx], bE[idx]) + '\n%\n' : '+' + newText.slice(bS[idx], bE[idx])); }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(at === oldBare ? '=' + oldText.slice(aS[at], aE[at]) + '\n%\n' : '=' + oldText.slice(aS[at], aE[at]));
  }
  return out.join('');
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const oldText = input.old;
  const newText = input.new;

  if (oldText === newText) {
    let n = 0;
    const len = oldText.length;
    if (len > 0) {
      let pos = 0;
      while (pos < len) {
        const nl = oldText.indexOf('\n', pos);
        n++;
        if (nl === -1) break;
        pos = nl + 1;
      }
    }
    return `${FORMAT} old=${n} new=${n} hunks=0 deleted=0 inserted=0\n`;
  }

  const wasmRes = runWasmAscii(oldText, newText);
  if (wasmRes !== null) return wasmRes;
  return runUnicodeFallback(oldText, newText);
}
