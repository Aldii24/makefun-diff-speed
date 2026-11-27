// High-speed exact drop-in implementation of makefun-diff 1.0.0.
// Uses an inline-assembled WebAssembly core (64-bit SWAR line scanning, i64-accelerated
// line interning, Patience LIS, exact Myers kernels, memory.copy patch formatting)
// paired with two-level certified slack-based exact decomposition, with full JS fallback
// for non-ASCII UTF-16 inputs and large unsplit chunks.

import { getWasmCore } from './wasm-core.js';

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

// Bitmask flags per interned line ID
const F_UNIQ = 1;
const F_IN_LIS = 2;
const F_PAIRED = 4;
const F_WIDE_NL = 8;

// Reusable JS scratch buffers (for gap bookkeeping & non-ASCII fallback)
let gX0 = new Int32Array(2048);
let gY0 = new Int32Array(2048);
let gX1 = new Int32Array(2048);
let gY1 = new Int32Array(2048);
let gC = new Int32Array(2048);
let gU = new Int32Array(2048);
let gPot = new Int32Array(2048);
let gLAnc = new Int32Array(2048);
let gRAnc = new Int32Array(2048);
let gW = new Int32Array(2048);

let scratchStartsA = new Int32Array(4096);
let scratchEndsA = new Int32Array(4096);
let scratchStartsB = new Int32Array(4096);
let scratchEndsB = new Int32Array(4096);
let scratchV = new Int32Array(2048);
let scratchChunkVP = new Int32Array(1024);
let scratchChunkVC = new Int32Array(1024);
let scratchChunkTrace = new Int32Array(16384);
let scratchChunkOff = new Int32Array(512);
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
    const pages = ((needBytes - mem.buffer.byteLength + 65535) >>> 16) + 16;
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

function growGaps(need) {
  let cap = gX0.length;
  while (cap < need) cap <<= 1;
  const grow = (old) => {
    const n = new Int32Array(cap);
    n.set(old);
    return n;
  };
  gX0 = grow(gX0);
  gY0 = grow(gY0);
  gX1 = grow(gX1);
  gY1 = grow(gY1);
  gC = grow(gC);
  gU = grow(gU);
  gPot = grow(gPot);
  gLAnc = grow(gLAnc);
  gRAnc = grow(gRAnc);
  gW = grow(gW);
}

// ============================================================================
// WASM-accelerated fast path (for all ASCII inputs, 100% exact)
// ============================================================================

function runWasmAscii(oldText, newText) {
  const lenA = oldText.length;
  const lenB = newText.length;

  // Conservative upper bound for initial scanLines region:
  const ptrA = 64;
  const ptrB = align8(ptrA + lenA + 16);
  const pStartsA = align8(ptrB + lenB + 16);
  const scanNeed = pStartsA + (lenA + lenB + 64) * 4;
  const wasm = ensureWasmMem(Math.max(scanNeed, 16 * 1024 * 1024));

  // Single-pass ASCII validation + copy into WASM linear memory:
  // If any character >= 128 exists, UTF-8 byte length > str.length, so writing
  // with limit str.length + 4 returns !== str.length (falling back to UTF-16 JS).
  if (
    cachedNodeBuf.write(oldText, ptrA, lenA + 4, 'utf8') !== lenA ||
    cachedNodeBuf.write(newText, ptrB, lenB + 4, 'utf8') !== lenB
  ) {
    return null;
  }

  const n = wasm.scanLines(ptrA, lenA, pStartsA);
  const pStartsB = align8(pStartsA + (n + 2) * 4);
  const m = wasm.scanLines(ptrB, lenB, pStartsB);

  const i32 = cachedI32;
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

  // Lay out interning + solving + formatting buffers right after pStartsB
  const afterStarts = align8(pStartsB + (m + 2) * 4);
  let htSize = 64;
  const minHt = (midN << 1) + 16;
  while (htSize < minHt) htSize <<= 1;

  // Persistent arrays needed across solving & formatting:
  const pAIds = afterStarts;
  const pBIds = align8(pAIds + (midN + 4) * 4);
  const pCntA = align8(pBIds + (midM + 4) * 4);
  const pCntB = align8(pCntA + (midN + 4) * 4);
  // Output change-run arrays (worst case midN + midM + 2 change runs)
  const maxCh = midN + midM + 4;
  const pChO = align8(pCntB + (midN + 4) * 4);
  const pChP = align8(pChO + maxCh * 4);
  const pChDels = align8(pChP + maxCh * 4);
  const pChIns = align8(pChDels + maxCh * 4);
  const scratchBase = align8(pChIns + maxCh * 4);

  // Scratch region 1 (for internMiddle): htId, htHash, idStart, idEnd, firstPosA
  const pHtId = scratchBase;
  const pHtHash = align8(pHtId + htSize * 4);
  const pIdStart = align8(pHtHash + htSize * 4);
  const pIdEnd = align8(pIdStart + (midN + 4) * 4);
  const pFirstPosA = align8(pIdEnd + (midN + 4) * 4);
  const internEnd = align8(pFirstPosA + (midN + 4) * 4);

  // Scratch region 2 (reuses scratchBase after internMiddle!):
  // posB, flags, tailsVal, tailsIdx, matchA, matchB, prevMatch, ancA, ancB, lisUsed,
  // smallV (4KB), chunkVP (4KB), chunkVC (4KB), chunkOff (4KB), opKind/X/Y (4KB), chunkTrace (600KB)
  const pPosB = scratchBase;
  const pFlags = align8(pPosB + (midN + 4) * 4);
  const pTailsVal = align8(pFlags + midN + 16);
  const pTailsIdx = align8(pTailsVal + (minNM + 4) * 4);
  const pMatchA = align8(pTailsIdx + (minNM + 4) * 4);
  const pMatchB = align8(pMatchA + (minNM + 4) * 4);
  const pPrevMatch = align8(pMatchB + (minNM + 4) * 4);
  const pAncA = align8(pPrevMatch + (minNM + 4) * 4);
  const pAncB = align8(pAncA + (minNM + 4) * 4);
  const pLisUsed = align8(pAncB + (minNM + 4) * 4);
  const pOutMc = align8(pLisUsed + minNM + 16);
  const pSmallV = align8(pOutMc + 16);
  const pChunkVP = align8(pSmallV + 4096);
  const pChunkVC = align8(pChunkVP + 4096);
  const pChunkOff = align8(pChunkVC + 4096);
  const pOpKind = align8(pChunkOff + 4096);
  const pOpX = align8(pOpKind + 2048);
  const pOpY = align8(pOpX + 4096);
  const pChunkTrace = align8(pOpY + 4096);
  const solveEnd = align8(pChunkTrace + 600 * 1024);

  // Scratch region 3 (reuses scratchBase after solving, for formatPatch!):
  // pHunkBounds + pOut (worst-case patch <= lenA + lenB + 32 * (n + m) + 4096)
  const pHunkBounds = scratchBase;
  const pOut = align8(pHunkBounds + (maxCh * 2 + 4) * 4);
  const maxOutBytes = lenA + lenB + (n + m) * 20 + 8192;
  const fmtEnd = align8(pOut + maxOutBytes);

  const totalNeed = Math.max(internEnd, solveEnd, fmtEnd);
  ensureWasmMem(totalNeed);
  const memI32 = cachedI32;
  const memU8 = cachedU8;

  const chOBase = pChO >> 2;
  const chPBase = pChP >> 2;
  const chDBase = pChDels >> 2;
  const chIBase = pChIns >> 2;
  let numCh = 0;

  const pushCh = (o, p, dels, ins) => {
    if (numCh > 0) {
      const last = numCh - 1;
      if (memI32[chOBase + last] + memI32[chDBase + last] === o && memI32[chPBase + last] + memI32[chIBase + last] === p) {
        memI32[chDBase + last] += dels;
        memI32[chIBase + last] += ins;
        return;
      }
    }
    memI32[chOBase + numCh] = o;
    memI32[chPBase + numCh] = p;
    memI32[chDBase + numCh] = dels;
    memI32[chIBase + numCh] = ins;
    numCh++;
  };

  if (midN === 0) {
    pushCh(prefix, prefix, 0, midM);
  } else if (midM === 0) {
    pushCh(prefix, prefix, midN, 0);
  } else {
    const maxId = wasm.internMiddle(
      ptrA, pStartsA, ptrB, pStartsB,
      prefix, midN, midM, htSize,
      pHtId, pHtHash, pIdStart, pIdEnd,
      pAIds, pBIds, pCntA, pCntB, pFirstPosA,
    );

    const aBase = pAIds >> 2;
    const bBase = pBIds >> 2;
    const cntABase = pCntA >> 2;
    const cntBBase = pCntB >> 2;

    const solveChunkWasm = (baseA, cn, baseB, cm) => {
      // Trim common prefix
      let pre = 0;
      while (pre < cn && pre < cm && memI32[aBase + baseA + pre] === memI32[bBase + baseB + pre]) pre++;
      baseA += pre;
      baseB += pre;
      cn -= pre;
      cm -= pre;
      if (cn === 0 && cm === 0) return;
      if (cn === 0) { pushCh(prefix + baseA, prefix + baseB, 0, cm); return; }
      if (cm === 0) { pushCh(prefix + baseA, prefix + baseB, cn, 0); return; }
      if (cn === 1) {
        const v = memI32[aBase + baseA];
        if (v >= 0) {
          for (let j = 1; j < cm; j++) {
            if (memI32[bBase + baseB + j] === v) {
              pushCh(prefix + baseA, prefix + baseB, 0, j);
              if (j + 1 < cm) pushCh(prefix + baseA + 1, prefix + baseB + j + 1, 0, cm - j - 1);
              return;
            }
          }
        }
        pushCh(prefix + baseA, prefix + baseB, 1, cm);
        return;
      }
      if (cm === 1) {
        const v = memI32[bBase + baseB];
        if (v >= 0) {
          for (let i = 1; i < cn; i++) {
            if (memI32[aBase + baseA + i] === v) {
              pushCh(prefix + baseA, prefix + baseB, i, 0);
              if (i + 1 < cn) pushCh(prefix + baseA + i + 1, prefix + baseB + 1, cn - i - 1, 0);
              return;
            }
          }
        }
        pushCh(prefix + baseA, prefix + baseB, cn, 1);
        return;
      }

      if (cn + cm <= 450) {
        const finalD = wasm.myersChunk(
          pAIds, pBIds, baseA, cn, baseB, cm,
          pChunkVP, pChunkVC, pChunkTrace, pChunkOff, pOpKind, pOpX, pOpY,
        );
        const oxB = pOpX >> 2;
        const oyB = pOpY >> 2;
        for (let i = 0; i < finalD; i++) {
          const kind = memU8[pOpKind + i];
          pushCh(prefix + memI32[oxB + i], prefix + memI32[oyB + i], kind === 0 ? 1 : 0, kind === 1 ? 1 : 0);
        }
      } else {
        // Large chunk fallback to JS exact pruned Myers
        const subA = memI32.subarray(aBase + baseA, aBase + baseA + cn);
        const subB = memI32.subarray(bBase + baseB, bBase + baseB + cm);
        const tmpChanges = myersExactPrunedJs(subA, cn, subB, cm, cn + cm);
        for (let k = 0; k < tmpChanges.length; k++) {
          const tc = tmpChanges[k];
          pushCh(prefix + baseA + tc.o, prefix + baseB + tc.p, tc.dels, tc.ins);
        }
      }
    };

    if (midN + midM <= 128) {
      solveChunkWasm(0, midN, 0, midM);
    } else {
      // Step 1: Identify 1-to-1 unique lines in WASM memory
      const posBBase = pPosB >> 2;
      memU8.fill(0, pFlags, pFlags + maxId + 1);
      for (let j = 0; j < midM; j++) {
        const id = memI32[bBase + j];
        if (id > 0 && memI32[cntABase + id] === 1 && memI32[cntBBase + id] === 1) {
          memI32[posBBase + id] = j + 1;
          memU8[pFlags + id] = F_UNIQ;
        }
      }

      // Step 2: Patience LIS in WASM!
      const lis = wasm.patienceLis(
        pAIds, midN, pFlags, pPosB, pTailsVal, pTailsIdx, pMatchA, pMatchB, pPrevMatch, pOutMc,
      );
      const mc = memI32[pOutMc >> 2];

      if (lis < 4) {
        const subA = memI32.subarray(aBase, aBase + midN);
        const subB = memI32.subarray(bBase, bBase + midM);
        const tmpChanges = myersExactPrunedJs(subA, midN, subB, midM, midN + midM);
        for (let k = 0; k < tmpChanges.length; k++) {
          const tc = tmpChanges[k];
          pushCh(prefix + tc.o, prefix + tc.p, tc.dels, tc.ins);
        }
      } else {
        const ancABase = pAncA >> 2;
        const ancBBase = pAncB >> 2;
        const matchABase = pMatchA >> 2;
        const matchBBase = pMatchB >> 2;
        const prevMBase = pPrevMatch >> 2;
        const tailsIBase = pTailsIdx >> 2;

        let cur = memI32[tailsIBase + lis - 1];
        for (let idx = lis; idx >= 1; idx--) {
          const ai = memI32[matchABase + cur];
          const bi = memI32[matchBBase + cur];
          memI32[ancABase + idx] = ai;
          memI32[ancBBase + idx] = bi;
          memU8[pFlags + memI32[aBase + ai]] |= F_IN_LIS;
          cur = memI32[prevMBase + cur];
        }
        memI32[ancABase] = -1;
        memI32[ancBBase] = -1;
        memI32[ancABase + lis + 1] = midN;
        memI32[ancBBase + lis + 1] = midM;

        // Step 3: Pair tight non-LIS unique lines (span <= 2)
        memU8.fill(0, pLisUsed, pLisUsed + lis + 2);
        const nonLisCount = mc - lis;
        const wideNlId = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
        const wideNlLo = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
        const wideNlHi = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
        let wideNlLen = 0;

        if (nonLisCount > 0) {
          let idxA = 0;
          for (let i = 0; i < midN; i++) {
            const id = memI32[aBase + i];
            if (id <= 0 || (memU8[pFlags + id] & (F_UNIQ | F_IN_LIS)) !== F_UNIQ) continue;
            while (idxA < lis && memI32[ancABase + idxA + 1] < i) idxA++;
            const jb = memI32[posBBase + id] - 1;
            let lo = 0;
            let hi = lis;
            while (lo < hi) {
              const mid = (lo + hi + 1) >>> 1;
              if (memI32[ancBBase + mid] < jb) lo = mid;
              else hi = mid - 1;
            }
            const idxB = lo;
            const cLo = idxA < idxB ? idxA + 1 : idxB + 1;
            const cHi = idxA < idxB ? idxB : idxA;
            if (cLo <= cHi) {
              if (cHi - cLo <= 2) {
                for (let r = cLo; r <= cHi; r++) {
                  if (memU8[pLisUsed + r] === 0) {
                    memU8[pLisUsed + r] = 2;
                    memU8[pFlags + id] |= F_PAIRED;
                    break;
                  }
                }
              } else {
                wideNlId[wideNlLen] = id;
                wideNlLo[wideNlLen] = cLo;
                wideNlHi[wideNlLen] = cHi;
                wideNlLen++;
                memU8[pFlags + id] |= F_WIDE_NL;
              }
            }
          }
        }

        // Step 4: Collect non-empty gaps using WASM smallEditDist
        let G = 0;
        let fallbackAll = false;
        for (let g = 0; g <= lis; g++) {
          let x0 = g === 0 ? 0 : memI32[ancABase + g] + 1;
          let y0 = g === 0 ? 0 : memI32[ancBBase + g] + 1;
          let x1 = memI32[ancABase + g + 1];
          let y1 = memI32[ancBBase + g + 1];
          while (x0 < x1 && y0 < y1 && memI32[aBase + x0] === memI32[bBase + y0]) { x0++; y0++; }
          while (x1 > x0 && y1 > y0 && memI32[aBase + x1 - 1] === memI32[bBase + y1 - 1]) { x1--; y1--; }
          if (x0 === x1 && y0 === y1) continue;
          if ((x1 - x0) + (y1 - y0) > 400) { fallbackAll = true; break; }
          const c = wasm.smallEditDist(pAIds, pBIds, x0, x1, y0, y1, pSmallV);
          let u = 0;
          let potBase = 0;
          for (let i = x0; i < x1; i++) {
            const id = memI32[aBase + i];
            if (id < 0) { u++; potBase++; }
            else if ((memU8[pFlags + id] & (F_PAIRED | F_WIDE_NL)) !== 0) potBase++;
          }
          for (let j = y0; j < y1; j++) {
            const id = memI32[bBase + j];
            if (id < 0) { u++; potBase++; }
            else if ((memU8[pFlags + id] & (F_PAIRED | F_WIDE_NL)) !== 0) potBase++;
          }
          if (G === gX0.length) growGaps(G + 1);
          gX0[G] = x0; gY0[G] = y0; gX1[G] = x1; gY1[G] = y1;
          gC[G] = c; gU[G] = u; gPot[G] = potBase; gLAnc[G] = g; gRAnc[G] = g + 1;
          G++;
        }

        if (fallbackAll) {
          const subA = memI32.subarray(aBase, aBase + midN);
          const subB = memI32.subarray(bBase, bBase + midM);
          const tmpChanges = myersExactPrunedJs(subA, midN, subB, midM, midN + midM);
          for (let k = 0; k < tmpChanges.length; k++) {
            const tc = tmpChanges[k];
            pushCh(prefix + tc.o, prefix + tc.p, tc.dels, tc.ins);
          }
        } else if (G > 0) {
          // Step 5: Merge tiny adjacent under-guarded gaps
          let merged = true;
          while (merged) {
            merged = false;
            let outG = 0;
            for (let i = 0; i < G; i++) {
              if (outG > 0) {
                const p = outG - 1;
                const needPrev = gC[p] > gPot[p] ? ((gC[p] - gPot[p] + 1) >> 1) : 0;
                const needCur = gC[i] > gPot[i] ? ((gC[i] - gPot[i] + 1) >> 1) : 0;
                if (needPrev + needCur > 0 && gC[p] + gC[i] <= 80 && (gX1[i] - gX0[p]) + (gY1[i] - gY0[p]) <= 240) {
                  let freeU = 0;
                  let hasPartner = false;
                  const rStart = gRAnc[p];
                  const rEnd = gLAnc[i];
                  for (let r = rStart; r <= rEnd; r++) {
                    const st = memU8[pLisUsed + r];
                    if (st === 0) freeU++;
                    else if (st === 2) { hasPartner = true; break; }
                  }
                  if (!hasPartner && freeU < needPrev + needCur) {
                    const mc2 = wasm.smallEditDist(pAIds, pBIds, gX0[p], gX1[i], gY0[p], gY1[i], pSmallV);
                    for (let r = rStart; r <= rEnd; r++) memU8[pLisUsed + r] = 3;
                    gX1[p] = gX1[i]; gY1[p] = gY1[i]; gRAnc[p] = gRAnc[i]; gC[p] = mc2;
                    let u = 0, potBase = 0;
                    for (let x = gX0[p]; x < gX1[p]; x++) {
                      const id = memI32[aBase + x];
                      if (id < 0) { u++; potBase++; }
                      else if ((memU8[pFlags + id] & (F_PAIRED | F_WIDE_NL)) !== 0) potBase++;
                    }
                    for (let y = gY0[p]; y < gY1[p]; y++) {
                      const id = memI32[bBase + y];
                      if (id < 0) { u++; potBase++; }
                      else if ((memU8[pFlags + id] & (F_PAIRED | F_WIDE_NL)) !== 0) potBase++;
                    }
                    gU[p] = u; gPot[p] = potBase;
                    merged = true;
                    continue;
                  }
                }
              }
              if (outG !== i) {
                gX0[outG] = gX0[i]; gY0[outG] = gY0[i]; gX1[outG] = gX1[i]; gY1[outG] = gY1[i];
                gC[outG] = gC[i]; gU[outG] = gU[i]; gPot[outG] = gPot[i];
                gLAnc[outG] = gLAnc[i]; gRAnc[outG] = gRAnc[i];
              }
              outG++;
            }
            G = outG;
          }

          let U = 0;
          for (let t = 0; t < G; t++) U += gC[t];

          // Step 6: Reserve disjoint guard LIS anchors
          const takeL = new Int32Array(G);
          const takeR = new Int32Array(G);
          for (let t = 0; t < G; t++) {
            const rem = gC[t] - gPot[t];
            if (rem <= 0) continue;
            const need = (rem + 1) >> 1;
            if (t > 0) {
              const leftStart = gRAnc[t - 1];
              let taken = 0;
              for (let r = gLAnc[t]; r >= leftStart && taken < need; r--) {
                if (memU8[pLisUsed + r] === 0) { memU8[pLisUsed + r] = 1; taken++; }
              }
              takeL[t] = taken;
            }
            if (t < G - 1) {
              const rightEnd = gLAnc[t + 1];
              const nextNeed = gC[t + 1] > gPot[t + 1] ? ((gC[t + 1] - gPot[t + 1] + 1) >> 1) : 0;
              let avail = 0;
              for (let r = gRAnc[t]; r <= rightEnd; r++) if (memU8[pLisUsed + r] === 0) avail++;
              let maxTake = need;
              if (avail < need + nextNeed && nextNeed > 0) {
                maxTake = Math.min(need, Math.floor((avail * need) / (need + nextNeed)));
              }
              let taken = 0;
              for (let r = gRAnc[t]; r <= rightEnd && taken < maxTake; r++) {
                if (memU8[pLisUsed + r] === 0) { memU8[pLisUsed + r] = 1; taken++; }
              }
              takeR[t] = taken;
            }
          }

          // Step 7: Pair wide non-LIS unique lines
          if (wideNlLen > 0) {
            const nextFree = new Int32Array(lis + 2);
            let nxt = lis + 1;
            nextFree[lis + 1] = lis + 1;
            for (let r = lis; r >= 1; r--) {
              if (memU8[pLisUsed + r] === 0) nxt = r;
              nextFree[r] = nxt;
            }
            const findFree = (r) => {
              let x = r;
              while (x <= lis && memU8[pLisUsed + x] !== 0) x = nextFree[x];
              let c = r;
              while (c < x) { const tmp = nextFree[c]; nextFree[c] = x; c = tmp; }
              return x;
            };
            for (let p = 0; p < wideNlLen; p++) {
              const cLo = wideNlLo[p];
              const cHi = wideNlHi[p];
              const mid = (cLo + cHi) >>> 1;
              let r = findFree(mid);
              if (r > cHi) r = findFree(cLo);
              if (r <= cHi) {
                memU8[pLisUsed + r] = 2;
                nextFree[r] = r + 1;
                memU8[pFlags + wideNlId[p]] |= F_PAIRED;
              }
            }
          }

          // Step 8: Verify exact per-gap lower bound gW[t] & globalSlack
          let totalLB = 0;
          for (let t = 0; t < G; t++) {
            let actualBase = gU[t];
            if (gPot[t] > actualBase) {
              for (let i = gX0[t]; i < gX1[t]; i++) {
                const id = memI32[aBase + i];
                if (id > 0 && (memU8[pFlags + id] & F_PAIRED) !== 0) actualBase++;
              }
              for (let j = gY0[t]; j < gY1[t]; j++) {
                const id = memI32[bBase + j];
                if (id > 0 && (memU8[pFlags + id] & F_PAIRED) !== 0) actualBase++;
              }
            }
            if (actualBase < gPot[t]) {
              const need = gC[t] > actualBase ? ((gC[t] - actualBase + 1) >> 1) : 0;
              if (t > 0 && takeL[t] < need) {
                const leftStart = gRAnc[t - 1];
                for (let r = gLAnc[t]; r >= leftStart && takeL[t] < need; r--) {
                  if (memU8[pLisUsed + r] === 0) { memU8[pLisUsed + r] = 1; takeL[t]++; }
                }
              }
              if (t < G - 1 && takeR[t] < need) {
                const rightEnd = gLAnc[t + 1];
                for (let r = gRAnc[t]; r <= rightEnd && takeR[t] < need; r++) {
                  if (memU8[pLisUsed + r] === 0) { memU8[pLisUsed + r] = 1; takeR[t]++; }
                }
              }
            }
            const c = gC[t];
            const lStr = t === 0 ? c : actualBase + (takeL[t] << 1);
            const rStr = t === G - 1 ? c : actualBase + (takeR[t] << 1);
            let w = c;
            if (lStr < w) w = lStr;
            if (rStr < w) w = rStr;
            gW[t] = w;
            totalLB += w;
          }

          const globalSlack = U - totalLB;
          const minFreeForSplit = ((globalSlack >> 1) << 1) + 1;

          const splitA = [];
          const splitB = [];
          const splitGapIdx = [];
          if (minFreeForSplit <= lis) {
            for (let t = 0; t < G - 1; t++) {
              const runStart = gRAnc[t];
              const runEnd = gLAnc[t + 1];
              if (runEnd - runStart + 1 < minFreeForSplit) continue;
              let freeCount = 0;
              for (let r = runStart; r <= runEnd; r++) if (memU8[pLisUsed + r] === 0) freeCount++;
              if (freeCount >= minFreeForSplit) {
                const target = freeCount >> 1;
                let seen = 0;
                for (let r = runStart; r <= runEnd; r++) {
                  if (memU8[pLisUsed + r] === 0) {
                    if (seen === target) {
                      splitA.push(memI32[ancABase + r]);
                      splitB.push(memI32[ancBBase + r]);
                      splitGapIdx.push(t);
                      break;
                    }
                    seen++;
                  }
                }
              }
            }
          }

          if (splitA.length === 0) {
            const subA = memI32.subarray(aBase, aBase + midN);
            const subB = memI32.subarray(bBase, bBase + midM);
            const tmpChanges = myersExactPrunedJs(subA, midN, subB, midM, U);
            for (let k = 0; k < tmpChanges.length; k++) {
              const tc = tmpChanges[k];
              pushCh(prefix + tc.o, prefix + tc.p, tc.dels, tc.ins);
            }
          } else {
            let chunkStartA = 0;
            let chunkStartB = 0;
            let gStart = 0;
            const numSplits = splitA.length;

            for (let si = 0; si <= numSplits; si++) {
              const endA = si < numSplits ? splitA[si] : midN;
              const endB = si < numSplits ? splitB[si] : midM;
              const gEnd = si < numSplits ? splitGapIdx[si] : G - 1;

              if (gEnd > gStart && (endA - chunkStartA) + (endB - chunkStartB) > 120) {
                let localSlack = 0;
                for (let t = gStart; t <= gEnd; t++) localSlack += gC[t] - gW[t];
                const localMinFree = ((localSlack >> 1) << 1) + 1;
                if (localMinFree < minFreeForSplit) {
                  let subStartA = chunkStartA;
                  let subStartB = chunkStartB;
                  for (let t = gStart; t < gEnd; t++) {
                    const runStart = gRAnc[t];
                    const runEnd = gLAnc[t + 1];
                    if (runEnd - runStart + 1 < localMinFree) continue;
                    let freeCount = 0;
                    for (let r = runStart; r <= runEnd; r++) if (memU8[pLisUsed + r] === 0) freeCount++;
                    if (freeCount >= localMinFree) {
                      const target = freeCount >> 1;
                      let seen = 0;
                      for (let r = runStart; r <= runEnd; r++) {
                        if (memU8[pLisUsed + r] === 0) {
                          if (seen === target) {
                            const sa = memI32[ancABase + r];
                            const sb = memI32[ancBBase + r];
                            solveChunkWasm(subStartA, sa - subStartA, subStartB, sb - subStartB);
                            subStartA = sa + 1;
                            subStartB = sb + 1;
                            break;
                          }
                          seen++;
                        }
                      }
                    }
                  }
                  solveChunkWasm(subStartA, endA - subStartA, subStartB, endB - subStartB);
                  chunkStartA = endA + 1;
                  chunkStartB = endB + 1;
                  gStart = gEnd + 1;
                  continue;
                }
              }

              solveChunkWasm(chunkStartA, endA - chunkStartA, chunkStartB, endB - chunkStartB);
              chunkStartA = endA + 1;
              chunkStartB = endB + 1;
              gStart = gEnd + 1;
            }
          }
        }
      }
    }
  }

  // Format entire patch inside WASM via memory.copy!
  const outLen = wasm.formatPatch(
    ptrA, pStartsA, n, ptrB, pStartsB, m,
    pChO, pChP, pChDels, pChIns, numCh,
    pOut, pHunkBounds,
  );
  return cachedNodeBuf.toString('latin1', pOut, pOut + outLen);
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
