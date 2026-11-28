'use strict';
// Lazy fallback & run({ old, new }) JS-string API module (loaded only when needed).
const { openSync, fstatSync, readSync, closeSync } = require('node:fs');
const core = require('./c.cjs');

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const I32 = 0x7f, I64 = 0x7e, V128 = 0x7b;

const RUN_WASM_FUNCS = [
  // 0: scanLines(ptr, len, pStarts) -> n
  [[[5, I32], [1, V128]], `
g1 Z ? g2 c0 w0 c0 R ; g2 c0 w0 z3 z4 g1 c16 - s5 v10 s8
{ g3 g5 > f1 g0 g3 + V0 g8 S35 S100 t6 Z ? g3 c16 + s3 b1 ;
  { g6 Z f1 g6 T s7 g4 c1 + t4 c2 ( g2 + g3 g7 + c1 + w0 g6 g6 c1 - & s6 b0 }
  g3 c16 + s3 b0 }
{ g3 g1 G f1 g0 g3 + y0 c10 = ? g4 c1 + t4 c2 ( g2 + g3 c1 + w0 ; u3 b0 }
r2,4 g1 < ? g4 c1 + t4 c2 ( g2 + g1 w0 ; g4`],

  // 1: trimPreSuf(ptrA, pStartsA, n, ptrB, pStartsB, m, pMeta) -> prefix
  [[[14, I32]], `
g2 g5 < I g2 : g5 ; s9 z7 z8
g9 ? g1 m0 s10 g4 m0 s11 r1,9 g10 - s12 r4,9 g11 - t19 g12 < ? g19 s12 ; z13
  { g13 c16 + g12 > f1 g0 g10 + g13 + V0 g3 g11 + g13 + V0 S81 S83 f1 g13 c16 + s13 b0 }
  g10 g13 + s14
  { g7 g9 G f1 a1,7 t19 m4 t15 g14 > f1 g15 g19 m0 - a4,7 t19 m4 g19 m0 - ! f1 u7 b0 }
  { g7 g9 G f1 a1,7 t19 m0 s10 g19 m4 g10 - s16 a4,7 t19 m0 s11 g19 m4 g11 - g16 ! f1
    g0 g10 + s17 g3 g11 + s18 P17,18,16,19,20 g20 Z f1 u7 b0 } ;
g9 g7 - s12
{ g8 g12 G f1 g2 c1 - g8 - s15 a1,15 t19 m0 s10 g19 m4 g10 - s16
  g5 c1 - g8 - s15 a4,15 t19 m0 s11 g19 m4 g11 - g16 ! f1
  g0 g10 + s17 g3 g11 + s18 P17,18,16,19,20 g20 Z f1 u8 b0 }
g6 g8 w0 g7`],

  // 2: internMiddle(ptrA,pStartsA,ptrB,pStartsB,prefix,midN,midM,htSize,pHt,pAIds,pBIds,pIdMeta,unused) -> maxId
  [[[25, I32], [1, I64]], `
g7 c1 - s13 g8 c0 g7 c2 ( F c1 s14 z15 g1 g4 c2 ( + t37 m0 s17
{ g15 g5 G f1 g17 s16 g37 c4 + t37 m0 t17 g16 - s18 H0,16,18,19,24,38
  g19 g13 & s20 g19 c-65536 & s28 g0 g16 + s29
  { r8,20 t22 Z ? g14 s21 u14 a8,20 g28 g21 | w0 g11 g21 c3 ( + t24 g15 c16 ( c1 | w0 g24 c0 w4 e9,15 g21 q0 b2 ;
    g22 c-65536 & g28 = ? g22 c65535 & s23 g11 g23 c3 ( + t24 m0 c16 U g4 + c2 ( g1 + t26 m0 s30 g26 m4 g30 - g18 = ?
      g0 g30 + s30 P29,30,18,26,31 g31 ? g24 g24 m0 c1 + w0 e9,15 g23 q0 b4 ; ; ;
    g20 c1 + g13 & s20 b0 } u15 b0 }
g17 s32 g4 g6 + c2 ( g3 + m0 s33 z25 z15
{ g15 g6 G f1 g4 g15 + c2 ( g3 + t24 m0 s16 g24 m4 s17 g17 g16 - s18 g2 g16 + s29
  B g25 g5 G f0 g4 g25 + c2 ( g1 + t24 m0 s26 g24 m4 s27 g27 g26 - g18 = ?
    g0 g26 + s30 P29,30,18,24,31 g31 ?
      x9,25 s21 e10,15 g21 q0 g11 g21 c3 ( + t24 g15 g4 + c16 ( g24 m4 c65535 & c1 + | w4 u25 u15
      g25 g5 < g15 g6 < & ?
        g4 g25 + c2 ( g1 + t37 m0 s26 g4 g15 + c2 ( g3 + t24 m0 s16
        g32 g26 - s34 g33 g16 - t23 g34 < ? g23 s34 ; z35
        { g35 c16 + g34 > f1 g0 g26 + g35 + V0 g2 g16 + g35 + V0 S81 S83 f1 g35 c16 + s35 b0 }
        g35 ? g26 g35 + s36
          { g25 g5 G f1 g15 g6 G f1 g37 m4 t27 g36 > f1 g27 g26 - g24 m4 t17 g16 - ! f1
            x9,25 s21 e10,15 g21 q0 g11 g21 c3 ( + t23 g15 g4 + c16 ( g23 m4 c65535 & c1 + | w4 g27 s26 g17 s16 g37 c4 + s37 g24 c4 + s24 u25 u15 b0 } ; ;
      b3 ; ;
    g25 c1 + t23 g5 < ? g4 g23 + c2 ( g1 + t24 m0 s26 g24 m4 g26 - g18 = ?
      g0 g26 + s30 P29,30,18,24,31 g31 ? x9,23 s21 e10,15 g21 q0 g11 g21 c3 ( + t24 g15 g4 + c16 ( g24 m4 c65535 & c1 + | w4 g25 c2 + s25 u15 b4 ; ; ; ;
  H2,16,18,19,24,38 g19 g13 & s20 g19 c-65536 & s28 c65535 s21
  { r8,20 t22 Z f1 g22 c-65536 & g28 = ? g22 c65535 & s23 g11 g23 c3 ( + m0 c16 U g4 + c2 ( g1 + t24 m0 s26 g24 m4 g26 - g18 = ?
      g0 g26 + s30 P29,30,18,24,31 g31 ? g23 s21 b4 ; ; ; g20 c1 + g13 & s20 b0 }
  e10,15 g21 q0 g21 c65534 < ? g11 g21 c3 ( + t24 g15 g4 + c16 ( g24 m4 c65535 & c1 + | w4 g24 m0 t24 c65535 & c1 = ? g24 c16 U c1 + s25 : u25 ; ; u15 b0 }
g14 c1 -`],
];

const RUN_WASM_TYPES = [[3, 1], [7, 1], [13, 1]];
const RUN_WASM_EXPORTS = [['scanLines', 0], ['trimPreSuf', 1], ['internMiddle', 2]];

let runHelperExports = null;
function getRunHelpers() {
  if (runHelperExports !== null) return runHelperExports;
  const wc = core.getWasmCore();
  const mod = new WebAssembly.Module(core.buildWasmBinary(RUN_WASM_FUNCS, RUN_WASM_TYPES, RUN_WASM_EXPORTS, core.INIT_PAGES));
  runHelperExports = new WebAssembly.Instance(mod, { env: { mem: wc.memory } }).exports;
  return runHelperExports;
}

let scratchStartsA = null, scratchEndsA = null, scratchStartsB = null, scratchEndsB = null;
let scratchOpKind = null, scratchOpX = null, scratchOpY = null;

function align8(x) { return (x + 7) & ~7; }
function ensureI32(arr, need) { if (arr !== null && arr.length >= need) return arr; let cap = arr ? arr.length : 512; while (cap < need) cap <<= 1; return new Int32Array(cap); }
function ensureU8(arr, need) { if (arr !== null && arr.length >= need) return arr; let cap = arr ? arr.length : 512; while (cap < need) cap <<= 1; return new Uint8Array(cap); }

function u16AToSignedI32(u16, i32, start, len, idMetaBase) {
  const out = new Int32Array(len);
  for (let i = 0; i < len; i++) { const v = u16[start + i]; out[i] = (i32[idMetaBase + (v << 1) + 1] & 65535) === 0 ? -1 : v; }
  return out;
}
function u16BToSignedI32(u16, start, len) {
  const out = new Int32Array(len);
  for (let i = 0; i < len; i++) { const v = u16[start + i]; out[i] = v >= 65534 ? -2 : v; }
  return out;
}

function skipWsJs(buf, pos, end) {
  while (pos < end) { const b = buf[pos]; if (b === 32 || b === 10 || b === 13 || b === 9) pos++; else break; }
  return pos;
}
function skipJsonString(buf, pos, end) {
  if (pos >= end || buf[pos] !== 34) return -1;
  pos++;
  while (pos < end) { const b = buf[pos++]; if (b === 34) return pos; if (b === 92) { if (pos >= end) return -1; pos++; } else if (b < 32) return -1; }
  return -1;
}
function skipJsonValue(buf, pos, end) {
  pos = skipWsJs(buf, pos, end); if (pos >= end) return -1;
  const b = buf[pos];
  if (b === 34) return skipJsonString(buf, pos, end);
  if (b === 123 || b === 91) {
    const close = b === 123 ? 125 : 93;
    pos = skipWsJs(buf, pos + 1, end); if (pos < end && buf[pos] === close) return pos + 1;
    while (pos < end) {
      if (b === 123) { pos = skipJsonString(buf, pos, end); if (pos < 0) return -1; pos = skipWsJs(buf, pos, end); if (pos >= end || buf[pos] !== 58) return -1; pos++; }
      pos = skipJsonValue(buf, pos, end); if (pos < 0) return -1;
      pos = skipWsJs(buf, pos, end); if (pos >= end) return -1;
      if (buf[pos] === 44) { pos = skipWsJs(buf, pos + 1, end); continue; }
      if (buf[pos] === close) return pos + 1;
      return -1;
    }
    return -1;
  }
  while (pos < end) { const c = buf[pos]; if (c === 44 || c === 125 || c === 93 || c === 32 || c === 10 || c === 13 || c === 9) break; pos++; }
  return pos;
}

function solveInternedAndFormatWasm(
  wasm, pCtx, ptrA, pStartsA, n, ptrB, pStartsB, m,
  prefix, suffix, midN, midM, maxId, pAIdsMid, pBIdsMid, pIdMeta,
  workBase, jsonMode, oldBareIdx, newBareIdx, directOutPtr, directOutCap, fixedChBase, fixedHunkBounds,
) {
  let v = core.getViews();
  const saBase = pStartsA >> 2, sbBase = pStartsB >> 2, minMid = midN < midM ? midN : midM;
  const fullCh = midN + midM + 4;
  let chCap = fullCh < 2560 ? fullCh : 2560;
  let useFixed = fixedChBase > 0 && chCap <= 2560;
  let pChO, pChP, pChDels, pChIns, scratchBase, numCh = 0;

  const setChLayout = (cap, fixed) => {
    useFixed = fixed;
    if (fixed) {
      pChO = fixedChBase; pChP = align8(pChO + cap * 4); pChDels = align8(pChP + cap * 4); pChIns = align8(pChDels + cap * 4);
      scratchBase = workBase;
    } else {
      pChO = workBase; pChP = align8(pChO + cap * 4); pChDels = align8(pChP + cap * 4); pChIns = align8(pChDels + cap * 4);
      scratchBase = align8(pChIns + cap * 4);
    }
  };
  setChLayout(chCap, useFixed);

  const runPass = (slots, cap) => {
    core.packCtxLayout(pCtx, pIdMeta, maxId, scratchBase, pChO, pChP, pChDels, pChIns, slots, cap, 250, pAIdsMid, pBIdsMid, pStartsA, pStartsB, fixedHunkBounds || scratchBase, ptrA);
    v = core.getViews();
    const cb = pCtx >> 2;
    v.i32[cb+0]=pAIdsMid; v.i32[cb+1]=midN; v.i32[cb+2]=pBIdsMid; v.i32[cb+3]=midM;
    v.i32[cb+7]=prefix; v.i32[cb+8]=suffix;
    return wasm.solveCertifiedWasm(pCtx);
  };

  if (midN === 0 && midM === 0) numCh = 0;
  else if (midN === 0) { core.ensureWasmMem(scratchBase); v = core.getViews(); v.i32[pChO>>2]=prefix; v.i32[pChP>>2]=prefix; v.i32[pChDels>>2]=0; v.i32[pChIns>>2]=midM; numCh=1; }
  else if (midM === 0) { core.ensureWasmMem(scratchBase); v = core.getViews(); v.i32[pChO>>2]=prefix; v.i32[pChP>>2]=prefix; v.i32[pChDels>>2]=midN; v.i32[pChIns>>2]=0; numCh=1; }
  else {
    const fastSlots = minMid < 2048 ? minMid + 4 : 2048;
    numCh = runPass(fastSlots, chCap);
    if (numCh === -5 || numCh >= chCap) {
      if (numCh >= chCap) { chCap = fullCh; setChLayout(chCap, false); }
      const slots = numCh === -5 ? minMid + 4 : fastSlots;
      numCh = runPass(slots, chCap);
      if (numCh >= chCap) { chCap = fullCh; setChLayout(chCap, false); numCh = runPass(minMid + 4, chCap); }
    }
    v = core.getViews();
    const cb = pCtx >> 2;
    if (numCh < 0 || v.i32[cb + 50] !== 0) {
      if (numCh < 0) {
        if (chCap < fullCh) { chCap = fullCh; setChLayout(chCap, false); core.ensureWasmMem(scratchBase); v = core.getViews(); }
        const upperBound = v.i32[cb + 49] > 0 ? v.i32[cb + 49] : midN + midM;
        const tmpChanges = myersExactPrunedJs(
          u16AToSignedI32(v.u16, v.i32, pAIdsMid >> 1, midN, pIdMeta >> 2), midN,
          u16BToSignedI32(v.u16, pBIdsMid >> 1, midM), midM, upperBound,
        );
        const chOB = pChO>>2, chPB = pChP>>2, chDB = pChDels>>2, chIB = pChIns>>2;
        numCh = tmpChanges.length;
        for (let k = 0; k < numCh; k++) { const tc = tmpChanges[k]; v.i32[chOB+k]=prefix+tc.o; v.i32[chPB+k]=prefix+tc.p; v.i32[chDB+k]=tc.dels; v.i32[chIB+k]=tc.ins; }
      } else {
        const merged = resolveLargeChunksJs(v.u16, v.i32, pAIdsMid>>1, pBIdsMid>>1, pIdMeta>>2, pChO>>2, pChP>>2, pChDels>>2, pChIns>>2, numCh, prefix);
        numCh = merged.o.length;
        if (numCh > chCap) { chCap = numCh + 4; setChLayout(chCap, false); core.ensureWasmMem(scratchBase); v = core.getViews(); }
        const oB = pChO>>2, pB2 = pChP>>2, dB = pChDels>>2, iB = pChIns>>2;
        for (let k = 0; k < numCh; k++) { v.i32[oB+k]=merged.o[k]; v.i32[pB2+k]=merged.p[k]; v.i32[dB+k]=merged.d[k]; v.i32[iB+k]=merged.i[k]; }
      }
    }
  }

  v = core.getViews();
  const i32 = v.i32;
  const pHunkBounds = useFixed ? fixedHunkBounds : scratchBase;
  const canUseDirect = directOutPtr > 0 && (fixedChBase === 0 || useFixed);
  const totalCaseBytes = (i32[saBase + n] - i32[saBase]) + (i32[sbBase + m] - i32[sbBase]) + (n + m) * 4 + numCh * 72 + 2048;
  let useDirect = canUseDirect && directOutCap >= totalCaseBytes, maxOutBytes = totalCaseBytes;
  if (!useDirect) {
    let hunkRawBytes = 0, hunkLines = 0;
    const chOB = pChO>>2, chPB = pChP>>2, chDB = pChDels>>2, chIB = pChIns>>2;
    for (let k = 0; k < numCh; k++) {
      const o = i32[chOB+k], p = i32[chPB+k], d = i32[chDB+k], ins = i32[chIB+k];
      const o0 = o > CONTEXT ? o - CONTEXT : 0, o1 = o + d + CONTEXT < n ? o + d + CONTEXT : n;
      hunkRawBytes += (i32[saBase+o1] - i32[saBase+o0]) + (i32[sbBase+p+ins] - i32[sbBase+p]);
      hunkLines += (o1 - o0) + ins;
    }
    maxOutBytes = hunkRawBytes + hunkLines * 4 + numCh * 72 + 2048;
    useDirect = canUseDirect && directOutCap >= maxOutBytes;
  }
  const pOut = useDirect ? directOutPtr : align8((useFixed ? workBase : pHunkBounds) + (chCap * 2 + 4) * 4);
  core.ensureWasmMem(useDirect ? Math.max(pOut + maxOutBytes, pHunkBounds + (chCap * 2 + 4) * 4) : align8(pOut + maxOutBytes));
  const outLen = wasm.formatPatch(ptrA, pStartsA, n, ptrB, pStartsB, m, pChO, pChP, pChDels, pChIns, numCh, pOut, pHunkBounds, jsonMode ? 1 : 0, oldBareIdx, newBareIdx);
  return { pOut, outLen, usedDirect: useDirect };
}

function myersExactPrunedJs(aIds, n, bIds, m, upperBound) {
  if (n === 0 && m === 0) return [];
  if (n === 0) return [{ o: 0, p: 0, dels: 0, ins: m }];
  if (m === 0) return [{ o: 0, p: 0, dels: n, ins: 0 }];
  const unmA = new Int32Array(n + 1); for (let i = n - 1, acc = 0; i >= 0; i--) { if (aIds[i] < 0) acc++; unmA[i] = acc; }
  const unmB = new Int32Array(m + 1); for (let j = m - 1, acc = 0; j >= 0; j--) { if (bIds[j] < 0) acc++; unmB[j] = acc; }
  const maxEdit = Math.min(n + m, upperBound), offset = maxEdit + 1, size = 2 * maxEdit + 3;
  let VPrev = new Int32Array(size), VCurr = new Int32Array(size); VPrev.fill(-1); VCurr.fill(-1);
  const traceKLo = new Int32Array(maxEdit + 1), traceOff = new Int32Array(maxEdit + 1);
  let traceCap = Math.max(65536, maxEdit * 64), traceBuf = new Int32Array(traceCap), traceLen = 0;
  let x0 = 0; while (x0 < n && x0 < m && aIds[x0] === bIds[x0]) x0++;
  if (x0 >= n && x0 >= m) return [];
  VPrev[offset] = x0; traceKLo[0] = 0; traceOff[0] = 0; traceBuf[0] = x0; traceLen = 1;
  let prevKLo = 0, prevKHi = 0, finalD = -1; const delta = n - m;
  for (let d = 1; d <= maxEdit; d++) {
    const remBudget = upperBound - d;
    let kLo = Math.max(prevKLo - 1, delta - remBudget), kHi = Math.min(prevKHi + 1, delta + remBudget);
    if (((kLo ^ d) & 1) !== 0) kLo++; if (((kHi ^ d) & 1) !== 0) kHi--;
    if (kLo > kHi) break;
    let nextLo = 1e9, nextHi = -1e9;
    for (let k = kLo; k <= kHi; k += 2) {
      const idx = offset + k;
      const remX = k - 1 >= prevKLo && k - 1 <= prevKHi ? VPrev[idx - 1] : -1;
      const addX = k + 1 >= prevKLo && k + 1 <= prevKHi ? VPrev[idx + 1] : -1;
      const canRemove = remX >= 0 && remX < n, canAdd = addX >= 0 && addX - k - 1 < m;
      if (!canRemove && !canAdd) { VCurr[idx] = -1; continue; }
      const byDel = canRemove ? remX + 1 : -1, byIns = canAdd ? addX : -1;
      let x = byDel >= byIns ? byDel : byIns, y = x - k;
      while (x < n && y < m && aIds[x] === bIds[y]) { x++; y++; }
      if (x >= n && y >= m) { VCurr[idx] = x; if (k < nextLo) nextLo = k; if (k > nextHi) nextHi = k; finalD = d; break; }
      const uA = unmA[x], uB = unmB[y], diff = (n - x - uA) - (m - y - uB);
      if (d + uA + uB + (diff >= 0 ? diff : -diff) > upperBound) { VCurr[idx] = -1; continue; }
      VCurr[idx] = x; if (k < nextLo) nextLo = k; if (k > nextHi) nextHi = k;
    }
    if (nextLo > nextHi) break;
    const span = ((nextHi - nextLo) >> 1) + 1;
    if (traceLen + span > traceCap) { let nc = traceCap << 1; while (nc < traceLen + span) nc <<= 1; const nb = new Int32Array(nc); nb.set(traceBuf.subarray(0, traceLen)); traceBuf = nb; traceCap = nc; }
    traceKLo[d] = nextLo; traceOff[d] = traceLen;
    for (let k = nextLo; k <= nextHi; k += 2) { traceBuf[traceLen++] = VCurr[offset + k]; if (k < prevKLo || k > prevKHi) VPrev[offset + k] = -1; }
    for (let k = prevKLo; k <= prevKHi; k += 2) if (k < nextLo || k > nextHi) VCurr[offset + k] = -1;
    const tmp = VPrev; VPrev = VCurr; VCurr = tmp; prevKLo = nextLo; prevKHi = nextHi;
    if (finalD >= 0) break;
  }
  if (finalD < 0) return upperBound < n + m ? myersExactPrunedJs(aIds, n, bIds, m, n + m) : [{ o: 0, p: 0, dels: n, ins: m }];
  scratchOpKind = ensureU8(scratchOpKind, finalD); scratchOpX = ensureI32(scratchOpX, finalD); scratchOpY = ensureI32(scratchOpY, finalD);
  let k = delta;
  for (let d = finalD; d > 0; d--) {
    const prevD = d - 1, pLo = traceKLo[prevD], pOff = traceOff[prevD], pHi = pLo + (((prevD === 0 ? 1 : traceOff[d] - pOff) - 1) << 1);
    const kRem = k - 1, kAdd = k + 1;
    const remX = kRem >= pLo && kRem <= pHi ? traceBuf[pOff + ((kRem - pLo) >> 1)] : -1;
    const addX = kAdd >= pLo && kAdd <= pHi ? traceBuf[pOff + ((kAdd - pLo) >> 1)] : -1;
    const byDel = remX >= 0 && remX < n ? remX + 1 : -1, byIns = addX >= 0 && addX - k - 1 < m ? addX : -1;
    if (byDel >= byIns) { scratchOpKind[prevD] = 0; scratchOpX[prevD] = remX; scratchOpY[prevD] = remX - kRem; k = kRem; }
    else { scratchOpKind[prevD] = 1; scratchOpX[prevD] = addX; scratchOpY[prevD] = addX - kAdd; k = kAdd; }
  }
  const changes = [];
  for (let i = 0; i < finalD; i++) {
    const dels = scratchOpKind[i] === 0 ? 1 : 0, ins = dels ^ 1, o = scratchOpX[i], p = scratchOpY[i];
    const last = changes.length > 0 ? changes[changes.length - 1] : null;
    if (last !== null && last.o + last.dels === o && last.p + last.ins === p) { last.dels += dels; last.ins += ins; }
    else changes.push({ o, p, dels, ins });
  }
  return changes;
}

function runWasmAscii(oldText, newText) {
  const lenA = oldText.length, lenB = newText.length, pCtx = 64, pMeta = 320, ptrA = 384;
  const ptrB = align8(ptrA + lenA + 16), pStartsA = align8(ptrB + lenB + 16);
  const wasm = core.ensureWasmMem(Math.max(pStartsA + (lenA + lenB + 64) * 4, core.INIT_PAGES * 65536));
  const rh = getRunHelpers();
  let v = core.getViews();
  if (v.nodeBuf.write(oldText, ptrA, lenA + 4, 'utf8') !== lenA || v.nodeBuf.write(newText, ptrB, lenB + 4, 'utf8') !== lenB) return null;

  const n = rh.scanLines(ptrA, lenA, pStartsA), pStartsB = align8(pStartsA + (n + 2) * 4), m = rh.scanLines(ptrB, lenB, pStartsB);
  const prefix = rh.trimPreSuf(ptrA, pStartsA, n, ptrB, pStartsB, m, pMeta), suffix = v.i32[pMeta >> 2];
  const midN = n - prefix - suffix, midM = m - prefix - suffix;
  if (midN >= 65530 || midM >= 65530) return null;

  let htSize = 64; const minHt = midN + (midN >> 2) + 16; while (htSize < minHt) htSize <<= 1;
  const pAIds = align8(pStartsB + (m + 2) * 4), pBIds = align8(pAIds + (midN + 4) * 2);
  const pIdMeta = align8(pBIds + (midM + 4) * 2);
  const workBase = align8(pIdMeta + (midN + 4) * 8), pHt = workBase;
  core.ensureWasmMem(align8(pHt + htSize * 4));

  let maxId = 0;
  if (midN > 0 && midM > 0) maxId = rh.internMiddle(ptrA, pStartsA, ptrB, pStartsB, prefix, midN, midM, htSize, pHt, pAIds, pBIds, pIdMeta, 0);
  v = core.getViews();
  const res = solveInternedAndFormatWasm(
    wasm, pCtx, ptrA, pStartsA, n, ptrB, pStartsB, m, prefix, 0, midN, midM, maxId, pAIds, pBIds, pIdMeta,
    workBase, false, n > 0 && v.u8[ptrA + lenA - 1] !== 10 ? n - 1 : -1, m > 0 && v.u8[ptrB + lenB - 1] !== 10 ? m - 1 : -1, 0, 0, 0, 0,
  );
  v = core.getViews();
  return res === null ? null : v.nodeBuf.toString('latin1', res.pOut, res.pOut + res.outLen);
}

function scanLinesJs(text, isA) {
  const len = text.length; if (len === 0) return 0;
  let starts = isA ? scratchStartsA : scratchStartsB, ends = isA ? scratchEndsA : scratchEndsB;
  if (starts === null) { starts = new Int32Array(4096); ends = new Int32Array(4096); }
  let cap = starts.length, n = 0, i = 0;
  while (i < len) {
    if (n >= cap) { cap <<= 1; const ns = new Int32Array(cap); ns.set(starts); starts = ns; const ne = new Int32Array(cap); ne.set(ends); ends = ne; }
    const nl = text.indexOf('\n', i);
    if (nl === -1) { starts[n] = i; ends[n] = len; n++; break; }
    starts[n] = i; ends[n] = nl + 1; n++; i = nl + 1;
  }
  if (isA) { scratchStartsA = starts; scratchEndsA = ends; } else { scratchStartsB = starts; scratchEndsB = ends; }
  return n;
}
function sliceEqJs(a, as, ae, b, bs, be) {
  const len = ae - as; if (len !== be - bs) return false;
  for (let i = 0; i < len; i++) if (a.charCodeAt(as + i) !== b.charCodeAt(bs + i)) return false;
  return true;
}
function formatLineJs(text, s, e, ch) {
  const raw = text.slice(s, e); return raw.length > 0 && raw.charCodeAt(raw.length - 1) === 10 ? ch + raw : ch + raw + '\n%\n';
}

function runJs(oldText, newText) {
  const n = scanLinesJs(oldText, true), m = scanLinesJs(newText, false);
  const sA = scratchStartsA, eA = scratchEndsA, sB = scratchStartsB, eB = scratchEndsB;
  let prefix = 0; const minNM = n < m ? n : m;
  while (prefix < minNM && sliceEqJs(oldText, sA[prefix], eA[prefix], newText, sB[prefix], eB[prefix])) prefix++;
  if (prefix === n && prefix === m) return `${FORMAT} old=${n} new=${m} hunks=0 deleted=0 inserted=0\n`;
  let suffix = 0; const maxSuf = minNM - prefix;
  while (suffix < maxSuf && sliceEqJs(oldText, sA[n - 1 - suffix], eA[n - 1 - suffix], newText, sB[m - 1 - suffix], eB[m - 1 - suffix])) suffix++;
  const midN = n - prefix - suffix, midM = m - prefix - suffix;
  let changes;
  if (midN === 0) changes = [{ o: prefix, p: prefix, dels: 0, ins: midM }];
  else if (midM === 0) changes = [{ o: prefix, p: prefix, dels: midN, ins: 0 }];
  else {
    const map = new Map(), aIds = new Int32Array(midN), bIds = new Int32Array(midM), cntB = new Int32Array(midN + 2); let nextId = 1;
    for (let i = 0; i < midN; i++) { const idx = prefix + i, line = oldText.slice(sA[idx], eA[idx]); let id = map.get(line); if (id === undefined) { id = nextId++; map.set(line, id); } aIds[i] = id; }
    for (let j = 0; j < midM; j++) { const idx = prefix + j, id = map.get(newText.slice(sB[idx], eB[idx])); if (id === undefined) bIds[j] = -2; else { bIds[j] = id; cntB[id]++; } }
    for (let i = 0; i < midN; i++) if (cntB[aIds[i]] === 0) aIds[i] = -1;
    changes = myersExactPrunedJs(aIds, midN, bIds, midM, midN + midM).map((c) => ({ o: prefix + c.o, p: prefix + c.p, dels: c.dels, ins: c.ins }));
  }
  let deleted = 0, inserted = 0; const hunks = [];
  for (let i = 0; i < changes.length; i++) {
    const c = changes[i]; deleted += c.dels; inserted += c.ins;
    if (hunks.length === 0) { hunks.push([c]); continue; }
    const grp = hunks[hunks.length - 1], prev = grp[grp.length - 1];
    if (c.o - (prev.o + prev.dels) <= CONTEXT * 2) grp.push(c); else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < hunks.length; hi++) {
    const grp = hunks[hi], first = grp[0], last = grp[grp.length - 1];
    const oStart = Math.max(0, first.o - CONTEXT), pStart = first.p - (first.o - oStart);
    const tail = Math.min(CONTEXT, n - (last.o + last.dels)), oEnd = last.o + last.dels + tail, pEnd = last.p + last.ins + tail;
    out.push(`@ ${oStart + 1} ${oEnd - oStart} ${pStart + 1} ${pEnd - pStart}\n`);
    let oi = oStart;
    for (let gi = 0; gi < grp.length; gi++) {
      const c = grp[gi];
      while (oi < c.o) { out.push(formatLineJs(oldText, sA[oi], eA[oi], '=')); oi++; }
      for (let d = 0; d < c.dels; d++) out.push(formatLineJs(oldText, sA[c.o + d], eA[c.o + d], '-'));
      for (let k = 0; k < c.ins; k++) out.push(formatLineJs(newText, sB[c.p + k], eB[c.p + k], '+'));
      oi = c.o + c.dels;
    }
    while (oi < oEnd) { out.push(formatLineJs(oldText, sA[oi], eA[oi], '=')); oi++; }
  }
  return out.join('');
}

function run(input) {
  const oldText = input.old, newText = input.new;
  if (oldText === newText) {
    let lines = 0;
    if (oldText.length > 0) { let i = 0; for (;;) { const nl = oldText.indexOf('\n', i); lines++; if (nl === -1 || nl + 1 >= oldText.length) break; i = nl + 1; } }
    return `${FORMAT} old=${lines} new=${lines} hunks=0 deleted=0 inserted=0\n`;
  }
  const wasmOut = runWasmAscii(oldText, newText);
  return wasmOut !== null ? wasmOut : runJs(oldText, newText);
}

function matchKeyJs(buf, pos, end, key) {
  const klen = key.length;
  if (pos + klen + 2 > end || buf[pos] !== 34 || buf[pos + klen + 1] !== 34) return -1;
  for (let i = 0; i < klen; i++) if (buf[pos + 1 + i] !== key.charCodeAt(i)) return -1;
  return pos + klen + 2;
}

function runCasesJsonCoreJs(wasm, pRaw, rawCap, rawLen, slotMax) {
  const pCtx = 64, pMeta = 320;
  const pOutArr = align8(pRaw + rawCap + 64);
  const outArrCap = Math.max(Math.min(rawCap, 3 * 1024 * 1024) + 524288, 2 * 1024 * 1024);
  const pStartsA = align8(pOutArr + outArrCap);
  const pStartsB = align8(pStartsA + (slotMax + 6) * 4);
  const pAIds = align8(pStartsB + (slotMax + 6) * 4);
  const pBIds = align8(pAIds + (slotMax + 6) * 2);
  const pIdMeta = align8(pBIds + (slotMax + 6) * 2);
  const workBase0 = align8(pIdMeta + (slotMax + 6) * 8), pHt = workBase0;

  core.ensureWasmMem(Math.max(workBase0 + 360 * 1024, core.INIT_PAGES * 65536));
  let v = core.getViews(), rawBuf = v.u8.subarray(pRaw, pRaw + rawLen);
  let pos = skipWsJs(rawBuf, 0, rawLen);
  if (pos >= rawLen || rawBuf[pos] !== 91) return null;
  pos = skipWsJs(rawBuf, pos + 1, rawLen);
  if (pos < rawLen && rawBuf[pos] === 93) {
    pos = skipWsJs(rawBuf, pos + 1, rawLen);
    return pos === rawLen ? new Uint8Array([91, 93]) : null;
  }

  let outCursor = 0, flushedChunks = null;
  const flushOut = () => {
    if (outCursor === 0) return true;
    v = core.getViews();
    if (flushedChunks === null) flushedChunks = [];
    flushedChunks.push(v.u8.slice(pOutArr, pOutArr + outCursor));
    outCursor = 0;
    return true;
  };
  const writeByte = (b) => {
    if (outCursor >= outArrCap && !flushOut()) return false;
    v.u8[pOutArr + outCursor++] = b;
    return true;
  };

  if (!writeByte(91)) return null;
  let caseIdx = 0;
  const metaBase = pMeta >> 2, aBase = pAIds >> 1, bBase = pBIds >> 1, idMetaBase = pIdMeta >> 2;

  while (pos < rawLen) {
    if (pos >= rawLen || rawBuf[pos] !== 123) return null;
    pos = skipWsJs(rawBuf, pos + 1, rawLen);

    let gotOld = false, gotNew = false, n = 0, bareA = 0, maxId = 0, m = 0, bareB = 0;

    while (pos < rawLen && rawBuf[pos] !== 125) {
      const kAfterInput = matchKeyJs(rawBuf, pos, rawLen, 'input');
      if (kAfterInput >= 0) {
        pos = skipWsJs(rawBuf, kAfterInput, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
        pos = skipWsJs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 123) return null;
        pos = skipWsJs(rawBuf, pos + 1, rawLen);
        while (pos < rawLen && rawBuf[pos] !== 125) {
          const kOld = matchKeyJs(rawBuf, pos, rawLen, 'old');
          const kNew = kOld < 0 ? matchKeyJs(rawBuf, pos, rawLen, 'new') : -1;
          if (kOld >= 0) {
            pos = skipWsJs(rawBuf, kOld, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipWsJs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 34) return null;
            v.i32[metaBase] = slotMax;
            n = wasm.scanAndInternOld(pRaw, pos, rawLen, pStartsA, pMeta, pHt, pAIds, pIdMeta);
            if (n < 0) return null;
            pos = v.i32[metaBase]; bareA = v.i32[metaBase + 1]; maxId = v.i32[metaBase + 3]; gotOld = true;
          } else if (kNew >= 0) {
            if (!gotOld) return null;
            pos = skipWsJs(rawBuf, kNew, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipWsJs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 34) return null;
            v.i32[metaBase] = slotMax;
            m = wasm.scanAndInternNew(pRaw, pos, rawLen, pStartsB, pMeta, pStartsA, n, bareA, pHt, pAIds, pBIds, pIdMeta, 0);
            if (m < 0) return null;
            pos = v.i32[metaBase]; bareB = v.i32[metaBase + 1]; gotNew = true;
          } else {
            const kEnd = skipJsonString(rawBuf, pos, rawLen); if (kEnd < 0) return null;
            for (let q = pos + 1; q < kEnd - 1; q++) if (rawBuf[q] === 92) return null;
            pos = skipWsJs(rawBuf, kEnd, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipJsonValue(rawBuf, pos + 1, rawLen); if (pos < 0) return null;
          }
          pos = skipWsJs(rawBuf, pos, rawLen);
          if (pos < rawLen && rawBuf[pos] === 44) { pos = skipWsJs(rawBuf, pos + 1, rawLen); continue; }
          if (pos < rawLen && rawBuf[pos] === 125) break;
          return null;
        }
        if (pos >= rawLen || rawBuf[pos] !== 125) return null;
        pos++;
      } else {
        const kEnd = skipJsonString(rawBuf, pos, rawLen); if (kEnd < 0) return null;
        for (let q = pos + 1; q < kEnd - 1; q++) if (rawBuf[q] === 92) return null;
        pos = skipWsJs(rawBuf, kEnd, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
        pos = skipJsonValue(rawBuf, pos + 1, rawLen); if (pos < 0) return null;
      }
      pos = skipWsJs(rawBuf, pos, rawLen);
      if (pos < rawLen && rawBuf[pos] === 44) { pos = skipWsJs(rawBuf, pos + 1, rawLen); continue; }
      if (pos < rawLen && rawBuf[pos] === 125) break;
      return null;
    }

    if (pos >= rawLen || rawBuf[pos] !== 125 || !gotOld || !gotNew) return null;
    pos++;

    if (caseIdx > 0 && !writeByte(44)) return null;
    let prefix = 0; const minNM = n < m ? n : m;
    while (prefix < minNM) { const id = v.u16[aBase + prefix]; if (id !== v.u16[bBase + prefix]) break; const o = idMetaBase + (id << 1); v.i32[o]--; v.i32[o + 1]--; prefix++; }
    let suffix = 0; const maxSuf = minNM - prefix;
    while (suffix < maxSuf) { const id = v.u16[aBase + n - 1 - suffix]; if (id !== v.u16[bBase + m - 1 - suffix]) break; const o = idMetaBase + (id << 1); v.i32[o]--; v.i32[o + 1]--; suffix++; }
    const midN = n - prefix - suffix, midM = m - prefix - suffix;
    const res = solveInternedAndFormatWasm(
      wasm, pCtx, pRaw, pStartsA, n, pRaw, pStartsB, m, prefix, suffix, midN, midM, maxId,
      pAIds + (prefix << 1), pBIds + (prefix << 1), pIdMeta,
      workBase0, true, bareA ? n - 1 : -1, bareB ? m - 1 : -1,
      pOutArr + outCursor, outArrCap - outCursor, 0, 0,
    );
    v = core.getViews();
    rawBuf = v.u8.subarray(pRaw, pRaw + rawLen);
    if (res === null) return null;
    if (res.usedDirect) outCursor += res.outLen;
    else { if (!flushOut()) return null; flushedChunks.push(v.u8.slice(res.pOut, res.pOut + res.outLen)); }

    caseIdx++;
    pos = skipWsJs(rawBuf, pos, rawLen);
    if (pos < rawLen && rawBuf[pos] === 44) { pos = skipWsJs(rawBuf, pos + 1, rawLen); continue; }
    if (pos < rawLen && rawBuf[pos] === 93) {
      pos = skipWsJs(rawBuf, pos + 1, rawLen);
      if (pos !== rawLen) return null;
      break;
    }
    return null;
  }

  if (!writeByte(93)) return null;
  if (flushedChunks === null) return v.u8.subarray(pOutArr, pOutArr + outCursor);
  if (outCursor > 0) flushedChunks.push(v.u8.slice(pOutArr, pOutArr + outCursor));
  return Buffer.concat(flushedChunks);
}

function runCasesJsonBuffer(rawBuf) {
  const rawLen = rawBuf.length, pRaw = 384;
  const wasm = core.ensureWasmMem(Math.max(pRaw + rawLen + 64, core.INIT_PAGES * 65536));
  core.getViews().u8.set(rawBuf, pRaw);
  return runCasesJsonCoreJs(wasm, pRaw, rawLen, rawLen, 65530);
}

function runCasesJsonFile(filePath) {
  const fd = openSync(filePath, 'r');
  let rawLen = 0, wasm;
  const pRaw = 384;
  try {
    rawLen = fstatSync(fd).size;
    wasm = core.ensureWasmMem(Math.max(pRaw + rawLen + 64, core.INIT_PAGES * 65536));
    const u8 = core.getViews().u8;
    let got = 0;
    while (got < rawLen) { const n = readSync(fd, u8, pRaw + got, rawLen - got, got); if (n <= 0) break; got += n; }
    if (got !== rawLen) return null;
  } finally { closeSync(fd); }
  return runCasesJsonCoreJs(wasm, pRaw, rawLen, rawLen, 65530);
}

function resolveLargeChunksJs(u16, i32, aBase, bBase, metaBase, chOB, chPB, chDB, chIB, numCh, prefix) {
  const o = [], p = [], d = [], i = [];
  const pushM = (oo, pp, dd, ii) => {
    const len = o.length;
    if (len > 0 && o[len - 1] + d[len - 1] === oo && p[len - 1] + i[len - 1] === pp) { d[len - 1] += dd; i[len - 1] += ii; }
    else { o.push(oo); p.push(pp); d.push(dd); i.push(ii); }
  };
  for (let k = 0; k < numCh; k++) {
    const dd = i32[chDB + k], ii = i32[chIB + k];
    if (dd < 0 || ii < 0) {
      const baseA = i32[chOB + k], baseB = i32[chPB + k], cn = -dd, cm = -ii;
      const tcList = myersExactPrunedJs(u16AToSignedI32(u16, i32, aBase + baseA, cn, metaBase), cn, u16BToSignedI32(u16, bBase + baseB, cm), cm, cn + cm);
      for (let j = 0; j < tcList.length; j++) { const tc = tcList[j]; pushM(prefix + baseA + tc.o, prefix + baseB + tc.p, tc.dels, tc.ins); }
    } else pushM(i32[chOB + k], i32[chPB + k], dd, ii);
  }
  return { o, p, d, i };
}

module.exports = {
  run, runCasesJsonBuffer, runCasesJsonFile, runCasesJsonCoreJs, solveInternedAndFormatWasm,
  getWasmCore: core.getWasmCore, myersExactPrunedJs, u16AToSignedI32, u16BToSignedI32, resolveLargeChunksJs,
};
