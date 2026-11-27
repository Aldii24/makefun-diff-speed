// Zero-dependency inline WebAssembly bytecode generator for makefun-diff.
// Emits a compact WebAssembly module covering the complete diff pipeline:
// - Single-pass JSON string unescaping + line offset scanning
// - 64-bit SWAR line scanning & i64-accelerated open-addressing line interning
// - Full certified two-level slack decomposition (Patience LIS, crossing pairs,
//   disjoint guarded gap lower bounds, mandatory split refinement, exact Myers)
// - Direct raw-patch and JSON-escaped patch formatting in linear memory.

const I32 = 0x7f;
const I64 = 0x7e;
const VOID = 0x40;

const OP_BLOCK = 0x02;
const OP_LOOP = 0x03;
const OP_IF = 0x04;
const OP_ELSE = 0x05;
const OP_END = 0x0b;
const OP_BR = 0x0c;
const OP_BR_IF = 0x0d;
const OP_RETURN = 0x0f;
const OP_CALL = 0x10;

const OP_LGET = 0x20;
const OP_LSET = 0x21;
const OP_LTEE = 0x22;

const OP_I32_LOAD = 0x28;
const OP_I64_LOAD = 0x29;
const OP_I32_LOAD8_U = 0x2d;
const OP_I32_STORE = 0x36;
const OP_I64_STORE = 0x37;
const OP_I32_STORE8 = 0x3a;

const OP_I32_CONST = 0x41;
const OP_I64_CONST = 0x42;

const OP_I32_EQZ = 0x45;
const OP_I32_EQ = 0x46;
const OP_I32_NE = 0x47;
const OP_I32_LT_S = 0x48;
const OP_I32_GT_S = 0x4a;
const OP_I32_LE_S = 0x4c;
const OP_I32_GE_S = 0x4e;

const OP_I64_EQZ = 0x50;
const OP_I64_NE = 0x52;

const OP_I32_ADD = 0x6a;
const OP_I32_SUB = 0x6b;
const OP_I32_MUL = 0x6c;
const OP_I32_DIV_S = 0x6d;
const OP_I32_DIV_U = 0x6e;
const OP_I32_REM_U = 0x70;
const OP_I32_AND = 0x71;
const OP_I32_OR = 0x72;
const OP_I32_XOR = 0x73;
const OP_I32_SHL = 0x74;
const OP_I32_SHR_S = 0x75;
const OP_I32_SHR_U = 0x76;

const OP_I64_CTZ = 0x7a;
const OP_I64_SUB = 0x7d;
const OP_I64_AND = 0x83;
const OP_I64_OR = 0x84;
const OP_I64_XOR = 0x85;
const OP_I32_WRAP_I64 = 0xa7;

function uleb(out, v) {
  let x = v >>> 0;
  do {
    let b = x & 0x7f;
    x >>>= 7;
    if (x !== 0) b |= 0x80;
    out.push(b);
  } while (x !== 0);
}

function sleb(out, v) {
  let x = v | 0;
  let more = true;
  while (more) {
    let b = x & 0x7f;
    x >>= 7;
    if ((x === 0 && (b & 0x40) === 0) || (x === -1 && (b & 0x40) !== 0)) more = false;
    else b |= 0x80;
    out.push(b);
  }
}

function sleb64(out, v) {
  let x = BigInt(v);
  let more = true;
  while (more) {
    let b = Number(x & 0x7fn);
    x >>= 7n;
    if ((x === 0n && (b & 0x40) === 0) || (x === -1n && (b & 0x40) !== 0)) more = false;
    else b |= 0x80;
    out.push(b);
  }
}

function encodeStr(out, s) {
  uleb(out, s.length);
  for (let i = 0; i < s.length; i++) out.push(s.charCodeAt(i));
}

function section(id, content) {
  const out = [id];
  uleb(out, content.length);
  for (let i = 0; i < content.length; i++) out.push(content[i]);
  return out;
}

class CodeBuilder {
  constructor() { this.b = []; }
  op(c) { this.b.push(c); return this; }
  i32(v) { this.b.push(OP_I32_CONST); sleb(this.b, v); return this; }
  i64(v) { this.b.push(OP_I64_CONST); sleb64(this.b, v); return this; }
  lget(i) { this.b.push(OP_LGET); uleb(this.b, i); return this; }
  lset(i) { this.b.push(OP_LSET); uleb(this.b, i); return this; }
  ltee(i) { this.b.push(OP_LTEE); uleb(this.b, i); return this; }
  load32(off = 0) { this.b.push(OP_I32_LOAD, 0); uleb(this.b, off); return this; }
  load64(off = 0) { this.b.push(OP_I64_LOAD, 0); uleb(this.b, off); return this; }
  load8u(off = 0) { this.b.push(OP_I32_LOAD8_U, 0); uleb(this.b, off); return this; }
  store32(off = 0) { this.b.push(OP_I32_STORE, 0); uleb(this.b, off); return this; }
  store64(off = 0) { this.b.push(OP_I64_STORE, 0); uleb(this.b, off); return this; }
  store8(off = 0) { this.b.push(OP_I32_STORE8, 0); uleb(this.b, off); return this; }
  block(t = VOID) { this.b.push(OP_BLOCK, t); return this; }
  loop(t = VOID) { this.b.push(OP_LOOP, t); return this; }
  iff(t = VOID) { this.b.push(OP_IF, t); return this; }
  els() { this.b.push(OP_ELSE); return this; }
  end() { this.b.push(OP_END); return this; }
  br(d) { this.b.push(OP_BR); uleb(this.b, d); return this; }
  brIf(d) { this.b.push(OP_BR_IF); uleb(this.b, d); return this; }
  ret() { this.b.push(OP_RETURN); return this; }
  call(idx) { this.b.push(OP_CALL); uleb(this.b, idx); return this; }
  memCopy() { this.b.push(0xfc, 0x0a, 0x00, 0x00); return this; }
  memFill() { this.b.push(0xfc, 0x0b, 0x00); return this; }
  addr32(baseLocal, idxLocal) {
    return this.lget(baseLocal).lget(idxLocal).i32(2).op(OP_I32_SHL).op(OP_I32_ADD);
  }
  loadArr32(baseLocal, idxLocal) {
    return this.addr32(baseLocal, idxLocal).load32(0);
  }
  loadArr8(baseLocal, idxLocal) {
    return this.lget(baseLocal).lget(idxLocal).op(OP_I32_ADD).load8u(0);
  }
  // Load pointer from context struct at baseLocal + slot*4
  ctxLoad(ctxLocal, slot) {
    return this.lget(ctxLocal).load32(slot << 2);
  }
  // Address of element idxLocal in i32 array whose pointer is in ctx[slot]
  ctxAddr32(ctxLocal, slot, idxLocal) {
    return this.lget(ctxLocal).load32(slot << 2).lget(idxLocal).i32(2).op(OP_I32_SHL).op(OP_I32_ADD);
  }
  ctxLoad32(ctxLocal, slot, idxLocal) {
    return this.ctxAddr32(ctxLocal, slot, idxLocal).load32(0);
  }
  ctxLoad8(ctxLocal, slot, idxLocal) {
    return this.lget(ctxLocal).load32(slot << 2).lget(idxLocal).op(OP_I32_ADD).load8u(0);
  }
}

function encodeFunc(locals, builder) {
  const groups = [];
  for (const t of locals) {
    if (groups.length > 0 && groups[groups.length - 1][1] === t) groups[groups.length - 1][0]++;
    else groups.push([1, t]);
  }
  const body = [];
  uleb(body, groups.length);
  for (const [cnt, t] of groups) { uleb(body, cnt); body.push(t); }
  for (let i = 0; i < builder.b.length; i++) body.push(builder.b[i]);
  body.push(OP_END);
  const out = [];
  uleb(out, body.length);
  for (let i = 0; i < body.length; i++) out.push(body[i]);
  return out;
}

// Function indices:
// 0: eqBytes(p1, p2, len) -> i32
// 1: hashSlice(base, len) -> i32
// 2: scanLines(ptr, len, pStarts) -> i32
// 3: internMiddle(ptrA, pStartsA, ptrB, pStartsB, prefix, midN, midM, htSize, pHtId, pHtHash, pIdStart, pIdEnd, pAIds, pBIds, pCntA, pCntB, pFirstPosA) -> i32
// 4: patienceLis(pAIds, n, pFlags, pPosB, pTailsVal, pTailsIdx, pMatchA, pMatchB, pPrevMatch, pOutMc) -> i32
// 5: smallEditDist(pA, pB, x0, x1, y0, y1, pV) -> i32
// 6: myersChunk(pA, pB, baseA, n, baseB, m, pVP, pVC, pTrace, pOff, pOpKind, pOpX, pOpY) -> i32
// 7: writeUint(dst, val) -> i32
// 8: formatPatch(ptrA, pStartsA, n, ptrB, pStartsB, m, pChO, pChP, pChDels, pChIns, numChanges, pOut, pHunkBounds) -> i32
// 9: unescapeJsonAndScan(pRaw, pos, rawEnd, pDst, pStarts, pOutMeta) -> i32
// 10: formatPatchJson(ptrA, pStartsA, n, ptrB, pStartsB, m, pChO, pChP, pChDels, pChIns, numChanges, pOut, pHunkBounds) -> i32
// 11: pushChangeWasm(ctx, o, p, dels, ins) -> void
// 12: solveLeafWasm(ctx, baseA, cn, baseB, cm) -> i32 (0=ok, -1=too large)
// 13: solveCertifiedWasm(ctx) -> i32 (returns numCh, or -1 for JS fallback)

// Context struct slots (Int32Array at pCtx):
// 0: pAIds      1: midN       2: pBIds      3: midM       4: pCntA      5: pCntB
// 6: maxId      7: prefix     8: pPosB      9: pFlags     10: pTailsVal 11: pTailsIdx
// 12: pMatchA   13: pMatchB   14: pPrevM    15: pAncA     16: pAncB     17: pLisUsed
// 18: pOutMc    19: pSmallV   20: pChunkVP  21: pChunkVC  22: pChunkOff 23: pOpKind
// 24: pOpX      25: pOpY      26: pChunkTr  27: pChO      28: pChP      29: pChDels
// 30: pChIns    31: numCh     32: pGX0      33: pGY0      34: pGX1      35: pGY1
// 36: pGC       37: pGU       38: pGPot     39: pGLAnc    40: pGRAnc    41: pGW
// 42: pTakeL    43: pTakeR    44: pWideId   45: pWideLo   46: pWideHi   47: pNextFree
// 48: pSplitA   49: pSplitB   50: pSplitG

function buildEqBytes() {
  const c = new CodeBuilder();
  c.block().loop()
    .lget(2).i32(8).op(OP_I32_LT_S).brIf(1)
    .lget(0).load64(0).lget(1).load64(0).op(OP_I64_NE).iff().i32(0).ret().end()
    .lget(0).i32(8).op(OP_I32_ADD).lset(0)
    .lget(1).i32(8).op(OP_I32_ADD).lset(1)
    .lget(2).i32(8).op(OP_I32_SUB).lset(2)
    .br(0)
  .end().end();
  c.lget(2).i32(4).op(OP_I32_GE_S).iff()
    .lget(0).load32(0).lget(1).load32(0).op(OP_I32_NE).iff().i32(0).ret().end()
    .lget(0).i32(4).op(OP_I32_ADD).lset(0)
    .lget(1).i32(4).op(OP_I32_ADD).lset(1)
    .lget(2).i32(4).op(OP_I32_SUB).lset(2)
  .end();
  c.block().loop()
    .lget(2).op(OP_I32_EQZ).brIf(1)
    .lget(0).load8u(0).lget(1).load8u(0).op(OP_I32_NE).iff().i32(0).ret().end()
    .lget(0).i32(1).op(OP_I32_ADD).lset(0)
    .lget(1).i32(1).op(OP_I32_ADD).lset(1)
    .lget(2).i32(1).op(OP_I32_SUB).lset(2)
    .br(0)
  .end().end();
  c.i32(1);
  return encodeFunc([], c);
}

function buildHashSlice() {
  const c = new CodeBuilder();
  c.i32(-2128831035).lget(1).op(OP_I32_XOR).lset(2);
  c.lget(1).i32(4).op(OP_I32_GE_S).iff()
    .lget(2).lget(0).load32(0).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).lset(2)
    .lget(2).lget(0).lget(1).op(OP_I32_ADD).i32(4).op(OP_I32_SUB).load32(0).op(OP_I32_XOR).i32(-1028477387).op(OP_I32_MUL).lset(2)
    .lget(1).i32(8).op(OP_I32_GE_S).iff()
      .lget(0).lget(1).i32(1).op(OP_I32_SHR_U).op(OP_I32_ADD).i32(2).op(OP_I32_SUB).lset(4)
      .lget(2).lget(4).load32(0).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).lset(2)
    .end()
    .lget(1).i32(16).op(OP_I32_GE_S).iff()
      .lget(2).lget(0).lget(1).i32(2).op(OP_I32_SHR_U).op(OP_I32_ADD).load32(0).op(OP_I32_XOR).i32(-1028477387).op(OP_I32_MUL).lset(2)
    .end()
  .els()
    .i32(0).lset(3)
    .block().loop()
      .lget(3).lget(1).op(OP_I32_GE_S).brIf(1)
      .lget(2).lget(0).lget(3).op(OP_I32_ADD).load8u(0).op(OP_I32_XOR).i32(16777619).op(OP_I32_MUL).lset(2)
      .lget(3).i32(1).op(OP_I32_ADD).lset(3)
      .br(0)
    .end().end()
  .end();
  c.lget(2).lget(2).i32(16).op(OP_I32_SHR_U).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).ltee(2)
   .lget(2).i32(13).op(OP_I32_SHR_U).op(OP_I32_XOR);
  return encodeFunc([I32, I32, I32], c);
}

function buildScanLines() {
  const c = new CodeBuilder();
  c.lget(1).op(OP_I32_EQZ).iff().lget(2).i32(0).store32(0).i32(0).ret().end();
  c.lget(2).i32(0).store32(0);
  c.i32(0).lset(3).i32(0).lset(4);
  c.lget(1).i32(8).op(OP_I32_SUB).lset(5);
  const NL_BROADCAST = 0x0a0a0a0a0a0a0a0an;
  const LO_BITS = 0x0101010101010101n;
  const HI_BITS = -0x7f7f7f7f7f7f7f80n;
  c.block().loop()
    .lget(3).lget(5).op(OP_I32_GT_S).brIf(1)
    .lget(0).lget(3).op(OP_I32_ADD).load64(0).i64(NL_BROADCAST).op(OP_I64_XOR).ltee(6)
    .i64(LO_BITS).op(OP_I64_SUB)
    .lget(6).i64(-1n).op(OP_I64_XOR).op(OP_I64_AND)
    .i64(HI_BITS).op(OP_I64_AND)
    .ltee(7).op(OP_I64_EQZ).iff()
      .lget(3).i32(8).op(OP_I32_ADD).lset(3).br(1)
    .end()
    .block().loop()
      .lget(7).op(OP_I64_EQZ).brIf(1)
      .lget(7).op(OP_I64_CTZ).op(OP_I32_WRAP_I64).i32(3).op(OP_I32_SHR_U).lset(8)
      .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
      .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
      .lget(3).lget(8).op(OP_I32_ADD).i32(1).op(OP_I32_ADD).store32(0)
      .lget(7).lget(7).i64(1n).op(OP_I64_SUB).op(OP_I64_AND).lset(7)
      .br(0)
    .end().end()
    .lget(3).i32(8).op(OP_I32_ADD).lset(3)
    .br(0)
  .end().end();
  c.block().loop()
    .lget(3).lget(1).op(OP_I32_GE_S).brIf(1)
    .lget(0).lget(3).op(OP_I32_ADD).load8u(0).i32(10).op(OP_I32_EQ).iff()
      .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
      .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
      .lget(3).i32(1).op(OP_I32_ADD).store32(0)
    .end()
    .lget(3).i32(1).op(OP_I32_ADD).lset(3)
    .br(0)
  .end().end();
  c.loadArr32(2, 4).lget(1).op(OP_I32_LT_S).iff()
    .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
    .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
    .lget(1).store32(0)
  .end();
  c.lget(4);
  return encodeFunc([I32, I32, I32, I64, I64, I32], c);
}

function buildInternMiddle() {
  const c = new CodeBuilder();
  c.lget(7).i32(1).op(OP_I32_SUB).lset(17);
  c.lget(8).i32(0).lget(7).i32(2).op(OP_I32_SHL).memFill();
  c.i32(1).lset(18);
  c.i32(0).lset(19);
  c.block().loop()
    .lget(19).lget(5).op(OP_I32_GE_S).brIf(1)
    .lget(4).lget(19).op(OP_I32_ADD).ltee(31)
    .i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(27)
    .load32(0).lset(20)
    .lget(27).load32(4).lset(21)
    .lget(21).lget(20).op(OP_I32_SUB).lset(22)
    .lget(0).lget(20).op(OP_I32_ADD).lget(22).call(1).lset(23)
    .lget(23).lget(17).op(OP_I32_AND).lset(24)
    .block().loop()
      .loadArr32(8, 24).ltee(26)
      .op(OP_I32_EQZ).iff()
        .lget(18).lset(25)
        .lget(18).i32(1).op(OP_I32_ADD).lset(18)
        .addr32(8, 24).lget(25).store32(0)
        .addr32(9, 24).lget(23).store32(0)
        .addr32(10, 25).lget(20).store32(0)
        .addr32(11, 25).lget(21).store32(0)
        .addr32(14, 25).i32(0).store32(0)
        .addr32(16, 25).lget(19).store32(0)
        .br(2)
      .end()
      .loadArr32(9, 24).lget(23).op(OP_I32_EQ).iff()
        .loadArr32(10, 26).lset(27)
        .loadArr32(11, 26).lget(27).op(OP_I32_SUB).lget(22).op(OP_I32_EQ).iff()
          .lget(0).lget(20).op(OP_I32_ADD).lget(0).lget(27).op(OP_I32_ADD).lget(22).call(0).iff()
            .lget(26).lset(25).br(4)
          .end()
        .end()
      .end()
      .lget(24).i32(1).op(OP_I32_ADD).lget(17).op(OP_I32_AND).lset(24)
      .br(0)
    .end().end()
    .addr32(12, 19).lget(25).store32(0)
    .addr32(14, 25).loadArr32(14, 25).i32(1).op(OP_I32_ADD).store32(0)
    .lget(19).i32(1).op(OP_I32_ADD).lset(19)
    .br(0)
  .end().end();

  c.lget(15).i32(0).lget(18).i32(1).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).memFill();

  c.i32(0).lset(28).i32(0).lset(19);
  c.block().loop()
    .lget(19).lget(6).op(OP_I32_GE_S).brIf(1)
    .lget(4).lget(19).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(3).op(OP_I32_ADD).ltee(27)
    .load32(0).lset(20)
    .lget(27).load32(4).lset(21)
    .lget(21).lget(20).op(OP_I32_SUB).lset(22)
    .block()
      .lget(28).lget(5).op(OP_I32_GE_S).brIf(0)
      .lget(4).lget(28).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(27)
      .load32(0).lset(29)
      .lget(27).load32(4).lset(30)
      .lget(30).lget(29).op(OP_I32_SUB).lget(22).op(OP_I32_EQ).iff()
        .lget(2).lget(20).op(OP_I32_ADD).lget(0).lget(29).op(OP_I32_ADD).lget(22).call(0).iff()
          .loadArr32(12, 28).lset(25)
          .addr32(13, 19).lget(25).store32(0)
          .addr32(15, 25).loadArr32(15, 25).i32(1).op(OP_I32_ADD).store32(0)
          .lget(28).i32(1).op(OP_I32_ADD).lset(28)
          .lget(19).i32(1).op(OP_I32_ADD).lset(19)
          .br(3)
        .end()
      .end()
      .lget(28).i32(1).op(OP_I32_ADD).lget(5).op(OP_I32_GE_S).brIf(0)
      .lget(4).lget(28).op(OP_I32_ADD).i32(1).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(27)
      .load32(0).lset(29)
      .lget(27).load32(4).lset(30)
      .lget(30).lget(29).op(OP_I32_SUB).lget(22).op(OP_I32_EQ).iff()
        .lget(2).lget(20).op(OP_I32_ADD).lget(0).lget(29).op(OP_I32_ADD).lget(22).call(0).iff()
          .lget(28).i32(1).op(OP_I32_ADD).lset(31)
          .loadArr32(12, 31).lset(25)
          .addr32(13, 19).lget(25).store32(0)
          .addr32(15, 25).loadArr32(15, 25).i32(1).op(OP_I32_ADD).store32(0)
          .lget(28).i32(2).op(OP_I32_ADD).lset(28)
          .lget(19).i32(1).op(OP_I32_ADD).lset(19)
          .br(3)
        .end()
      .end()
    .end()
    .lget(2).lget(20).op(OP_I32_ADD).lget(22).call(1).lset(23)
    .lget(23).lget(17).op(OP_I32_AND).lset(24)
    .i32(-2).lset(25)
    .block().loop()
      .loadArr32(8, 24).ltee(26).op(OP_I32_EQZ).brIf(1)
      .loadArr32(9, 24).lget(23).op(OP_I32_EQ).iff()
        .loadArr32(10, 26).lset(27)
        .loadArr32(11, 26).lget(27).op(OP_I32_SUB).lget(22).op(OP_I32_EQ).iff()
          .lget(2).lget(20).op(OP_I32_ADD).lget(0).lget(27).op(OP_I32_ADD).lget(22).call(0).iff()
            .lget(26).lset(25).br(4)
          .end()
        .end()
      .end()
      .lget(24).i32(1).op(OP_I32_ADD).lget(17).op(OP_I32_AND).lset(24)
      .br(0)
    .end().end()
    .addr32(13, 19).lget(25).store32(0)
    .lget(25).i32(0).op(OP_I32_GT_S).iff()
      .addr32(15, 25).loadArr32(15, 25).i32(1).op(OP_I32_ADD).store32(0)
      .loadArr32(14, 25).i32(1).op(OP_I32_EQ).iff()
        .loadArr32(16, 25).i32(1).op(OP_I32_ADD).lset(28)
      .els()
        .lget(28).i32(1).op(OP_I32_ADD).lset(28)
      .end()
    .end()
    .lget(19).i32(1).op(OP_I32_ADD).lset(19)
    .br(0)
  .end().end();

  c.i32(0).lset(19);
  c.block().loop()
    .lget(19).lget(5).op(OP_I32_GE_S).brIf(1)
    .loadArr32(12, 19).lset(25)
    .loadArr32(15, 25).op(OP_I32_EQZ).iff().addr32(12, 19).i32(-1).store32(0).end()
    .lget(19).i32(1).op(OP_I32_ADD).lset(19)
    .br(0)
  .end().end();
  c.lget(18);
  return encodeFunc(new Array(15).fill(I32), c);
}

function buildPatienceLis() {
  const c = new CodeBuilder();
  c.i32(0).lset(16).i32(0).lset(17).i32(0).lset(10);
  c.block().loop()
    .lget(10).lget(1).op(OP_I32_GE_S).brIf(1)
    .loadArr32(0, 10).ltee(11).i32(0).op(OP_I32_GT_S).iff()
      .loadArr8(2, 11).i32(1).op(OP_I32_AND).iff()
        .loadArr32(3, 11).i32(1).op(OP_I32_SUB).lset(12)
        .lget(17).op(OP_I32_EQZ).iff()
          .i32(0).lset(13)
        .els()
          .lget(17).i32(1).op(OP_I32_SUB).lset(15)
          .loadArr32(4, 15).lget(12).op(OP_I32_LT_S).iff()
            .lget(17).lset(13)
          .els()
            .i32(0).lset(13).lget(17).lset(14)
            .block().loop()
              .lget(13).lget(14).op(OP_I32_GE_S).brIf(1)
              .lget(13).lget(14).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_U).lset(15)
              .loadArr32(4, 15).lget(12).op(OP_I32_LT_S).iff()
                .lget(15).i32(1).op(OP_I32_ADD).lset(13)
              .els()
                .lget(15).lset(14)
              .end()
              .br(0)
            .end().end()
          .end()
        .end()
        .addr32(6, 16).lget(10).store32(0)
        .addr32(7, 16).lget(12).store32(0)
        .addr32(8, 16)
          .lget(13).i32(0).op(OP_I32_GT_S).iff(I32)
            .lget(13).i32(1).op(OP_I32_SUB).lset(15).loadArr32(5, 15)
          .els().i32(-1).end()
        .store32(0)
        .addr32(4, 13).lget(12).store32(0)
        .addr32(5, 13).lget(16).store32(0)
        .lget(13).lget(17).op(OP_I32_EQ).iff().lget(17).i32(1).op(OP_I32_ADD).lset(17).end()
        .lget(16).i32(1).op(OP_I32_ADD).lset(16)
      .end()
    .end()
    .lget(10).i32(1).op(OP_I32_ADD).lset(10)
    .br(0)
  .end().end();
  c.lget(9).lget(16).store32(0);
  c.lget(17);
  return encodeFunc(new Array(8).fill(I32), c);
}

function buildSmallEditDist() {
  const c = new CodeBuilder();
  c.block().loop()
    .lget(2).lget(3).op(OP_I32_GE_S).brIf(1)
    .lget(4).lget(5).op(OP_I32_GE_S).brIf(1)
    .loadArr32(0, 2).loadArr32(1, 4).op(OP_I32_NE).brIf(1)
    .lget(2).i32(1).op(OP_I32_ADD).lset(2)
    .lget(4).i32(1).op(OP_I32_ADD).lset(4)
    .br(0)
  .end().end();
  c.block().loop()
    .lget(3).lget(2).op(OP_I32_LE_S).brIf(1)
    .lget(5).lget(4).op(OP_I32_LE_S).brIf(1)
    .lget(3).i32(1).op(OP_I32_SUB).lset(13)
    .lget(5).i32(1).op(OP_I32_SUB).lset(14)
    .loadArr32(0, 13).loadArr32(1, 14).op(OP_I32_NE).brIf(1)
    .lget(13).lset(3).lget(14).lset(5)
    .br(0)
  .end().end();
  c.lget(3).lget(2).op(OP_I32_SUB).lset(7);
  c.lget(5).lget(4).op(OP_I32_SUB).lset(8);
  c.lget(7).op(OP_I32_EQZ).iff().lget(8).ret().end();
  c.lget(8).op(OP_I32_EQZ).iff().lget(7).ret().end();
  c.lget(7).i32(1).op(OP_I32_EQ).iff()
    .loadArr32(0, 2).ltee(16).i32(0).op(OP_I32_GE_S).iff()
      .lget(4).lset(14)
      .block().loop()
        .lget(14).lget(5).op(OP_I32_GE_S).brIf(1)
        .loadArr32(1, 14).lget(16).op(OP_I32_EQ).iff().lget(8).i32(1).op(OP_I32_SUB).ret().end()
        .lget(14).i32(1).op(OP_I32_ADD).lset(14).br(0)
      .end().end()
    .end()
    .lget(8).i32(1).op(OP_I32_ADD).ret()
  .end();
  c.lget(8).i32(1).op(OP_I32_EQ).iff()
    .loadArr32(1, 4).ltee(16).i32(0).op(OP_I32_GE_S).iff()
      .lget(2).lset(13)
      .block().loop()
        .lget(13).lget(3).op(OP_I32_GE_S).brIf(1)
        .loadArr32(0, 13).lget(16).op(OP_I32_EQ).iff().lget(7).i32(1).op(OP_I32_SUB).ret().end()
        .lget(13).i32(1).op(OP_I32_ADD).lset(13).br(0)
      .end().end()
    .end()
    .lget(7).i32(1).op(OP_I32_ADD).ret()
  .end();
  c.lget(7).lget(8).op(OP_I32_ADD).lset(9);
  c.lget(9).i32(1).op(OP_I32_ADD).lset(10);
  c.addr32(6, 10).i32(0).store32(0);
  c.i32(1).lset(11);
  c.block().loop()
    .lget(11).lget(9).op(OP_I32_GT_S).brIf(1)
    .i32(0).lget(11).op(OP_I32_SUB).lset(12)
    .block().loop()
      .lget(12).lget(11).op(OP_I32_GT_S).brIf(1)
      .lget(10).lget(12).op(OP_I32_ADD).lset(15)
      .lget(12).i32(0).lget(11).op(OP_I32_SUB).op(OP_I32_EQ).iff()
        .lget(15).i32(1).op(OP_I32_ADD).lset(16).loadArr32(6, 16).lset(13)
      .els()
        .lget(12).lget(11).op(OP_I32_NE).iff()
          .lget(15).i32(1).op(OP_I32_SUB).lset(16).loadArr32(6, 16)
          .lget(15).i32(1).op(OP_I32_ADD).lset(16).loadArr32(6, 16)
          .op(OP_I32_LT_S).iff().loadArr32(6, 16).lset(13)
          .els().lget(15).i32(1).op(OP_I32_SUB).lset(16).loadArr32(6, 16).i32(1).op(OP_I32_ADD).lset(13).end()
        .els()
          .lget(15).i32(1).op(OP_I32_SUB).lset(16).loadArr32(6, 16).i32(1).op(OP_I32_ADD).lset(13)
        .end()
      .end()
      .lget(13).lget(12).op(OP_I32_SUB).lset(14)
      .block().loop()
        .lget(13).lget(7).op(OP_I32_GE_S).brIf(1)
        .lget(14).lget(8).op(OP_I32_GE_S).brIf(1)
        .lget(2).lget(13).op(OP_I32_ADD).lset(16).loadArr32(0, 16)
        .lget(4).lget(14).op(OP_I32_ADD).lset(16).loadArr32(1, 16)
        .op(OP_I32_NE).brIf(1)
        .lget(13).i32(1).op(OP_I32_ADD).lset(13)
        .lget(14).i32(1).op(OP_I32_ADD).lset(14)
        .br(0)
      .end().end()
      .addr32(6, 15).lget(13).store32(0)
      .lget(13).lget(7).op(OP_I32_GE_S).iff().lget(14).lget(8).op(OP_I32_GE_S).iff().lget(11).ret().end().end()
      .lget(12).i32(2).op(OP_I32_ADD).lset(12)
      .br(0)
    .end().end()
    .lget(11).i32(1).op(OP_I32_ADD).lset(11)
    .br(0)
  .end().end();
  c.lget(9);
  return encodeFunc(new Array(10).fill(I32), c);
}

function buildMyersChunk() {
  const c = new CodeBuilder();
  c.lget(3).lget(5).op(OP_I32_ADD).lset(13);
  c.lget(13).i32(1).op(OP_I32_ADD).lset(14);
  c.addr32(6, 14).i32(0).store32(0);
  c.lget(9).i32(0).store32(0);
  c.lget(8).i32(0).store32(0);
  c.i32(1).lset(15).i32(-1).lset(25).i32(1).lset(16);
  c.block().loop()
    .lget(16).lget(13).op(OP_I32_GT_S).brIf(1)
    .addr32(9, 16).lget(15).store32(0)
    .i32(0).lget(16).op(OP_I32_SUB).lset(17)
    .block().loop()
      .lget(17).lget(16).op(OP_I32_GT_S).brIf(1)
      .lget(14).lget(17).op(OP_I32_ADD).lset(18)
      .lget(17).i32(0).lget(16).op(OP_I32_SUB).op(OP_I32_GT_S).iff(I32)
        .lget(18).i32(1).op(OP_I32_SUB).lset(26).loadArr32(6, 26)
      .els().i32(-1).end().lset(19)
      .lget(17).lget(16).op(OP_I32_LT_S).iff(I32)
        .lget(18).i32(1).op(OP_I32_ADD).lset(26).loadArr32(6, 26)
      .els().i32(-1).end().lset(20)
      .lget(19).i32(0).op(OP_I32_GE_S).iff(I32)
        .lget(19).lget(3).op(OP_I32_LT_S).iff(I32).lget(19).i32(1).op(OP_I32_ADD).els().i32(-1).end()
      .els().i32(-1).end().lset(21)
      .lget(20).i32(0).op(OP_I32_GE_S).iff(I32)
        .lget(20).lget(17).op(OP_I32_SUB).i32(1).op(OP_I32_SUB).lget(5).op(OP_I32_LT_S).iff(I32).lget(20).els().i32(-1).end()
      .els().i32(-1).end().lset(22)
      .lget(21).i32(0).op(OP_I32_LT_S).iff()
        .lget(22).i32(0).op(OP_I32_LT_S).iff()
          .addr32(7, 18).i32(-1).store32(0)
          .addr32(8, 15).i32(-1).store32(0)
          .lget(15).i32(1).op(OP_I32_ADD).lset(15)
          .lget(17).i32(2).op(OP_I32_ADD).lset(17)
          .br(2)
        .end()
      .end()
      .lget(21).lget(22).op(OP_I32_GE_S).iff(I32).lget(21).els().lget(22).end().lset(23)
      .lget(23).lget(17).op(OP_I32_SUB).lset(24)
      .block().loop()
        .lget(23).lget(3).op(OP_I32_GE_S).brIf(1)
        .lget(24).lget(5).op(OP_I32_GE_S).brIf(1)
        .lget(2).lget(23).op(OP_I32_ADD).lset(26).loadArr32(0, 26)
        .lget(4).lget(24).op(OP_I32_ADD).lset(26).loadArr32(1, 26)
        .op(OP_I32_NE).brIf(1)
        .lget(23).i32(1).op(OP_I32_ADD).lset(23)
        .lget(24).i32(1).op(OP_I32_ADD).lset(24)
        .br(0)
      .end().end()
      .addr32(7, 18).lget(23).store32(0)
      .addr32(8, 15).lget(23).store32(0)
      .lget(15).i32(1).op(OP_I32_ADD).lset(15)
      .lget(23).lget(3).op(OP_I32_GE_S).iff()
        .lget(24).lget(5).op(OP_I32_GE_S).iff()
          .lget(16).lset(25).br(5)
        .end()
      .end()
      .lget(17).i32(2).op(OP_I32_ADD).lset(17)
      .br(0)
    .end().end()
    .lget(6).lset(26).lget(7).lset(6).lget(26).lset(7)
    .lget(16).i32(1).op(OP_I32_ADD).lset(16)
    .br(0)
  .end().end();

  c.lget(3).lget(5).op(OP_I32_SUB).lset(17).lget(25).lset(16);
  c.block().loop()
    .lget(16).i32(1).op(OP_I32_LT_S).brIf(1)
    .lget(16).i32(1).op(OP_I32_SUB).lset(26)
    .loadArr32(9, 26).lset(27)
    .lget(17).i32(1).op(OP_I32_SUB).lset(28)
    .lget(17).i32(1).op(OP_I32_ADD).lset(29)
    .lget(28).i32(0).lget(26).op(OP_I32_SUB).op(OP_I32_GE_S).iff(I32)
      .lget(28).lget(26).op(OP_I32_LE_S).iff(I32)
        .lget(27).lget(28).lget(26).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).op(OP_I32_ADD).lset(18).loadArr32(8, 18)
      .els().i32(-1).end()
    .els().i32(-1).end().lset(19)
    .lget(29).i32(0).lget(26).op(OP_I32_SUB).op(OP_I32_GE_S).iff(I32)
      .lget(29).lget(26).op(OP_I32_LE_S).iff(I32)
        .lget(27).lget(29).lget(26).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).op(OP_I32_ADD).lset(18).loadArr32(8, 18)
      .els().i32(-1).end()
    .els().i32(-1).end().lset(20)
    .lget(19).i32(0).op(OP_I32_GE_S).iff(I32)
      .lget(19).lget(3).op(OP_I32_LT_S).iff(I32).lget(19).i32(1).op(OP_I32_ADD).els().i32(-1).end()
    .els().i32(-1).end().lset(21)
    .lget(20).i32(0).op(OP_I32_GE_S).iff(I32)
      .lget(20).lget(17).op(OP_I32_SUB).i32(1).op(OP_I32_SUB).lget(5).op(OP_I32_LT_S).iff(I32).lget(20).els().i32(-1).end()
    .els().i32(-1).end().lset(22)
    .lget(21).lget(22).op(OP_I32_GE_S).iff()
      .lget(10).lget(26).op(OP_I32_ADD).i32(0).store8(0)
      .addr32(11, 26).lget(2).lget(19).op(OP_I32_ADD).store32(0)
      .addr32(12, 26).lget(4).lget(19).op(OP_I32_ADD).lget(28).op(OP_I32_SUB).store32(0)
      .lget(28).lset(17)
    .els()
      .lget(10).lget(26).op(OP_I32_ADD).i32(1).store8(0)
      .addr32(11, 26).lget(2).lget(20).op(OP_I32_ADD).store32(0)
      .addr32(12, 26).lget(4).lget(20).op(OP_I32_ADD).lget(29).op(OP_I32_SUB).store32(0)
      .lget(29).lset(17)
    .end()
    .lget(26).lset(16).br(0)
  .end().end();
  c.lget(25);
  return encodeFunc(new Array(17).fill(I32), c);
}

function buildWriteUint() {
  const c = new CodeBuilder();
  c.lget(1).op(OP_I32_EQZ).iff().lget(0).i32(48).store8(0).lget(0).i32(1).op(OP_I32_ADD).ret().end();
  c.lget(0).lset(2).lget(0).lset(3);
  c.block().loop()
    .lget(1).op(OP_I32_EQZ).brIf(1)
    .lget(3).lget(1).i32(10).op(OP_I32_REM_U).i32(48).op(OP_I32_ADD).store8(0)
    .lget(1).i32(10).op(OP_I32_DIV_U).lset(1)
    .lget(3).i32(1).op(OP_I32_ADD).lset(3).br(0)
  .end().end();
  c.lget(3).lset(0).lget(3).i32(1).op(OP_I32_SUB).lset(3);
  c.block().loop()
    .lget(2).lget(3).op(OP_I32_GE_S).brIf(1)
    .lget(2).load8u(0).lset(4)
    .lget(2).lget(3).load8u(0).store8(0)
    .lget(3).lget(4).store8(0)
    .lget(2).i32(1).op(OP_I32_ADD).lset(2)
    .lget(3).i32(1).op(OP_I32_SUB).lset(3).br(0)
  .end().end();
  c.lget(0);
  return encodeFunc([I32, I32, I32], c);
}

function emitAscii(c, dstLocal, str) {
  for (let i = 0; i < str.length; i++) c.lget(dstLocal).i32(str.charCodeAt(i)).store8(i);
  c.lget(dstLocal).i32(str.length).op(OP_I32_ADD).lset(dstLocal);
}

function emitCopyLine(c, dstLocal, opChar, ptrBaseLocal, pStartsLocal, lineIdxLocal, bareIdxLocal, sLocal, lenLocal) {
  c.lget(dstLocal).i32(opChar).store8(0);
  c.lget(dstLocal).i32(1).op(OP_I32_ADD).lset(dstLocal);
  c.addr32(pStartsLocal, lineIdxLocal).ltee(sLocal);
  c.load32(4).lget(sLocal).load32(0).ltee(sLocal).op(OP_I32_SUB).lset(lenLocal);
  c.lget(dstLocal).lget(ptrBaseLocal).lget(sLocal).op(OP_I32_ADD).lget(lenLocal).memCopy();
  c.lget(dstLocal).lget(lenLocal).op(OP_I32_ADD).lset(dstLocal);
  c.lget(lineIdxLocal).lget(bareIdxLocal).op(OP_I32_EQ).iff()
    .lget(dstLocal).i32(10).store8(0).lget(dstLocal).i32(37).store8(1).lget(dstLocal).i32(10).store8(2)
    .lget(dstLocal).i32(3).op(OP_I32_ADD).lset(dstLocal)
  .end();
}

function emitCopyLineJson(c, dstLocal, opChar, ptrBaseLocal, pStartsLocal, lineIdxLocal, bareIdxLocal, sLocal, endLocal, chLocal, end8Local, wLocal, x1Local, x2Local, badLocal) {
  const LO_BITS = 0x0101010101010101n;
  const HI_BITS = -0x7f7f7f7f7f7f7f80n; // 0x8080808080808080
  const SP_BITS = 0x2020202020202020n;
  const QT_BITS = 0x2222222222222222n;
  const BS_BITS = 0x5c5c5c5c5c5c5c5cn;

  // Write opChar ('=', '-', '+')
  c.lget(dstLocal).i32(opChar).store8(0);
  c.lget(dstLocal).i32(1).op(OP_I32_ADD).lset(dstLocal);
  // s = ptrBase + starts[idx]; end = ptrBase + starts[idx+1]
  c.addr32(pStartsLocal, lineIdxLocal).ltee(sLocal);
  c.load32(4).lget(ptrBaseLocal).op(OP_I32_ADD).lset(endLocal);
  c.lget(sLocal).load32(0).lget(ptrBaseLocal).op(OP_I32_ADD).lset(sLocal);
  c.lget(endLocal).i32(8).op(OP_I32_SUB).lset(end8Local);

  // 64-bit SWAR fast copy of 8 printable ASCII bytes at a time
  c.block().loop()
    .lget(sLocal).lget(end8Local).op(OP_I32_GT_S).brIf(1)
    .lget(sLocal).load64(0).ltee(wLocal)
    .lget(wLocal).i64(SP_BITS).op(OP_I64_SUB).op(OP_I64_OR)
    .lget(wLocal).i64(QT_BITS).op(OP_I64_XOR).ltee(x1Local)
    .i64(LO_BITS).op(OP_I64_SUB).lget(x1Local).i64(-1n).op(OP_I64_XOR).op(OP_I64_AND).op(OP_I64_OR)
    .lget(wLocal).i64(BS_BITS).op(OP_I64_XOR).ltee(x2Local)
    .i64(LO_BITS).op(OP_I64_SUB).lget(x2Local).i64(-1n).op(OP_I64_XOR).op(OP_I64_AND).op(OP_I64_OR)
    .i64(HI_BITS).op(OP_I64_AND).ltee(badLocal)
    .op(OP_I64_EQZ).iff()
      .lget(dstLocal).lget(wLocal).store64(0)
      .lget(dstLocal).i32(8).op(OP_I32_ADD).lset(dstLocal)
      .lget(sLocal).i32(8).op(OP_I32_ADD).lset(sLocal)
      .br(1)
    .end()
    // Advance past clean prefix before first escapable byte
    .lget(badLocal).op(OP_I64_CTZ).op(OP_I32_WRAP_I64).i32(3).op(OP_I32_SHR_U).ltee(chLocal)
    .i32(0).op(OP_I32_GT_S).iff()
      .lget(dstLocal).lget(wLocal).store64(0)
      .lget(dstLocal).lget(chLocal).op(OP_I32_ADD).lset(dstLocal)
      .lget(sLocal).lget(chLocal).op(OP_I32_ADD).lset(sLocal)
    .end()
    // Escape the single byte at sLocal
    .lget(sLocal).load8u(0).lset(chLocal)
    .lget(chLocal).i32(10).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(110).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(13).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(114).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(34).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(34).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(92).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(92).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(9).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(116).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(8).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(98).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(12).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(102).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(117).store8(1)
      .lget(dstLocal).i32(48).store8(2).lget(dstLocal).i32(48).store8(3)
      .lget(dstLocal).lget(chLocal).i32(4).op(OP_I32_SHR_U).i32(48).op(OP_I32_ADD).store8(4)
      .lget(chLocal).i32(15).op(OP_I32_AND).ltee(chLocal)
      .i32(10).op(OP_I32_LT_S).iff(I32).lget(chLocal).i32(48).op(OP_I32_ADD).els().lget(chLocal).i32(87).op(OP_I32_ADD).end()
      .lset(chLocal)
      .lget(dstLocal).lget(chLocal).store8(5)
      .lget(dstLocal).i32(6).op(OP_I32_ADD).lset(dstLocal)
    .end().end().end().end().end().end().end()
    .lget(sLocal).i32(1).op(OP_I32_ADD).lset(sLocal)
    .br(0)
  .end().end();

  // Tail bytes (< 8 left)
  c.block().loop()
    .lget(sLocal).lget(endLocal).op(OP_I32_GE_S).brIf(1)
    .lget(sLocal).load8u(0).ltee(chLocal)
    .i32(32).op(OP_I32_GE_S).iff()
      .lget(chLocal).i32(34).op(OP_I32_NE).iff()
        .lget(chLocal).i32(92).op(OP_I32_NE).iff()
          .lget(dstLocal).lget(chLocal).store8(0)
          .lget(dstLocal).i32(1).op(OP_I32_ADD).lset(dstLocal)
          .lget(sLocal).i32(1).op(OP_I32_ADD).lset(sLocal)
          .br(3)
        .end()
      .end()
    .end()
    .lget(chLocal).i32(10).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(110).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(13).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(114).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(34).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(34).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(92).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(92).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(9).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(116).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(8).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(98).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els().lget(chLocal).i32(12).op(OP_I32_EQ).iff()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(102).store8(1)
      .lget(dstLocal).i32(2).op(OP_I32_ADD).lset(dstLocal)
    .els()
      .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(117).store8(1)
      .lget(dstLocal).i32(48).store8(2).lget(dstLocal).i32(48).store8(3)
      .lget(dstLocal).lget(chLocal).i32(4).op(OP_I32_SHR_U).i32(48).op(OP_I32_ADD).store8(4)
      .lget(chLocal).i32(15).op(OP_I32_AND).ltee(chLocal)
      .i32(10).op(OP_I32_LT_S).iff(I32).lget(chLocal).i32(48).op(OP_I32_ADD).els().lget(chLocal).i32(87).op(OP_I32_ADD).end()
      .lset(chLocal)
      .lget(dstLocal).lget(chLocal).store8(5)
      .lget(dstLocal).i32(6).op(OP_I32_ADD).lset(dstLocal)
    .end().end().end().end().end().end().end()
    .lget(sLocal).i32(1).op(OP_I32_ADD).lset(sLocal)
    .br(0)
  .end().end();

  // If bare last line, write "\\n%\\n"
  c.lget(lineIdxLocal).lget(bareIdxLocal).op(OP_I32_EQ).iff()
    .lget(dstLocal).i32(92).store8(0).lget(dstLocal).i32(110).store8(1)
    .lget(dstLocal).i32(37).store8(2)
    .lget(dstLocal).i32(92).store8(3).lget(dstLocal).i32(110).store8(4)
    .lget(dstLocal).i32(5).op(OP_I32_ADD).lset(dstLocal)
  .end();
}

function buildFormatPatch(jsonMode) {
  const c = new CodeBuilder();
  c.lget(11).lset(13);
  c.i32(0).lset(14).i32(0).lset(15).i32(0).lset(16);

  if (jsonMode) {
    c.lget(13).i32(34).store8(0); // opening '"'
    c.lget(13).i32(1).op(OP_I32_ADD).lset(13);
  }

  // Pass 1: sum deleted/inserted & record hunk bounds
  c.i32(0).lset(17);
  c.block().loop()
    .lget(17).lget(10).op(OP_I32_GE_S).brIf(1)
    .lget(14).loadArr32(8, 17).op(OP_I32_ADD).lset(14)
    .lget(15).loadArr32(9, 17).op(OP_I32_ADD).lset(15)
    .loadArr32(6, 17).lset(18)
    .lget(17).op(OP_I32_EQZ).iff()
      .lget(12).i32(0).store32(0).i32(1).lset(16)
    .els()
      .lget(17).i32(1).op(OP_I32_SUB).lset(36)
      .loadArr32(6, 36).loadArr32(8, 36).op(OP_I32_ADD).lset(19)
      .lget(18).lget(19).op(OP_I32_SUB).i32(6).op(OP_I32_GT_S).iff()
        .lget(16).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_SUB).lset(36)
        .addr32(12, 36).lget(17).store32(0)
        .lget(16).i32(1).op(OP_I32_SHL).lset(36)
        .addr32(12, 36).lget(17).store32(0)
        .lget(16).i32(1).op(OP_I32_ADD).lset(16)
      .end()
    .end()
    .lget(17).i32(1).op(OP_I32_ADD).lset(17).br(0)
  .end().end();
  c.lget(10).i32(0).op(OP_I32_GT_S).iff()
    .lget(16).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_SUB).lset(36)
    .addr32(12, 36).lget(10).store32(0)
  .end();

  emitAscii(c, 13, 'makefun-diff/1 old=');
  c.lget(13).lget(2).call(7).lset(13);
  emitAscii(c, 13, ' new=');
  c.lget(13).lget(5).call(7).lset(13);
  emitAscii(c, 13, ' hunks=');
  c.lget(13).lget(16).call(7).lset(13);
  emitAscii(c, 13, ' deleted=');
  c.lget(13).lget(14).call(7).lset(13);
  emitAscii(c, 13, ' inserted=');
  c.lget(13).lget(15).call(7).lset(13);
  if (jsonMode) emitAscii(c, 13, '\\n');
  else { c.lget(13).i32(10).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13); }

  c.i32(-1).lset(20);
  c.lget(2).i32(0).op(OP_I32_GT_S).iff()
    .loadArr32(1, 2).i32(1).op(OP_I32_SUB).lget(0).op(OP_I32_ADD).load8u(0).i32(10).op(OP_I32_NE).iff()
      .lget(2).i32(1).op(OP_I32_SUB).lset(20)
    .end()
  .end();
  c.i32(-1).lset(21);
  c.lget(5).i32(0).op(OP_I32_GT_S).iff()
    .loadArr32(4, 5).i32(1).op(OP_I32_SUB).lget(3).op(OP_I32_ADD).load8u(0).i32(10).op(OP_I32_NE).iff()
      .lget(5).i32(1).op(OP_I32_SUB).lset(21)
    .end()
  .end();

  c.i32(0).lset(22);
  c.block().loop()
    .lget(22).lget(16).op(OP_I32_GE_S).brIf(1)
    .lget(22).i32(1).op(OP_I32_SHL).lset(36).loadArr32(12, 36).lset(23)
    .lget(36).i32(1).op(OP_I32_ADD).lset(36).loadArr32(12, 36).lset(24)
    .loadArr32(6, 23).lset(31).loadArr32(7, 23).lset(32)
    .lget(31).i32(3).op(OP_I32_GT_S).iff(I32).lget(31).i32(3).op(OP_I32_SUB).els().i32(0).end().lset(25)
    .lget(32).lget(31).lget(25).op(OP_I32_SUB).op(OP_I32_SUB).lset(26)
    .lget(24).i32(1).op(OP_I32_SUB).lset(36)
    .loadArr32(6, 36).loadArr32(8, 36).op(OP_I32_ADD).lset(33)
    .loadArr32(7, 36).loadArr32(9, 36).op(OP_I32_ADD).lset(34)
    .lget(2).lget(33).op(OP_I32_SUB).ltee(35).i32(3).op(OP_I32_GT_S).iff().i32(3).lset(35).end()
    .lget(33).lget(35).op(OP_I32_ADD).lset(27)
    .lget(34).lget(35).op(OP_I32_ADD).lset(28)

    .lget(13).i32(64).store8(0).lget(13).i32(32).store8(1).lget(13).i32(2).op(OP_I32_ADD).lset(13)
    .lget(13).lget(25).i32(1).op(OP_I32_ADD).call(7).lset(13)
    .lget(13).i32(32).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13)
    .lget(13).lget(27).lget(25).op(OP_I32_SUB).call(7).lset(13)
    .lget(13).i32(32).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13)
    .lget(13).lget(26).i32(1).op(OP_I32_ADD).call(7).lset(13)
    .lget(13).i32(32).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13)
    .lget(13).lget(28).lget(26).op(OP_I32_SUB).call(7).lset(13);
  if (jsonMode) emitAscii(c, 13, '\\n');
  else { c.lget(13).i32(10).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13); }

  c .lget(25).lset(29).lget(23).lset(30)
    .block().loop()
      .lget(30).lget(24).op(OP_I32_GE_S).brIf(1)
      .loadArr32(6, 30).lset(31).loadArr32(7, 30).lset(32)
      .loadArr32(8, 30).lset(33).loadArr32(9, 30).lset(34)
      .block().loop()
        .lget(29).lget(31).op(OP_I32_GE_S).brIf(1)
        .lget(29).lset(36);
        if (jsonMode) emitCopyLineJson(c, 13, 61, 0, 1, 36, 20, 37, 38, 39, 40, 41, 42, 43, 44);
        else emitCopyLine(c, 13, 61, 0, 1, 36, 20, 37, 38);
  c     .lget(29).i32(1).op(OP_I32_ADD).lset(29).br(0)
      .end().end()
      .i32(0).lset(35)
      .block().loop()
        .lget(35).lget(33).op(OP_I32_GE_S).brIf(1)
        .lget(31).lget(35).op(OP_I32_ADD).lset(36);
        if (jsonMode) emitCopyLineJson(c, 13, 45, 0, 1, 36, 20, 37, 38, 39, 40, 41, 42, 43, 44);
        else emitCopyLine(c, 13, 45, 0, 1, 36, 20, 37, 38);
  c     .lget(35).i32(1).op(OP_I32_ADD).lset(35).br(0)
      .end().end()
      .i32(0).lset(35)
      .block().loop()
        .lget(35).lget(34).op(OP_I32_GE_S).brIf(1)
        .lget(32).lget(35).op(OP_I32_ADD).lset(36);
        if (jsonMode) emitCopyLineJson(c, 13, 43, 3, 4, 36, 21, 37, 38, 39, 40, 41, 42, 43, 44);
        else emitCopyLine(c, 13, 43, 3, 4, 36, 21, 37, 38);
  c     .lget(35).i32(1).op(OP_I32_ADD).lset(35).br(0)
      .end().end()
      .lget(31).lget(33).op(OP_I32_ADD).lset(29)
      .lget(30).i32(1).op(OP_I32_ADD).lset(30).br(0)
    .end().end()
    .block().loop()
      .lget(29).lget(27).op(OP_I32_GE_S).brIf(1)
      .lget(29).lset(36);
      if (jsonMode) emitCopyLineJson(c, 13, 61, 0, 1, 36, 20, 37, 38, 39, 40, 41, 42, 43, 44);
      else emitCopyLine(c, 13, 61, 0, 1, 36, 20, 37, 38);
  c   .lget(29).i32(1).op(OP_I32_ADD).lset(29).br(0)
    .end().end()
    .lget(22).i32(1).op(OP_I32_ADD).lset(22).br(0)
  .end().end();

  if (jsonMode) {
    c.lget(13).i32(34).store8(0); // closing '"'
    c.lget(13).i32(1).op(OP_I32_ADD).lset(13);
  }

  c.lget(13).lget(11).op(OP_I32_SUB);
  return encodeFunc(jsonMode ? [...new Array(28).fill(I32), I64, I64, I64, I64] : new Array(26).fill(I32), c);
}

function buildUnescapeJsonAndScan() {
  // Single-pass 64-bit SWAR JSON string unescape + line offset scan!
  // params: 0=pRaw, 1=pos (index of opening '"'), 2=rawEnd, 3=pDst, 4=pStarts, 5=pOutMeta (in: [maxLines], out: [endPos, dstLen])
  // returns: lineCount, -1 if non-ASCII (>=128) or \u escape encountered, -2 if lineCount >= maxLines
  // locals: 6=dstOff, 7=lineCount, 8=b, 9=esc, 10=rawEnd8, 11=k, 12=w(i64), 13=x1(i64), 14=x2(i64), 15=bad(i64), 16=maxLines
  const LO_BITS = 0x0101010101010101n;
  const HI_BITS = -0x7f7f7f7f7f7f7f80n;
  const SP_BITS = 0x2020202020202020n;
  const QT_BITS = 0x2222222222222222n;
  const BS_BITS = 0x5c5c5c5c5c5c5c5cn;
  const c = new CodeBuilder();
  // Load maxLines (0 = unlimited)
  c.lget(5).load32(0).lset(16);
  // Verify opening '"'
  c.lget(1).lget(2).op(OP_I32_GE_S).iff().i32(-1).ret().end();
  c.lget(0).lget(1).op(OP_I32_ADD).load8u(0).i32(34).op(OP_I32_NE).iff().i32(-1).ret().end();
  c.lget(1).i32(1).op(OP_I32_ADD).lset(1);
  c.i32(0).lset(6).i32(0).lset(7);
  c.lget(2).i32(8).op(OP_I32_SUB).lset(10);
  c.lget(4).i32(0).store32(0); // starts[0] = 0

  c.block().loop()
    // 64-bit SWAR chunk loop while pos <= rawEnd - 8
    .lget(1).lget(10).op(OP_I32_LE_S).iff()
      .lget(0).lget(1).op(OP_I32_ADD).load64(0).ltee(12)
      .lget(12).i64(SP_BITS).op(OP_I64_SUB).op(OP_I64_OR)
      .lget(12).i64(QT_BITS).op(OP_I64_XOR).ltee(13)
      .i64(LO_BITS).op(OP_I64_SUB).lget(13).i64(-1n).op(OP_I64_XOR).op(OP_I64_AND).op(OP_I64_OR)
      .lget(12).i64(BS_BITS).op(OP_I64_XOR).ltee(14)
      .i64(LO_BITS).op(OP_I64_SUB).lget(14).i64(-1n).op(OP_I64_XOR).op(OP_I64_AND).op(OP_I64_OR)
      .i64(HI_BITS).op(OP_I64_AND).ltee(15)
      .op(OP_I64_EQZ).iff()
        .lget(3).lget(6).op(OP_I32_ADD).lget(12).store64(0)
        .lget(6).i32(8).op(OP_I32_ADD).lset(6)
        .lget(1).i32(8).op(OP_I32_ADD).lset(1)
        .br(2) // continue main loop
      .end()
      .lget(15).op(OP_I64_CTZ).op(OP_I32_WRAP_I64).i32(3).op(OP_I32_SHR_U).ltee(11)
      .i32(0).op(OP_I32_GT_S).iff()
        .lget(3).lget(6).op(OP_I32_ADD).lget(12).store64(0)
        .lget(6).lget(11).op(OP_I32_ADD).lset(6)
        .lget(1).lget(11).op(OP_I32_ADD).lset(1)
      .end()
    .end()
    // Handle single byte at pos (either special byte found by SWAR or tail < 8 bytes)
    .lget(1).lget(2).op(OP_I32_GE_S).iff().i32(-1).ret().end()
    .lget(0).lget(1).op(OP_I32_ADD).load8u(0).lset(8)
    .lget(1).i32(1).op(OP_I32_ADD).lset(1)
    // Closing '"'
    .lget(8).i32(34).op(OP_I32_EQ).iff().br(2).end()
    // Backslash escape
    .lget(8).i32(92).op(OP_I32_EQ).iff()
      .lget(1).lget(2).op(OP_I32_GE_S).iff().i32(-1).ret().end()
      .lget(0).lget(1).op(OP_I32_ADD).load8u(0).lset(9)
      .lget(1).i32(1).op(OP_I32_ADD).lset(1)
      // '\n' -> 0x0a + record line boundary!
      .lget(9).i32(110).op(OP_I32_EQ).iff()
        .lget(3).lget(6).op(OP_I32_ADD).i32(10).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6)
        .lget(7).i32(1).op(OP_I32_ADD).ltee(7)
        .lget(16).i32(0).op(OP_I32_GT_S).iff()
          .lget(7).lget(16).op(OP_I32_GE_S).iff().i32(-2).ret().end()
        .end()
        .i32(2).op(OP_I32_SHL).lget(4).op(OP_I32_ADD).lget(6).store32(0)
        .br(2)
      .end()
      .lget(9).i32(114).op(OP_I32_EQ).iff() // '\r'
        .lget(3).lget(6).op(OP_I32_ADD).i32(13).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6).br(2)
      .end()
      .lget(9).i32(34).op(OP_I32_EQ).iff() // '\"'
        .lget(3).lget(6).op(OP_I32_ADD).i32(34).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6).br(2)
      .end()
      .lget(9).i32(92).op(OP_I32_EQ).iff() // '\\'
        .lget(3).lget(6).op(OP_I32_ADD).i32(92).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6).br(2)
      .end()
      .lget(9).i32(116).op(OP_I32_EQ).iff() // '\t'
        .lget(3).lget(6).op(OP_I32_ADD).i32(9).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6).br(2)
      .end()
      .lget(9).i32(47).op(OP_I32_EQ).iff() // '\/'
        .lget(3).lget(6).op(OP_I32_ADD).i32(47).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6).br(2)
      .end()
      .lget(9).i32(98).op(OP_I32_EQ).iff() // '\b'
        .lget(3).lget(6).op(OP_I32_ADD).i32(8).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6).br(2)
      .end()
      .lget(9).i32(102).op(OP_I32_EQ).iff() // '\f'
        .lget(3).lget(6).op(OP_I32_ADD).i32(12).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6).br(2)
      .end()
      // Anything else (e.g. \uXXXX) -> fallback!
      .i32(-1).ret()
    .end()
    // Plain ASCII tail byte (32 <= b < 128)
    .lget(8).i32(32).op(OP_I32_GE_S).iff()
      .lget(8).i32(128).op(OP_I32_LT_S).iff()
        .lget(3).lget(6).op(OP_I32_ADD).lget(8).store8(0)
        .lget(6).i32(1).op(OP_I32_ADD).lset(6)
        .br(2)
      .end()
    .end()
    // Non-ASCII (>=128) or invalid control char (<32) -> fallback!
    .i32(-1).ret()
  .end().end();

  // Bare final line check
  c.lget(6).i32(0).op(OP_I32_GT_S).iff()
    .loadArr32(4, 7).lget(6).op(OP_I32_LT_S).iff()
      .lget(7).i32(1).op(OP_I32_ADD).ltee(7)
      .lget(16).i32(0).op(OP_I32_GT_S).iff()
        .lget(7).lget(16).op(OP_I32_GE_S).iff().i32(-2).ret().end()
      .end()
      .i32(2).op(OP_I32_SHL).lget(4).op(OP_I32_ADD).lget(6).store32(0)
    .end()
  .end();

  c.lget(5).lget(1).store32(0); // endPos (index right after closing '"')
  c.lget(5).lget(6).store32(4); // dstLen
  c.lget(7);
  return encodeFunc([I32, I32, I32, I32, I32, I32, I64, I64, I64, I64, I32], c);
}

function buildPushChangeWasm() {
  // params: 0=ctx, 1=o, 2=p, 3=dels, 4=ins -> void
  // Note: negative dels/ins encodes an unsolved-chunk sentinel (never merged with neighbors).
  // locals: 5=numCh, 6=last
  const c = new CodeBuilder();
  c.lget(3).i32(0).op(OP_I32_GE_S).iff()
    .lget(4).i32(0).op(OP_I32_GE_S).iff()
      .ctxLoad(0, 31).ltee(5).i32(0).op(OP_I32_GT_S).iff()
        .lget(5).i32(1).op(OP_I32_SUB).lset(6)
        .ctxLoad32(0, 29, 6).i32(0).op(OP_I32_GE_S).iff()
          .ctxLoad32(0, 30, 6).i32(0).op(OP_I32_GE_S).iff()
            .ctxLoad32(0, 27, 6).ctxLoad32(0, 29, 6).op(OP_I32_ADD).lget(1).op(OP_I32_EQ).iff()
              .ctxLoad32(0, 28, 6).ctxLoad32(0, 30, 6).op(OP_I32_ADD).lget(2).op(OP_I32_EQ).iff()
                .ctxAddr32(0, 29, 6).ctxLoad32(0, 29, 6).lget(3).op(OP_I32_ADD).store32(0)
                .ctxAddr32(0, 30, 6).ctxLoad32(0, 30, 6).lget(4).op(OP_I32_ADD).store32(0)
                .ret()
              .end()
            .end()
          .end()
        .end()
      .end()
    .end()
  .end();
  c.ctxLoad(0, 31).lset(5);
  c.ctxAddr32(0, 27, 5).lget(1).store32(0)
   .ctxAddr32(0, 28, 5).lget(2).store32(0)
   .ctxAddr32(0, 29, 5).lget(3).store32(0)
   .ctxAddr32(0, 30, 5).lget(4).store32(0)
   .lget(0).lget(5).i32(1).op(OP_I32_ADD).store32(31 << 2);
  return encodeFunc([I32, I32], c);
}

function buildSolveLeafWasm() {
  // params: 0=ctx, 1=baseA, 2=cn, 3=baseB, 4=cm -> i32 (0=ok, -1=too large for WASM scratch)
  // locals: 5=pA, 6=pB, 7=prefix, 8=i, 9=v, 10=finalD, 11=pOpKind, 12=pOpX, 13=pOpY, 14=kind
  const c = new CodeBuilder();
  c.ctxLoad(0, 0).lset(5).ctxLoad(0, 2).lset(6).ctxLoad(0, 7).lset(7);

  // Trim common prefix
  c.block().loop()
    .lget(2).op(OP_I32_EQZ).brIf(1)
    .lget(4).op(OP_I32_EQZ).brIf(1)
    .loadArr32(5, 1).loadArr32(6, 3).op(OP_I32_NE).brIf(1)
    .lget(1).i32(1).op(OP_I32_ADD).lset(1)
    .lget(3).i32(1).op(OP_I32_ADD).lset(3)
    .lget(2).i32(1).op(OP_I32_SUB).lset(2)
    .lget(4).i32(1).op(OP_I32_SUB).lset(4)
    .br(0)
  .end().end();

  c.lget(2).op(OP_I32_EQZ).iff()
    .lget(4).i32(0).op(OP_I32_GT_S).iff()
      .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).i32(0).lget(4).call(11)
    .end()
    .i32(0).ret()
  .end();
  c.lget(4).op(OP_I32_EQZ).iff()
    .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).lget(2).i32(0).call(11)
    .i32(0).ret()
  .end();

  // cn == 1 fast path
  c.lget(2).i32(1).op(OP_I32_EQ).iff()
    .loadArr32(5, 1).ltee(9).i32(0).op(OP_I32_GE_S).iff()
      .i32(1).lset(8)
      .block().loop()
        .lget(8).lget(4).op(OP_I32_GE_S).brIf(1)
        .lget(3).lget(8).op(OP_I32_ADD).lset(10).loadArr32(6, 10).lget(9).op(OP_I32_EQ).iff()
          .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).i32(0).lget(8).call(11)
          .lget(8).i32(1).op(OP_I32_ADD).lget(4).op(OP_I32_LT_S).iff()
            .lget(0)
            .lget(7).lget(1).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
            .lget(7).lget(3).op(OP_I32_ADD).lget(8).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
            .i32(0).lget(4).lget(8).op(OP_I32_SUB).i32(1).op(OP_I32_SUB).call(11)
          .end()
          .i32(0).ret()
        .end()
        .lget(8).i32(1).op(OP_I32_ADD).lset(8).br(0)
      .end().end()
    .end()
    .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).i32(1).lget(4).call(11)
    .i32(0).ret()
  .end();

  // cm == 1 fast path
  c.lget(4).i32(1).op(OP_I32_EQ).iff()
    .loadArr32(6, 3).ltee(9).i32(0).op(OP_I32_GE_S).iff()
      .i32(1).lset(8)
      .block().loop()
        .lget(8).lget(2).op(OP_I32_GE_S).brIf(1)
        .lget(1).lget(8).op(OP_I32_ADD).lset(10).loadArr32(5, 10).lget(9).op(OP_I32_EQ).iff()
          .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).lget(8).i32(0).call(11)
          .lget(8).i32(1).op(OP_I32_ADD).lget(2).op(OP_I32_LT_S).iff()
            .lget(0)
            .lget(7).lget(1).op(OP_I32_ADD).lget(8).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
            .lget(7).lget(3).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
            .lget(2).lget(8).op(OP_I32_SUB).i32(1).op(OP_I32_SUB).i32(0).call(11)
          .end()
          .i32(0).ret()
        .end()
        .lget(8).i32(1).op(OP_I32_ADD).lset(8).br(0)
      .end().end()
    .end()
    .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).lget(2).i32(1).call(11)
    .i32(0).ret()
  .end();

  // If chunk > 950, emit a sentinel entry so JS solves ONLY this single chunk!
  c.lget(2).lget(4).op(OP_I32_ADD).i32(950).op(OP_I32_GT_S).iff()
    .lget(0).i32(1).store32(52 << 2) // ctx[52] = hasSentinel = 1
    .lget(0).lget(1).lget(3).i32(0).lget(2).op(OP_I32_SUB).i32(0).lget(4).op(OP_I32_SUB).call(11)
    .i32(0).ret()
  .end();

  c.ctxLoad(0, 23).lset(11).ctxLoad(0, 24).lset(12).ctxLoad(0, 25).lset(13);
  c.lget(5).lget(6).lget(1).lget(2).lget(3).lget(4)
   .ctxLoad(0, 20).ctxLoad(0, 21).ctxLoad(0, 26).ctxLoad(0, 22)
   .lget(11).lget(12).lget(13).call(6).lset(10);

  c.i32(0).lset(8);
  c.block().loop()
    .lget(8).lget(10).op(OP_I32_GE_S).brIf(1)
    .loadArr8(11, 8).lset(14)
    .lget(0)
    .lget(7).loadArr32(12, 8).op(OP_I32_ADD)
    .lget(7).loadArr32(13, 8).op(OP_I32_ADD)
    .lget(14).op(OP_I32_EQZ)
    .lget(14).i32(1).op(OP_I32_EQ)
    .call(11)
    .lget(8).i32(1).op(OP_I32_ADD).lset(8)
    .br(0)
  .end().end();
  c.i32(0);
  return encodeFunc(new Array(10).fill(I32), c);
}

function buildSolveCertifiedWasm() {
  // Full Steps 1..9 of certified two-level slack decomposition in native WASM!
  // params: 0=ctx -> numCh (or -1 if JS exact pruned fallback needed)
  // locals:
  // 1=pA, 2=midN, 3=pB, 4=midM, 5=pCntA, 6=pCntB, 7=maxId, 8=pPosB, 9=pFlags,
  // 10=pAncA, 11=pAncB, 12=pLisUsed, 13=lis, 14=mc, 15=i, 16=j, 17=id, 18=cur,
  // 19=wideLen, 20=idxA, 21=idxB, 22=lo, 23=hi, 24=mid, 25=cLo, 26=cHi, 27=r,
  // 28=G, 29=x0, 30=y0, 31=x1, 32=y1, 33=cVal, 34=uVal, 35=potVal,
  // 36=merged, 37=outG, 38=pIdx, 39=needP, 40=needC, 41=freeU, 42=hasP,
  // 43=U, 44=totalLB, 45=minFree, 46=numSplits, 47=chunkA, 48=chunkB, 49=gStart,
  // 50=si, 51=endA, 52=endB, 53=gEnd, 54=locSlack, 55=locMin, 56=subA, 57=subB, 58=tmp
  const c = new CodeBuilder();
  c.ctxLoad(0, 0).lset(1).ctxLoad(0, 1).lset(2)
   .ctxLoad(0, 2).lset(3).ctxLoad(0, 3).lset(4)
   .ctxLoad(0, 4).lset(5).ctxLoad(0, 5).lset(6)
   .ctxLoad(0, 6).lset(7).ctxLoad(0, 8).lset(8)
   .ctxLoad(0, 9).lset(9).ctxLoad(0, 15).lset(10)
   .ctxLoad(0, 16).lset(11).ctxLoad(0, 17).lset(12);
  c.lget(0).i32(0).store32(31 << 2); // numCh = 0
  c.lget(0).lget(2).lget(4).op(OP_I32_ADD).store32(51 << 2); // default U = midN + midM
  c.lget(0).i32(0).store32(52 << 2); // hasSentinel = 0

  // Small fast path
  c.lget(2).lget(4).op(OP_I32_ADD).i32(128).op(OP_I32_LE_S).iff()
    .lget(0).i32(0).lget(2).i32(0).lget(4).call(12).i32(0).op(OP_I32_LT_S).iff().i32(-1).ret().end()
    .ctxLoad(0, 31).ret()
  .end();

  // Step 1: Identify 1-to-1 unique lines
  c.lget(9).i32(0).lget(7).i32(1).op(OP_I32_ADD).memFill();
  c.i32(0).lset(16);
  c.block().loop()
    .lget(16).lget(4).op(OP_I32_GE_S).brIf(1)
    .loadArr32(3, 16).ltee(17).i32(0).op(OP_I32_GT_S).iff()
      .loadArr32(5, 17).i32(1).op(OP_I32_EQ).iff()
        .loadArr32(6, 17).i32(1).op(OP_I32_EQ).iff()
          .addr32(8, 17).lget(16).i32(1).op(OP_I32_ADD).store32(0)
          .lget(9).lget(17).op(OP_I32_ADD).i32(1).store8(0)
        .end()
      .end()
    .end()
    .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
  .end().end();

  // Step 2: Patience LIS
  c.lget(1).lget(2).lget(9).lget(8)
   .ctxLoad(0, 10).ctxLoad(0, 11).ctxLoad(0, 12).ctxLoad(0, 13).ctxLoad(0, 14).ctxLoad(0, 18)
   .call(4).lset(13);
  c.ctxLoad(0, 18).load32(0).lset(14); // mc
  c.lget(13).i32(4).op(OP_I32_LT_S).iff().i32(-1).ret().end();

  // Reconstruct ancA[1..lis], ancB[1..lis], mark F_IN_LIS (2)
  c.lget(13).i32(1).op(OP_I32_SUB).lset(15);
  c.ctxLoad32(0, 11, 15).lset(18); // cur = tailsIdx[lis-1]
  c.lget(13).lset(15);
  c.block().loop()
    .lget(15).i32(1).op(OP_I32_LT_S).brIf(1)
    .ctxLoad32(0, 12, 18).lset(29) // ai
    .ctxLoad32(0, 13, 18).lset(30) // bi
    .addr32(10, 15).lget(29).store32(0)
    .addr32(11, 15).lget(30).store32(0)
    .loadArr32(1, 29).lset(17)
    .lget(9).lget(17).op(OP_I32_ADD).loadArr8(9, 17).i32(2).op(OP_I32_OR).store8(0)
    .ctxLoad32(0, 14, 18).lset(18)
    .lget(15).i32(1).op(OP_I32_SUB).lset(15).br(0)
  .end().end();
  c.lget(10).i32(-1).store32(0).lget(11).i32(-1).store32(0);
  c.lget(13).i32(1).op(OP_I32_ADD).lset(15);
  c.addr32(10, 15).lget(2).store32(0).addr32(11, 15).lget(4).store32(0);

  // Step 3: Pair tight non-LIS unique lines (span <= 2), collect wide ones
  c.lget(12).i32(0).lget(13).i32(2).op(OP_I32_ADD).memFill();
  c.i32(0).lset(19); // wideLen = 0
  c.lget(14).lget(13).op(OP_I32_GT_S).iff()
    .i32(0).lset(20).i32(0).lset(15)
    .block().loop()
      .lget(15).lget(2).op(OP_I32_GE_S).brIf(1)
      .loadArr32(1, 15).ltee(17).i32(0).op(OP_I32_GT_S).iff()
        .loadArr8(9, 17).i32(3).op(OP_I32_AND).i32(1).op(OP_I32_EQ).iff()
          // while (idxA < lis && ancA[idxA+1] < i) idxA++
          .block().loop()
            .lget(20).lget(13).op(OP_I32_GE_S).brIf(1)
            .lget(20).i32(1).op(OP_I32_ADD).lset(58).loadArr32(10, 58).lget(15).op(OP_I32_GE_S).brIf(1)
            .lget(20).i32(1).op(OP_I32_ADD).lset(20).br(0)
          .end().end()
          // jb = posB[id] - 1; binary search idxB
          .loadArr32(8, 17).i32(1).op(OP_I32_SUB).lset(16)
          .i32(0).lset(22).lget(13).lset(23)
          .block().loop()
            .lget(22).lget(23).op(OP_I32_GE_S).brIf(1)
            .lget(22).lget(23).op(OP_I32_ADD).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_U).lset(24)
            .loadArr32(11, 24).lget(16).op(OP_I32_LT_S).iff()
              .lget(24).lset(22)
            .els()
              .lget(24).i32(1).op(OP_I32_SUB).lset(23)
            .end()
            .br(0)
          .end().end()
          .lget(22).lset(21) // idxB
          .lget(20).lget(21).op(OP_I32_LT_S).iff()
            .lget(20).i32(1).op(OP_I32_ADD).lset(25).lget(21).lset(26)
          .els()
            .lget(21).i32(1).op(OP_I32_ADD).lset(25).lget(20).lset(26)
          .end()
          .lget(25).lget(26).op(OP_I32_LE_S).iff()
            .lget(26).lget(25).op(OP_I32_SUB).i32(2).op(OP_I32_LE_S).iff()
              .lget(25).lset(27)
              .block().loop()
                .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
                .loadArr8(12, 27).op(OP_I32_EQZ).iff()
                  .lget(12).lget(27).op(OP_I32_ADD).i32(2).store8(0)
                  .lget(9).lget(17).op(OP_I32_ADD).loadArr8(9, 17).i32(4).op(OP_I32_OR).store8(0)
                  .br(2)
                .end()
                .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
              .end().end()
            .els()
              .ctxAddr32(0, 44, 19).lget(17).store32(0)
              .ctxAddr32(0, 45, 19).lget(25).store32(0)
              .ctxAddr32(0, 46, 19).lget(26).store32(0)
              .lget(19).i32(1).op(OP_I32_ADD).lset(19)
              .lget(9).lget(17).op(OP_I32_ADD).loadArr8(9, 17).i32(8).op(OP_I32_OR).store8(0)
            .end()
          .end()
        .end()
      .end()
      .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
    .end().end()
  .end();

  // Step 4: Collect non-empty gaps into pGX0..pGRAnc
  c.i32(0).lset(28).i32(0).lset(15); // G = 0, g = 0
  c.block().loop()
    .lget(15).lget(13).op(OP_I32_GT_S).brIf(1)
    .lget(15).op(OP_I32_EQZ).iff()
      .i32(0).lset(29).i32(0).lset(30)
    .els()
      .loadArr32(10, 15).i32(1).op(OP_I32_ADD).lset(29)
      .loadArr32(11, 15).i32(1).op(OP_I32_ADD).lset(30)
    .end()
    .lget(15).i32(1).op(OP_I32_ADD).lset(58)
    .loadArr32(10, 58).lset(31).loadArr32(11, 58).lset(32)
    // Trim common prefix/suffix of gap
    .block().loop()
      .lget(29).lget(31).op(OP_I32_GE_S).brIf(1)
      .lget(30).lget(32).op(OP_I32_GE_S).brIf(1)
      .loadArr32(1, 29).loadArr32(3, 30).op(OP_I32_NE).brIf(1)
      .lget(29).i32(1).op(OP_I32_ADD).lset(29).lget(30).i32(1).op(OP_I32_ADD).lset(30).br(0)
    .end().end()
    .block().loop()
      .lget(31).lget(29).op(OP_I32_LE_S).brIf(1)
      .lget(32).lget(30).op(OP_I32_LE_S).brIf(1)
      .lget(31).i32(1).op(OP_I32_SUB).lset(22).lget(32).i32(1).op(OP_I32_SUB).lset(23)
      .loadArr32(1, 22).loadArr32(3, 23).op(OP_I32_NE).brIf(1)
      .lget(22).lset(31).lget(23).lset(32).br(0)
    .end().end()
    .lget(29).lget(31).op(OP_I32_NE).lget(30).lget(32).op(OP_I32_NE).op(OP_I32_OR).iff()
      .lget(31).lget(29).op(OP_I32_SUB).lget(32).lget(30).op(OP_I32_SUB).op(OP_I32_ADD).i32(900).op(OP_I32_GT_S).iff()
        .i32(-2).ret()
      .end()
      .lget(1).lget(3).lget(29).lget(31).lget(30).lget(32).ctxLoad(0, 19).call(5).lset(33)
      .i32(0).lset(34).i32(0).lset(35)
      .lget(29).lset(16)
      .block().loop()
        .lget(16).lget(31).op(OP_I32_GE_S).brIf(1)
        .loadArr32(1, 16).ltee(17).i32(0).op(OP_I32_LT_S).iff()
          .lget(34).i32(1).op(OP_I32_ADD).lset(34).lget(35).i32(1).op(OP_I32_ADD).lset(35)
        .els()
          .loadArr8(9, 17).i32(12).op(OP_I32_AND).iff().lget(35).i32(1).op(OP_I32_ADD).lset(35).end()
        .end()
        .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
      .end().end()
      .lget(30).lset(16)
      .block().loop()
        .lget(16).lget(32).op(OP_I32_GE_S).brIf(1)
        .loadArr32(3, 16).ltee(17).i32(0).op(OP_I32_LT_S).iff()
          .lget(34).i32(1).op(OP_I32_ADD).lset(34).lget(35).i32(1).op(OP_I32_ADD).lset(35)
        .els()
          .loadArr8(9, 17).i32(12).op(OP_I32_AND).iff().lget(35).i32(1).op(OP_I32_ADD).lset(35).end()
        .end()
        .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
      .end().end()
      .ctxAddr32(0, 32, 28).lget(29).store32(0)
      .ctxAddr32(0, 33, 28).lget(30).store32(0)
      .ctxAddr32(0, 34, 28).lget(31).store32(0)
      .ctxAddr32(0, 35, 28).lget(32).store32(0)
      .ctxAddr32(0, 36, 28).lget(33).store32(0)
      .ctxAddr32(0, 37, 28).lget(34).store32(0)
      .ctxAddr32(0, 38, 28).lget(35).store32(0)
      .ctxAddr32(0, 39, 28).lget(15).store32(0)
      .ctxAddr32(0, 40, 28).lget(15).i32(1).op(OP_I32_ADD).store32(0)
      .lget(28).i32(1).op(OP_I32_ADD).lset(28)
    .end()
    .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
  .end().end();

  c.lget(28).op(OP_I32_EQZ).iff().i32(0).ret().end();

  // Step 5: Merge tiny adjacent under-guarded gaps in-place
  c.i32(1).lset(36); // merged = 1
  c.block().loop()
    .lget(36).op(OP_I32_EQZ).brIf(1)
    .i32(0).lset(36).i32(0).lset(37).i32(0).lset(15)
    .block().loop()
      .lget(15).lget(28).op(OP_I32_GE_S).brIf(1)
      .block()
        .lget(37).op(OP_I32_EQZ).brIf(0)
        .lget(37).i32(1).op(OP_I32_SUB).lset(38) // pIdx = outG - 1
        .ctxLoad32(0, 36, 38).ctxLoad32(0, 38, 38).op(OP_I32_SUB).ltee(39)
        .i32(0).op(OP_I32_GT_S).iff(I32).lget(39).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).els().i32(0).end().lset(39)
        .ctxLoad32(0, 36, 15).ctxLoad32(0, 38, 15).op(OP_I32_SUB).ltee(40)
        .i32(0).op(OP_I32_GT_S).iff(I32).lget(40).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).els().i32(0).end().lset(40)
        .lget(39).lget(40).op(OP_I32_ADD).op(OP_I32_EQZ).brIf(0)
        .ctxLoad32(0, 36, 38).ctxLoad32(0, 36, 15).op(OP_I32_ADD).i32(80).op(OP_I32_GT_S).brIf(0)
        .ctxLoad32(0, 34, 15).ctxLoad32(0, 32, 38).op(OP_I32_SUB)
        .ctxLoad32(0, 35, 15).ctxLoad32(0, 33, 38).op(OP_I32_SUB).op(OP_I32_ADD).i32(240).op(OP_I32_GT_S).brIf(0)
        // Count freeU in [gRAnc[pIdx] .. gLAnc[i]] and check hasPartner
        .i32(0).lset(41).i32(0).lset(42)
        .ctxLoad32(0, 40, 38).lset(25).ctxLoad32(0, 39, 15).lset(26)
        .lget(25).lset(27)
        .block().loop()
          .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
          .loadArr8(12, 27).ltee(58).op(OP_I32_EQZ).iff()
            .lget(41).i32(1).op(OP_I32_ADD).lset(41)
          .els().lget(58).i32(2).op(OP_I32_EQ).iff()
            .i32(1).lset(42).br(3)
          .end().end()
          .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
        .end().end()
        .lget(42).brIf(0)
        .lget(41).lget(39).lget(40).op(OP_I32_ADD).op(OP_I32_GE_S).brIf(0)
        // Perform merge!
        .ctxLoad32(0, 32, 38).lset(29).ctxLoad32(0, 33, 38).lset(30)
        .ctxLoad32(0, 34, 15).lset(31).ctxLoad32(0, 35, 15).lset(32)
        .lget(1).lget(3).lget(29).lget(31).lget(30).lget(32).ctxLoad(0, 19).call(5).lset(33)
        .lget(25).lset(27)
        .block().loop()
          .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
          .lget(12).lget(27).op(OP_I32_ADD).i32(3).store8(0)
          .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
        .end().end()
        .ctxAddr32(0, 34, 38).lget(31).store32(0)
        .ctxAddr32(0, 35, 38).lget(32).store32(0)
        .ctxAddr32(0, 40, 38).ctxLoad32(0, 40, 15).store32(0)
        .ctxAddr32(0, 36, 38).lget(33).store32(0)
        .i32(0).lset(34).i32(0).lset(35)
        .lget(29).lset(16)
        .block().loop()
          .lget(16).lget(31).op(OP_I32_GE_S).brIf(1)
          .loadArr32(1, 16).ltee(17).i32(0).op(OP_I32_LT_S).iff()
            .lget(34).i32(1).op(OP_I32_ADD).lset(34).lget(35).i32(1).op(OP_I32_ADD).lset(35)
          .els()
            .loadArr8(9, 17).i32(12).op(OP_I32_AND).iff().lget(35).i32(1).op(OP_I32_ADD).lset(35).end()
          .end()
          .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
        .end().end()
        .lget(30).lset(16)
        .block().loop()
          .lget(16).lget(32).op(OP_I32_GE_S).brIf(1)
          .loadArr32(3, 16).ltee(17).i32(0).op(OP_I32_LT_S).iff()
            .lget(34).i32(1).op(OP_I32_ADD).lset(34).lget(35).i32(1).op(OP_I32_ADD).lset(35)
          .els()
            .loadArr8(9, 17).i32(12).op(OP_I32_AND).iff().lget(35).i32(1).op(OP_I32_ADD).lset(35).end()
          .end()
          .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
        .end().end()
        .ctxAddr32(0, 37, 38).lget(34).store32(0)
        .ctxAddr32(0, 38, 38).lget(35).store32(0)
        .i32(1).lset(36)
        .lget(15).i32(1).op(OP_I32_ADD).lset(15)
        .br(1) // continue inner i loop
      .end()
      // Copy gap i to outG if outG != i
      .lget(37).lget(15).op(OP_I32_NE).iff()
        .ctxAddr32(0, 32, 37).ctxLoad32(0, 32, 15).store32(0)
        .ctxAddr32(0, 33, 37).ctxLoad32(0, 33, 15).store32(0)
        .ctxAddr32(0, 34, 37).ctxLoad32(0, 34, 15).store32(0)
        .ctxAddr32(0, 35, 37).ctxLoad32(0, 35, 15).store32(0)
        .ctxAddr32(0, 36, 37).ctxLoad32(0, 36, 15).store32(0)
        .ctxAddr32(0, 37, 37).ctxLoad32(0, 37, 15).store32(0)
        .ctxAddr32(0, 38, 37).ctxLoad32(0, 38, 15).store32(0)
        .ctxAddr32(0, 39, 37).ctxLoad32(0, 39, 15).store32(0)
        .ctxAddr32(0, 40, 37).ctxLoad32(0, 40, 15).store32(0)
      .end()
      .lget(37).i32(1).op(OP_I32_ADD).lset(37)
      .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
    .end().end()
    .lget(37).lset(28).br(0)
  .end().end();

  // Compute U and zero takeL, takeR
  c.ctxLoad(0, 42).i32(0).lget(28).i32(2).op(OP_I32_SHL).memFill();
  c.ctxLoad(0, 43).i32(0).lget(28).i32(2).op(OP_I32_SHL).memFill();
  c.i32(0).lset(43).i32(0).lset(15);
  c.block().loop()
    .lget(15).lget(28).op(OP_I32_GE_S).brIf(1)
    .lget(43).ctxLoad32(0, 36, 15).op(OP_I32_ADD).lset(43)
    .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
  .end().end();

  // Step 6: Reserve disjoint guard LIS anchors
  c.i32(0).lset(15);
  c.block().loop()
    .lget(15).lget(28).op(OP_I32_GE_S).brIf(1)
    .ctxLoad32(0, 36, 15).ctxLoad32(0, 38, 15).op(OP_I32_SUB).ltee(39)
    .i32(0).op(OP_I32_GT_S).iff()
      .lget(39).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).lset(39) // need
      .lget(15).i32(0).op(OP_I32_GT_S).iff()
        .lget(15).i32(1).op(OP_I32_SUB).lset(58).ctxLoad32(0, 40, 58).lset(25) // leftStart
        .i32(0).lset(41) // taken = 0
        .ctxLoad32(0, 39, 15).lset(27)
        .block().loop()
          .lget(27).lget(25).op(OP_I32_LT_S).brIf(1)
          .lget(41).lget(39).op(OP_I32_GE_S).brIf(1)
          .loadArr8(12, 27).op(OP_I32_EQZ).iff()
            .lget(12).lget(27).op(OP_I32_ADD).i32(1).store8(0)
            .lget(41).i32(1).op(OP_I32_ADD).lset(41)
          .end()
          .lget(27).i32(1).op(OP_I32_SUB).lset(27).br(0)
        .end().end()
        .ctxAddr32(0, 42, 15).lget(41).store32(0)
      .end()
      .lget(15).lget(28).i32(1).op(OP_I32_SUB).op(OP_I32_LT_S).iff()
        .lget(15).i32(1).op(OP_I32_ADD).lset(58)
        .ctxLoad32(0, 39, 58).lset(26) // rightEnd
        .ctxLoad32(0, 36, 58).ctxLoad32(0, 38, 58).op(OP_I32_SUB).ltee(40)
        .i32(0).op(OP_I32_GT_S).iff(I32).lget(40).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).els().i32(0).end().lset(40) // nextNeed
        .i32(0).lset(42) // avail
        .ctxLoad32(0, 40, 15).lset(27)
        .block().loop()
          .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
          .loadArr8(12, 27).op(OP_I32_EQZ).iff().lget(42).i32(1).op(OP_I32_ADD).lset(42).end()
          .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
        .end().end()
        .lget(39).lset(38) // maxTake = need
        .lget(40).i32(0).op(OP_I32_GT_S).iff()
          .lget(42).lget(39).lget(40).op(OP_I32_ADD).op(OP_I32_LT_S).iff()
            .lget(42).lget(39).op(OP_I32_MUL).lget(39).lget(40).op(OP_I32_ADD).op(OP_I32_DIV_S).ltee(58)
            .lget(38).op(OP_I32_LT_S).iff().lget(58).lset(38).end()
          .end()
        .end()
        .i32(0).lset(41)
        .ctxLoad32(0, 40, 15).lset(27)
        .block().loop()
          .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
          .lget(41).lget(38).op(OP_I32_GE_S).brIf(1)
          .loadArr8(12, 27).op(OP_I32_EQZ).iff()
            .lget(12).lget(27).op(OP_I32_ADD).i32(1).store8(0)
            .lget(41).i32(1).op(OP_I32_ADD).lset(41)
          .end()
          .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
        .end().end()
        .ctxAddr32(0, 43, 15).lget(41).store32(0)
      .end()
    .end()
    .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
  .end().end();

  // Step 7: Pair wide non-LIS unique lines with DSU nextFree
  c.lget(19).i32(0).op(OP_I32_GT_S).iff()
    .lget(13).i32(1).op(OP_I32_ADD).lset(41) // nxt = lis + 1
    .ctxAddr32(0, 47, 41).lget(41).store32(0)
    .lget(13).lset(27)
    .block().loop()
      .lget(27).i32(1).op(OP_I32_LT_S).brIf(1)
      .loadArr8(12, 27).op(OP_I32_EQZ).iff().lget(27).lset(41).end()
      .ctxAddr32(0, 47, 27).lget(41).store32(0)
      .lget(27).i32(1).op(OP_I32_SUB).lset(27).br(0)
    .end().end()
    .i32(0).lset(15)
    .block().loop()
      .lget(15).lget(19).op(OP_I32_GE_S).brIf(1)
      .ctxLoad32(0, 45, 15).lset(25).ctxLoad32(0, 46, 15).lset(26)
      .lget(25).lget(26).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_U).lset(24) // mid
      // findFree(mid)
      .lget(24).lset(27)
      .block().loop()
        .lget(27).lget(13).op(OP_I32_GT_S).brIf(1)
        .loadArr8(12, 27).op(OP_I32_EQZ).brIf(1)
        .ctxLoad32(0, 47, 27).lset(27).br(0)
      .end().end()
      // path compress mid..r
      .lget(24).lset(58)
      .block().loop()
        .lget(58).lget(27).op(OP_I32_GE_S).brIf(1)
        .ctxLoad32(0, 47, 58).lset(41)
        .ctxAddr32(0, 47, 58).lget(27).store32(0)
        .lget(41).lset(58).br(0)
      .end().end()
      // If r > cHi, try findFree(cLo)
      .lget(27).lget(26).op(OP_I32_GT_S).iff()
        .lget(25).lset(27)
        .block().loop()
          .lget(27).lget(13).op(OP_I32_GT_S).brIf(1)
          .loadArr8(12, 27).op(OP_I32_EQZ).brIf(1)
          .ctxLoad32(0, 47, 27).lset(27).br(0)
        .end().end()
        .lget(25).lset(58)
        .block().loop()
          .lget(58).lget(27).op(OP_I32_GE_S).brIf(1)
          .ctxLoad32(0, 47, 58).lset(41)
          .ctxAddr32(0, 47, 58).lget(27).store32(0)
          .lget(41).lset(58).br(0)
        .end().end()
      .end()
      .lget(27).lget(26).op(OP_I32_LE_S).iff()
        .lget(12).lget(27).op(OP_I32_ADD).i32(2).store8(0)
        .ctxAddr32(0, 47, 27).lget(27).i32(1).op(OP_I32_ADD).store32(0)
        .ctxLoad32(0, 44, 15).lset(17)
        .lget(9).lget(17).op(OP_I32_ADD).loadArr8(9, 17).i32(4).op(OP_I32_OR).store8(0)
      .end()
      .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
    .end().end()
  .end();

  // Step 8: Verify exact gW[t] & totalLB
  c.i32(0).lset(44).i32(0).lset(15);
  c.block().loop()
    .lget(15).lget(28).op(OP_I32_GE_S).brIf(1)
    .ctxLoad32(0, 37, 15).lset(34) // actualBase = gU[t]
    .ctxLoad32(0, 38, 15).lget(34).op(OP_I32_GT_S).iff()
      .ctxLoad32(0, 32, 15).lset(16).ctxLoad32(0, 34, 15).lset(31)
      .block().loop()
        .lget(16).lget(31).op(OP_I32_GE_S).brIf(1)
        .loadArr32(1, 16).ltee(17).i32(0).op(OP_I32_GT_S).iff()
          .loadArr8(9, 17).i32(4).op(OP_I32_AND).iff().lget(34).i32(1).op(OP_I32_ADD).lset(34).end()
        .end()
        .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
      .end().end()
      .ctxLoad32(0, 33, 15).lset(16).ctxLoad32(0, 35, 15).lset(32)
      .block().loop()
        .lget(16).lget(32).op(OP_I32_GE_S).brIf(1)
        .loadArr32(3, 16).ltee(17).i32(0).op(OP_I32_GT_S).iff()
          .loadArr8(9, 17).i32(4).op(OP_I32_AND).iff().lget(34).i32(1).op(OP_I32_ADD).lset(34).end()
        .end()
        .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
      .end().end()
    .end()
    .lget(34).ctxLoad32(0, 38, 15).op(OP_I32_LT_S).iff()
      .ctxLoad32(0, 36, 15).lget(34).op(OP_I32_SUB).ltee(39)
      .i32(0).op(OP_I32_GT_S).iff(I32).lget(39).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).els().i32(0).end().lset(39)
      .lget(15).i32(0).op(OP_I32_GT_S).iff()
        .ctxLoad32(0, 42, 15).ltee(41).lget(39).op(OP_I32_LT_S).iff()
          .lget(15).i32(1).op(OP_I32_SUB).lset(58).ctxLoad32(0, 40, 58).lset(25)
          .ctxLoad32(0, 39, 15).lset(27)
          .block().loop()
            .lget(27).lget(25).op(OP_I32_LT_S).brIf(1).lget(41).lget(39).op(OP_I32_GE_S).brIf(1)
            .loadArr8(12, 27).op(OP_I32_EQZ).iff()
              .lget(12).lget(27).op(OP_I32_ADD).i32(1).store8(0)
              .lget(41).i32(1).op(OP_I32_ADD).lset(41)
            .end()
            .lget(27).i32(1).op(OP_I32_SUB).lset(27).br(0)
          .end().end()
          .ctxAddr32(0, 42, 15).lget(41).store32(0)
        .end()
      .end()
      .lget(15).lget(28).i32(1).op(OP_I32_SUB).op(OP_I32_LT_S).iff()
        .ctxLoad32(0, 43, 15).ltee(41).lget(39).op(OP_I32_LT_S).iff()
          .lget(15).i32(1).op(OP_I32_ADD).lset(58).ctxLoad32(0, 39, 58).lset(26)
          .ctxLoad32(0, 40, 15).lset(27)
          .block().loop()
            .lget(27).lget(26).op(OP_I32_GT_S).brIf(1).lget(41).lget(39).op(OP_I32_GE_S).brIf(1)
            .loadArr8(12, 27).op(OP_I32_EQZ).iff()
              .lget(12).lget(27).op(OP_I32_ADD).i32(1).store8(0)
              .lget(41).i32(1).op(OP_I32_ADD).lset(41)
            .end()
            .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
          .end().end()
          .ctxAddr32(0, 43, 15).lget(41).store32(0)
        .end()
      .end()
    .end()
    .ctxLoad32(0, 36, 15).lset(33) // c
    .lget(15).op(OP_I32_EQZ).iff(I32).lget(33).els().lget(34).ctxLoad32(0, 42, 15).i32(1).op(OP_I32_SHL).op(OP_I32_ADD).end().lset(39) // lStr
    .lget(15).lget(28).i32(1).op(OP_I32_SUB).op(OP_I32_EQ).iff(I32).lget(33).els().lget(34).ctxLoad32(0, 43, 15).i32(1).op(OP_I32_SHL).op(OP_I32_ADD).end().lset(40) // rStr
    .lget(33).lset(35)
    .lget(39).lget(35).op(OP_I32_LT_S).iff().lget(39).lset(35).end()
    .lget(40).lget(35).op(OP_I32_LT_S).iff().lget(40).lset(35).end()
    .ctxAddr32(0, 41, 15).lget(35).store32(0)
    .lget(44).lget(35).op(OP_I32_ADD).lset(44)
    .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
  .end().end();

  // minFreeForSplit = (((U - totalLB) >> 1) << 1) + 1
  c.lget(43).lget(44).op(OP_I32_SUB).i32(1).op(OP_I32_SHR_S).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_ADD).lset(45);

  // Level-1 mandatory split points
  c.i32(0).lset(46); // numSplits = 0
  c.lget(45).lget(13).op(OP_I32_LE_S).iff()
    .i32(0).lset(15)
    .block().loop()
      .lget(15).lget(28).i32(1).op(OP_I32_SUB).op(OP_I32_GE_S).brIf(1)
      .ctxLoad32(0, 40, 15).lset(25)
      .lget(15).i32(1).op(OP_I32_ADD).lset(58).ctxLoad32(0, 39, 58).lset(26)
      .lget(26).lget(25).op(OP_I32_SUB).i32(1).op(OP_I32_ADD).lget(45).op(OP_I32_GE_S).iff()
        .i32(0).lset(41).lget(25).lset(27)
        .block().loop()
          .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
          .loadArr8(12, 27).op(OP_I32_EQZ).iff().lget(41).i32(1).op(OP_I32_ADD).lset(41).end()
          .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
        .end().end()
        .lget(41).lget(45).op(OP_I32_GE_S).iff()
          .lget(41).i32(1).op(OP_I32_SHR_S).lset(42) // target
          .i32(0).lset(38).lget(25).lset(27)
          .block().loop()
            .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
            .loadArr8(12, 27).op(OP_I32_EQZ).iff()
              .lget(38).lget(42).op(OP_I32_EQ).iff()
                .ctxAddr32(0, 48, 46).loadArr32(10, 27).store32(0)
                .ctxAddr32(0, 49, 46).loadArr32(11, 27).store32(0)
                .ctxAddr32(0, 50, 46).lget(15).store32(0)
                .lget(46).i32(1).op(OP_I32_ADD).lset(46)
                .br(3)
              .end()
              .lget(38).i32(1).op(OP_I32_ADD).lset(38)
            .end()
            .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
          .end().end()
        .end()
      .end()
      .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
    .end().end()
  .end();

  c.lget(46).op(OP_I32_EQZ).iff().lget(0).lget(43).store32(51 << 2).i32(-1).ret().end();

  // Level-2 local-slack refinement & solveLeafWasm
  c.i32(0).lset(47).i32(0).lset(48).i32(0).lset(49).i32(0).lset(50);
  c.block().loop()
    .lget(50).lget(46).op(OP_I32_GT_S).brIf(1)
    .lget(50).lget(46).op(OP_I32_LT_S).iff()
      .ctxLoad32(0, 48, 50).lset(51)
      .ctxLoad32(0, 49, 50).lset(52)
      .ctxLoad32(0, 50, 50).lset(53)
    .els()
      .lget(2).lset(51).lget(4).lset(52).lget(28).i32(1).op(OP_I32_SUB).lset(53)
    .end()
    .block()
      .lget(53).lget(49).op(OP_I32_LE_S).brIf(0)
      .lget(51).lget(47).op(OP_I32_SUB).lget(52).lget(48).op(OP_I32_SUB).op(OP_I32_ADD).i32(120).op(OP_I32_LE_S).brIf(0)
      .i32(0).lset(54).lget(49).lset(15)
      .block().loop()
        .lget(15).lget(53).op(OP_I32_GT_S).brIf(1)
        .lget(54).ctxLoad32(0, 36, 15).ctxLoad32(0, 41, 15).op(OP_I32_SUB).op(OP_I32_ADD).lset(54)
        .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
      .end().end()
      .lget(54).i32(1).op(OP_I32_SHR_S).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_ADD).ltee(55)
      .lget(45).op(OP_I32_GE_S).brIf(0)
      // Sub-split inside [gStart .. gEnd]
      .lget(47).lset(56).lget(48).lset(57).lget(49).lset(15)
      .block().loop()
        .lget(15).lget(53).op(OP_I32_GE_S).brIf(1)
        .ctxLoad32(0, 40, 15).lset(25)
        .lget(15).i32(1).op(OP_I32_ADD).lset(58).ctxLoad32(0, 39, 58).lset(26)
        .lget(26).lget(25).op(OP_I32_SUB).i32(1).op(OP_I32_ADD).lget(55).op(OP_I32_GE_S).iff()
          .i32(0).lset(41).lget(25).lset(27)
          .block().loop()
            .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
            .loadArr8(12, 27).op(OP_I32_EQZ).iff().lget(41).i32(1).op(OP_I32_ADD).lset(41).end()
            .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
          .end().end()
          .lget(41).lget(55).op(OP_I32_GE_S).iff()
            .lget(41).i32(1).op(OP_I32_SHR_S).lset(42)
            .i32(0).lset(38).lget(25).lset(27)
            .block().loop()
              .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
              .loadArr8(12, 27).op(OP_I32_EQZ).iff()
                .lget(38).lget(42).op(OP_I32_EQ).iff()
                  .loadArr32(10, 27).lset(29).loadArr32(11, 27).lset(30)
                  .lget(0).lget(56).lget(29).lget(56).op(OP_I32_SUB).lget(57).lget(30).lget(57).op(OP_I32_SUB).call(12)
                  .i32(0).op(OP_I32_LT_S).iff().i32(-1).ret().end()
                  .lget(29).i32(1).op(OP_I32_ADD).lset(56)
                  .lget(30).i32(1).op(OP_I32_ADD).lset(57)
                  .br(3)
                .end()
                .lget(38).i32(1).op(OP_I32_ADD).lset(38)
              .end()
              .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
            .end().end()
          .end()
        .end()
        .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
      .end().end()
      .lget(0).lget(56).lget(51).lget(56).op(OP_I32_SUB).lget(57).lget(52).lget(57).op(OP_I32_SUB).call(12)
      .i32(0).op(OP_I32_LT_S).iff().i32(-1).ret().end()
      .lget(51).i32(1).op(OP_I32_ADD).lset(47)
      .lget(52).i32(1).op(OP_I32_ADD).lset(48)
      .lget(53).i32(1).op(OP_I32_ADD).lset(49)
      .lget(50).i32(1).op(OP_I32_ADD).lset(50)
      .br(1) // continue si loop
    .end()
    // Direct leaf solve
    .lget(0).lget(47).lget(51).lget(47).op(OP_I32_SUB).lget(48).lget(52).lget(48).op(OP_I32_SUB).call(12)
    .i32(0).op(OP_I32_LT_S).iff().i32(-1).ret().end()
    .lget(51).i32(1).op(OP_I32_ADD).lset(47)
    .lget(52).i32(1).op(OP_I32_ADD).lset(48)
    .lget(53).i32(1).op(OP_I32_ADD).lset(49)
    .lget(50).i32(1).op(OP_I32_ADD).lset(50)
    .br(0)
  .end().end();

  c.ctxLoad(0, 31); // return numCh
  return encodeFunc(new Array(58).fill(I32), c);
}

function buildWasmBinary() {
  const types = [
    [[I32, I32, I32], [I32]], // 0: eqBytes, scanLines
    [[I32, I32], [I32]], // 1: hashSlice, writeUint
    [new Array(17).fill(I32), [I32]], // 2: internMiddle
    [new Array(10).fill(I32), [I32]], // 3: patienceLis
    [new Array(7).fill(I32), [I32]], // 4: smallEditDist
    [new Array(13).fill(I32), [I32]], // 5: myersChunk, formatPatch, formatPatchJson
    [new Array(6).fill(I32), [I32]], // 6: unescapeJsonAndScan
    [new Array(5).fill(I32), []], // 7: pushChangeWasm
    [new Array(5).fill(I32), [I32]], // 8: solveLeafWasm
    [[I32], [I32]], // 9: solveCertifiedWasm
  ];
  const funcTypeIdx = [0, 1, 0, 2, 3, 4, 5, 1, 5, 6, 5, 7, 8, 9];
  const exports = [
    ['eqBytes', 0],
    ['scanLines', 2],
    ['internMiddle', 3],
    ['patienceLis', 4],
    ['smallEditDist', 5],
    ['myersChunk', 6],
    ['formatPatch', 8],
    ['unescapeJsonAndScan', 9],
    ['formatPatchJson', 10],
    ['solveCertifiedWasm', 13],
  ];

  const tSec = [];
  uleb(tSec, types.length);
  for (const [params, res] of types) {
    tSec.push(0x60);
    uleb(tSec, params.length);
    for (const p of params) tSec.push(p);
    uleb(tSec, res.length);
    for (const r of res) tSec.push(r);
  }

  // Import memory: initial 448 pages = 28 MiB (holds raw JSON + working set + output with zero grow)
  const iSec = [];
  uleb(iSec, 1);
  encodeStr(iSec, 'env');
  encodeStr(iSec, 'mem');
  iSec.push(0x02, 0x00);
  uleb(iSec, 448);

  const fSec = [];
  uleb(fSec, funcTypeIdx.length);
  for (const idx of funcTypeIdx) uleb(fSec, idx);

  const eSec = [];
  uleb(eSec, exports.length);
  for (const [name, idx] of exports) {
    encodeStr(eSec, name);
    eSec.push(0x00);
    uleb(eSec, idx);
  }

  const bodies = [
    buildEqBytes(),
    buildHashSlice(),
    buildScanLines(),
    buildInternMiddle(),
    buildPatienceLis(),
    buildSmallEditDist(),
    buildMyersChunk(),
    buildWriteUint(),
    buildFormatPatch(false),
    buildUnescapeJsonAndScan(),
    buildFormatPatch(true),
    buildPushChangeWasm(),
    buildSolveLeafWasm(),
    buildSolveCertifiedWasm(),
  ];
  const cSec = [];
  uleb(cSec, bodies.length);
  for (const body of bodies) {
    for (let i = 0; i < body.length; i++) cSec.push(body[i]);
  }

  return new Uint8Array([
    0x00, 0x61, 0x73, 0x6d,
    0x01, 0x00, 0x00, 0x00,
    ...section(1, tSec),
    ...section(2, iSec),
    ...section(3, fSec),
    ...section(7, eSec),
    ...section(10, cSec),
  ]);
}

let cached = null;

export function getWasmCore() {
  if (cached !== null) return cached;
  const memory = new WebAssembly.Memory({ initial: 448 });
  const mod = new WebAssembly.Module(buildWasmBinary());
  const inst = new WebAssembly.Instance(mod, { env: { mem: memory } });
  cached = { memory, exports: inst.exports };
  return cached;
}
