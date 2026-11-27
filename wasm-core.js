// Zero-dependency inline WebAssembly SIMD128 engine for makefun-diff 1.0.0.
// Uses a flat Uint8Array binary emitter (<1 ms build) covering the full diff pipeline:
// - SIMD128 zero-copy raw-JSON line scanner (no unescaping, no 8.5 MB copy)
// - SIMD128 16-byte eqBytes + compact 1-array packed-u32 open-addressing line interning
// - Native WASM two-level certified slack decomposition + exact Myers kernels
// - Unified pure memory.copy formatter for both raw patches and raw-JSON patches.

const I32 = 0x7f;
const I64 = 0x7e;
const V128 = 0x7b;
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

const OP_I32_CTZ = 0x68;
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
const OP_I64_XOR = 0x85;
const OP_I32_WRAP_I64 = 0xa7;

// Flat buffer writer (avoids JS array push/spread overhead under Ignition)
class Buf {
  constructor(cap) {
    this.u = new Uint8Array(cap);
    this.p = 0;
  }
  b(x) { this.u[this.p++] = x; return this; }
  b2(x, y) { const u = this.u, p = this.p; u[p] = x; u[p + 1] = y; this.p = p + 2; return this; }
  b3(x, y, z) { const u = this.u, p = this.p; u[p] = x; u[p + 1] = y; u[p + 2] = z; this.p = p + 3; return this; }
  b4(w, x, y, z) { const u = this.u, p = this.p; u[p] = w; u[p + 1] = x; u[p + 2] = y; u[p + 3] = z; this.p = p + 4; return this; }
  uleb(v) {
    const u = this.u;
    let p = this.p, x = v >>> 0;
    while (x >= 0x80) { u[p++] = (x & 0x7f) | 0x80; x >>>= 7; }
    u[p++] = x;
    this.p = p;
    return this;
  }
  sleb(v) {
    const u = this.u;
    let p = this.p, x = v | 0;
    for (;;) {
      const byte = x & 0x7f;
      x >>= 7;
      if ((x === 0 && (byte & 0x40) === 0) || (x === -1 && (byte & 0x40) !== 0)) {
        u[p++] = byte;
        this.p = p;
        return this;
      }
      u[p++] = byte | 0x80;
    }
  }
  str(s) {
    this.uleb(s.length);
    const u = this.u;
    let p = this.p;
    for (let i = 0; i < s.length; i++) u[p++] = s.charCodeAt(i);
    this.p = p;
    return this;
  }
  bytes(arr, len) {
    this.u.set(len === undefined ? arr : arr.subarray(0, len), this.p);
    this.p += len === undefined ? arr.length : len;
    return this;
  }
  op(c) { this.u[this.p++] = c; return this; }
  i32(v) {
    if (v >= -64 && v <= 63) return this.b2(OP_I32_CONST, v & 0x7f);
    this.u[this.p++] = OP_I32_CONST;
    return this.sleb(v);
  }
  lget(i) { return i < 128 ? this.b2(OP_LGET, i) : this.b(OP_LGET).uleb(i); }
  lset(i) { return i < 128 ? this.b2(OP_LSET, i) : this.b(OP_LSET).uleb(i); }
  ltee(i) { return i < 128 ? this.b2(OP_LTEE, i) : this.b(OP_LTEE).uleb(i); }
  load32(off = 0) { return off < 128 ? this.b3(OP_I32_LOAD, 0, off) : this.b2(OP_I32_LOAD, 0).uleb(off); }
  load64(off = 0) { return off < 128 ? this.b3(OP_I64_LOAD, 0, off) : this.b2(OP_I64_LOAD, 0).uleb(off); }
  load8u(off = 0) { return off < 128 ? this.b3(OP_I32_LOAD8_U, 0, off) : this.b2(OP_I32_LOAD8_U, 0).uleb(off); }
  store32(off = 0) { return off < 128 ? this.b3(OP_I32_STORE, 0, off) : this.b2(OP_I32_STORE, 0).uleb(off); }
  store8(off = 0) { return off < 128 ? this.b3(OP_I32_STORE8, 0, off) : this.b2(OP_I32_STORE8, 0).uleb(off); }
  // SIMD128 helpers
  vload(off = 0) { return off < 128 ? this.b4(0xfd, 0x00, 0, off) : this.b3(0xfd, 0x00, 0).uleb(off); }
  vsplatByte(val) {
    const u = this.u;
    let p = this.p;
    u[p++] = 0xfd; u[p++] = 0x0c;
    for (let i = 0; i < 16; i++) u[p++] = val;
    this.p = p;
    return this;
  }
  simd(op) { return this.b2(0xfd, op); }
  block(t = VOID) { return this.b2(OP_BLOCK, t); }
  loop(t = VOID) { return this.b2(OP_LOOP, t); }
  iff(t = VOID) { return this.b2(OP_IF, t); }
  els() { return this.b(OP_ELSE); }
  end() { return this.b(OP_END); }
  br(d) { return this.b2(OP_BR, d); }
  brIf(d) { return this.b2(OP_BR_IF, d); }
  ret() { return this.b(OP_RETURN); }
  call(idx) { return this.b2(OP_CALL, idx); }
  memCopy() { return this.b4(0xfc, 0x0a, 0x00, 0x00); }
  memFill() { return this.b3(0xfc, 0x0b, 0x00); }
  addr32(baseL, idxL) {
    return this.lget(baseL).lget(idxL).i32(2).op(OP_I32_SHL).op(OP_I32_ADD);
  }
  loadArr32(baseL, idxL) { return this.addr32(baseL, idxL).load32(0); }
  loadArr8(baseL, idxL) { return this.lget(baseL).lget(idxL).op(OP_I32_ADD).load8u(0); }
  ctxLoad(ctxL, slot) { return this.lget(ctxL).load32(slot << 2); }
  ctxAddr32(ctxL, slot, idxL) {
    return this.lget(ctxL).load32(slot << 2).lget(idxL).i32(2).op(OP_I32_SHL).op(OP_I32_ADD);
  }
  ctxLoad32(ctxL, slot, idxL) { return this.ctxAddr32(ctxL, slot, idxL).load32(0); }
}

// Function indices:
// 0: eqBytes(p1, p2, len) -> i32                       [SIMD128 16B/iter]
// 1: scanLines(ptr, len, pStarts) -> i32               [64-bit SWAR for run()]
// 2: scanJsonRawSimd(pRaw, pos, rawEnd, pStarts, pOutMeta) -> i32  [SIMD128 zero-copy raw-JSON scanner]
// 3: internMiddle(ptrA, pStartsA, ptrB, pStartsB, prefix, midN, midM, htSize, pHt, pAIds, pBIds, pCntA, pCntB, pFirstPosA) -> i32
// 4: patienceLis(pAIds, n, pFlags, pPosB, pTailsVal, pTailsIdx, pMatchA, pMatchB, pPrevMatch, pOutMc) -> i32
// 5: smallEditDist(pA, pB, x0, x1, y0, y1, pV) -> i32
// 6: myersChunk(pA, pB, baseA, n, baseB, m, pVP, pVC, pTrace, pOff, pOpKind, pOpX, pOpY) -> i32
// 7: writeUint(dst, val) -> i32
// 8: formatPatch(ptrA, pStartsA, n, ptrB, pStartsB, m, pChO, pChP, pChDels, pChIns, numCh, pOut, pHunkBounds, jsonMode, oldBare, newBare) -> i32
// 9: pushChangeWasm(ctx, o, p, dels, ins) -> void
// 10: solveLeafWasm(ctx, baseA, cn, baseB, cm) -> i32
// 11: solveCertifiedWasm(ctx) -> i32

const scratchFuncBuf = new Buf(8192);
const scratchSecBuf = new Buf(16384);

function emitFunc(out, localGroups, emitBody) {
  const f = scratchFuncBuf;
  f.p = 0;
  f.uleb(localGroups.length);
  for (let i = 0; i < localGroups.length; i++) {
    f.uleb(localGroups[i][0]).b(localGroups[i][1]);
  }
  emitBody(f);
  f.b(OP_END);
  out.uleb(f.p).bytes(f.u, f.p);
}

// Inline 6-instruction line hash into local hL, using ptrL, startL, lenL, tmpL
function emitInlineHash(c, ptrL, startL, lenL, hL, tmpL) {
  c.lget(ptrL).lget(startL).op(OP_I32_ADD).lset(tmpL);
  c.i32(-2128831035).lget(lenL).op(OP_I32_XOR).lset(hL);
  c.lget(lenL).i32(4).op(OP_I32_GE_S).iff()
    .lget(hL).lget(tmpL).load32(0).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).lset(hL)
    .lget(hL).lget(tmpL).lget(lenL).op(OP_I32_ADD).i32(4).op(OP_I32_SUB).load32(0).op(OP_I32_XOR).i32(-1028477387).op(OP_I32_MUL).lset(hL)
    .lget(lenL).i32(8).op(OP_I32_GE_S).iff()
      .lget(hL).lget(tmpL).lget(lenL).i32(1).op(OP_I32_SHR_U).op(OP_I32_ADD).i32(2).op(OP_I32_SUB).load32(0).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).lset(hL)
    .end()
    .lget(lenL).i32(16).op(OP_I32_GE_S).iff()
      .lget(hL).lget(tmpL).lget(lenL).i32(2).op(OP_I32_SHR_U).op(OP_I32_ADD).load32(0).op(OP_I32_XOR).i32(-1028477387).op(OP_I32_MUL).lset(hL)
    .end()
  .els()
    .lget(lenL).i32(0).op(OP_I32_GT_S).iff()
      .lget(hL).lget(tmpL).load8u(0).op(OP_I32_XOR).i32(16777619).op(OP_I32_MUL).lset(hL)
      .lget(lenL).i32(1).op(OP_I32_GT_S).iff()
        .lget(hL).lget(tmpL).load8u(1).op(OP_I32_XOR).i32(16777619).op(OP_I32_MUL).lset(hL)
        .lget(lenL).i32(2).op(OP_I32_GT_S).iff()
          .lget(hL).lget(tmpL).load8u(2).op(OP_I32_XOR).i32(16777619).op(OP_I32_MUL).lset(hL)
        .end()
      .end()
    .end()
  .end();
  c.lget(hL).lget(hL).i32(16).op(OP_I32_SHR_U).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).ltee(hL)
   .lget(hL).i32(13).op(OP_I32_SHR_U).op(OP_I32_XOR).lset(hL);
}

function buildEqBytes(out) {
  // SIMD128 16-byte eqBytes(p1, p2, len) -> i32
  emitFunc(out, [], (c) => {
    c.block().loop()
      .lget(2).i32(16).op(OP_I32_LT_S).brIf(1)
      .lget(0).vload(0).lget(1).vload(0).simd(0x51).simd(0x53).iff().i32(0).ret().end()
      .lget(0).i32(16).op(OP_I32_ADD).lset(0)
      .lget(1).i32(16).op(OP_I32_ADD).lset(1)
      .lget(2).i32(16).op(OP_I32_SUB).lset(2)
      .br(0)
    .end().end();
    c.lget(2).i32(8).op(OP_I32_GE_S).iff()
      .lget(0).load64(0).lget(1).load64(0).op(OP_I64_NE).iff().i32(0).ret().end()
      .lget(0).i32(8).op(OP_I32_ADD).lset(0)
      .lget(1).i32(8).op(OP_I32_ADD).lset(1)
      .lget(2).i32(8).op(OP_I32_SUB).lset(2)
    .end();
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
  });
}

function buildScanLines(out) {
  // SIMD128 16-byte scanLines(ptr, len, pStarts) -> lineCount (used by run({old,new}))
  // locals: 3=pos, 4=cnt, 5=end16, 6=mask, 7=k, 8=vNL(v128)
  emitFunc(out, [[5, I32], [1, V128]], (c) => {
    c.lget(1).op(OP_I32_EQZ).iff().lget(2).i32(0).store32(0).i32(0).ret().end();
    c.lget(2).i32(0).store32(0);
    c.i32(0).lset(3).i32(0).lset(4);
    c.lget(1).i32(16).op(OP_I32_SUB).lset(5);
    c.vsplatByte(10).lset(8);
    c.block().loop()
      .lget(3).lget(5).op(OP_I32_GT_S).brIf(1)
      .lget(0).lget(3).op(OP_I32_ADD).vload(0).lget(8).simd(0x23).simd(0x64).ltee(6)
      .op(OP_I32_EQZ).iff()
        .lget(3).i32(16).op(OP_I32_ADD).lset(3).br(1)
      .end()
      .block().loop()
        .lget(6).op(OP_I32_EQZ).brIf(1)
        .lget(6).op(OP_I32_CTZ).lset(7)
        .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
        .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
        .lget(3).lget(7).op(OP_I32_ADD).i32(1).op(OP_I32_ADD).store32(0)
        .lget(6).lget(6).i32(1).op(OP_I32_SUB).op(OP_I32_AND).lset(6)
        .br(0)
      .end().end()
      .lget(3).i32(16).op(OP_I32_ADD).lset(3).br(0)
    .end().end();
    c.block().loop()
      .lget(3).lget(1).op(OP_I32_GE_S).brIf(1)
      .lget(0).lget(3).op(OP_I32_ADD).load8u(0).i32(10).op(OP_I32_EQ).iff()
        .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
        .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
        .lget(3).i32(1).op(OP_I32_ADD).store32(0)
      .end()
      .lget(3).i32(1).op(OP_I32_ADD).lset(3).br(0)
    .end().end();
    c.loadArr32(2, 4).lget(1).op(OP_I32_LT_S).iff()
      .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
      .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
      .lget(1).store32(0)
    .end();
    c.lget(4);
  });
}

function buildScanJsonRawSimd(out) {
  // Zero-copy SIMD128 raw-JSON line scanner!
  // params: 0=pRaw, 1=pos (index of opening '"'), 2=rawEnd, 3=pStarts, 4=pOutMeta
  // pOutMeta in: [maxLines], out: [endPos, bareFlag, rawStrLen]
  // returns: lineCount, -1 on non-ASCII/\u/\/, -2 if lineCount >= maxLines
  // locals: 5=maxLines, 6=lineCount, 7=rawEnd16, 8=mask, 9=k, 10=cur, 11=b, 12=esc, 13=start0
  //         14=v(v128), 15=v32, 16=v96, 17=v34, 18=v92
  emitFunc(out, [[9, I32], [5, V128]], (c) => {
    c.lget(4).load32(0).lset(5);
    c.lget(1).lget(2).op(OP_I32_GE_S).iff().i32(-1).ret().end();
    c.lget(0).lget(1).op(OP_I32_ADD).load8u(0).i32(34).op(OP_I32_NE).iff().i32(-1).ret().end();
    c.lget(1).i32(1).op(OP_I32_ADD).ltee(1).lset(13); // start0 = pos + 1
    c.lget(3).lget(13).store32(0); // starts[0] = start0
    c.i32(0).lset(6);
    c.lget(2).i32(16).op(OP_I32_SUB).lset(7);
    c.vsplatByte(32).lset(15).vsplatByte(96).lset(16).vsplatByte(34).lset(17).vsplatByte(92).lset(18);

    // 16-byte SIMD128 main loop
    c.block().loop()
      .lget(1).lget(7).op(OP_I32_GT_S).brIf(1)
      .lget(0).lget(1).op(OP_I32_ADD).vload(0).ltee(14)
      .lget(15).simd(0x71) // i8x16.sub(v, 32)
      .lget(16).simd(0x2c) // i8x16.ge_u(..., 96) => b < 32 || b >= 128
      .lget(14).lget(17).simd(0x23).simd(0x50) // | (v == '"')
      .lget(14).lget(18).simd(0x23).simd(0x50) // | (v == '\')
      .simd(0x64).ltee(8) // i8x16.bitmask
      .op(OP_I32_EQZ).iff()
        .lget(1).i32(16).op(OP_I32_ADD).lset(1).br(1)
      .end()
      // Drain all special bytes inside this 16-byte vector
      .block().loop()
        .lget(8).op(OP_I32_EQZ).brIf(1)
        .lget(8).op(OP_I32_CTZ).lset(9)
        .lget(1).lget(9).op(OP_I32_ADD).lset(10) // cur = pos + k
        .lget(0).lget(10).op(OP_I32_ADD).load8u(0).lset(11)
        // Backslash escape?
        .lget(11).i32(92).op(OP_I32_EQ).iff()
          .lget(10).i32(1).op(OP_I32_ADD).lget(2).op(OP_I32_GE_S).iff().i32(-1).ret().end()
          .lget(0).lget(10).op(OP_I32_ADD).load8u(1).lset(12)
          .lget(12).i32(110).op(OP_I32_EQ).iff() // '\n'
            .lget(6).i32(1).op(OP_I32_ADD).ltee(6)
            .lget(5).i32(0).op(OP_I32_GT_S).iff()
              .lget(6).lget(5).op(OP_I32_GE_S).iff().i32(-2).ret().end()
            .end()
            .i32(2).op(OP_I32_SHL).lget(3).op(OP_I32_ADD).lget(10).i32(2).op(OP_I32_ADD).store32(0)
          .els().lget(12).i32(114).op(OP_I32_EQ).iff() // '\r' (fast-path '\r\n'!)
            .lget(10).i32(3).op(OP_I32_ADD).lget(2).op(OP_I32_LT_S).iff()
              .lget(0).lget(10).op(OP_I32_ADD).load8u(2).i32(92).op(OP_I32_EQ).iff()
                .lget(0).lget(10).op(OP_I32_ADD).load8u(3).i32(110).op(OP_I32_EQ).iff()
                  .lget(6).i32(1).op(OP_I32_ADD).ltee(6)
                  .lget(5).i32(0).op(OP_I32_GT_S).iff()
                    .lget(6).lget(5).op(OP_I32_GE_S).iff().i32(-2).ret().end()
                  .end()
                  .i32(2).op(OP_I32_SHL).lget(3).op(OP_I32_ADD).lget(10).i32(4).op(OP_I32_ADD).store32(0)
                  .lget(9).i32(4).op(OP_I32_ADD).ltee(9).i32(16).op(OP_I32_LT_S).iff()
                    .lget(8).i32(-1).lget(9).op(OP_I32_SHL).op(OP_I32_AND).lset(8)
                    .br(7) // continue inner drain loop
                  .els()
                    .lget(10).i32(4).op(OP_I32_ADD).lset(1)
                    .br(9) // continue outer 16B loop
                  .end()
                .end()
              .end()
            .end()
          .els()
            // Allow only canonical JSON escapes: \", \\, \t, \b, \f (reject \u and \/)
            .lget(12).i32(34).op(OP_I32_NE)
            .lget(12).i32(92).op(OP_I32_NE).op(OP_I32_AND)
            .lget(12).i32(116).op(OP_I32_NE).op(OP_I32_AND)
            .lget(12).i32(98).op(OP_I32_NE).op(OP_I32_AND)
            .lget(12).i32(102).op(OP_I32_NE).op(OP_I32_AND)
            .iff().i32(-1).ret().end()
          .end().end()
          // Skip both '\' and escaped byte
          .lget(9).i32(2).op(OP_I32_ADD).ltee(9).i32(16).op(OP_I32_LT_S).iff()
            .lget(8).i32(-1).lget(9).op(OP_I32_SHL).op(OP_I32_AND).lset(8)
            .br(2) // continue inner drain loop
          .els()
            .lget(10).i32(2).op(OP_I32_ADD).lset(1)
            .br(4) // continue outer 16-byte loop! (0=else,1=if92,2=innerLoop,3=innerBlock,4=outerLoop)
          .end()
        .end()
        // Closing '"'
        .lget(11).i32(34).op(OP_I32_EQ).iff()
          .i32(0).lset(12) // bare = 0
          .loadArr32(3, 6).lget(10).op(OP_I32_LT_S).iff()
            .i32(1).lset(12)
            .lget(6).i32(1).op(OP_I32_ADD).ltee(6)
            .lget(5).i32(0).op(OP_I32_GT_S).iff()
              .lget(6).lget(5).op(OP_I32_GE_S).iff().i32(-2).ret().end()
            .end()
            .i32(2).op(OP_I32_SHL).lget(3).op(OP_I32_ADD).lget(10).store32(0)
          .end()
          .lget(4).lget(10).i32(1).op(OP_I32_ADD).store32(0) // endPos
          .lget(4).lget(12).store32(4) // bareFlag
          .lget(4).lget(10).lget(13).op(OP_I32_SUB).store32(8) // rawStrLen
          .lget(6).ret()
        .end()
        // Control char < 32 or non-ASCII >= 128 -> fallback
        .i32(-1).ret()
      .end().end()
      .lget(1).i32(16).op(OP_I32_ADD).lset(1)
      .br(0)
    .end().end();

    // Scalar tail (< 16 bytes remaining)
    c.block().loop()
      .lget(1).lget(2).op(OP_I32_GE_S).iff().i32(-1).ret().end()
      .lget(0).lget(1).op(OP_I32_ADD).load8u(0).lset(11)
      .lget(11).i32(34).op(OP_I32_EQ).iff()
        .i32(0).lset(12)
        .loadArr32(3, 6).lget(1).op(OP_I32_LT_S).iff()
          .i32(1).lset(12)
          .lget(6).i32(1).op(OP_I32_ADD).ltee(6)
          .lget(5).i32(0).op(OP_I32_GT_S).iff()
            .lget(6).lget(5).op(OP_I32_GE_S).iff().i32(-2).ret().end()
          .end()
          .i32(2).op(OP_I32_SHL).lget(3).op(OP_I32_ADD).lget(1).store32(0)
        .end()
        .lget(4).lget(1).i32(1).op(OP_I32_ADD).store32(0)
        .lget(4).lget(12).store32(4)
        .lget(4).lget(1).lget(13).op(OP_I32_SUB).store32(8)
        .lget(6).ret()
      .end()
      .lget(11).i32(92).op(OP_I32_EQ).iff()
        .lget(1).i32(1).op(OP_I32_ADD).lget(2).op(OP_I32_GE_S).iff().i32(-1).ret().end()
        .lget(0).lget(1).op(OP_I32_ADD).load8u(1).lset(12)
        .lget(12).i32(110).op(OP_I32_EQ).iff()
          .lget(6).i32(1).op(OP_I32_ADD).ltee(6)
          .lget(5).i32(0).op(OP_I32_GT_S).iff()
            .lget(6).lget(5).op(OP_I32_GE_S).iff().i32(-2).ret().end()
          .end()
          .i32(2).op(OP_I32_SHL).lget(3).op(OP_I32_ADD).lget(1).i32(2).op(OP_I32_ADD).store32(0)
        .els()
          .lget(12).i32(114).op(OP_I32_NE)
          .lget(12).i32(34).op(OP_I32_NE).op(OP_I32_AND)
          .lget(12).i32(92).op(OP_I32_NE).op(OP_I32_AND)
          .lget(12).i32(116).op(OP_I32_NE).op(OP_I32_AND)
          .lget(12).i32(98).op(OP_I32_NE).op(OP_I32_AND)
          .lget(12).i32(102).op(OP_I32_NE).op(OP_I32_AND)
          .iff().i32(-1).ret().end()
        .end()
        .lget(1).i32(2).op(OP_I32_ADD).lset(1).br(1)
      .end()
      .lget(11).i32(32).op(OP_I32_LT_S).lget(11).i32(128).op(OP_I32_GE_S).op(OP_I32_OR).iff().i32(-1).ret().end()
      .lget(1).i32(1).op(OP_I32_ADD).lset(1).br(0)
    .end().end();
    c.i32(-1);
  });
}

function buildInternMiddle(out) {
  // Compact 1-array packed-u32 hash table ((hash16<<16)|id16) + inline hash + hint-skipping!
  // Requires midN < 65530.
  // params: 0=ptrA, 1=pStartsA, 2=ptrB, 3=pStartsB, 4=prefix, 5=midN, 6=midM, 7=htSize,
  //         8=pHt, 9=pAIds, 10=pBIds, 11=pCntA, 12=pCntB, 13=pFirstPosA
  // locals: 14=mask, 15=nextId, 16=i, 17=s, 18=e, 19=len, 20=h, 21=slot, 22=id, 23=entry,
  //         24=candId, 25=tmp, 26=hint, 27=hs, 28=he, 29=hTag, 30=tmp2
  emitFunc(out, [[17, I32]], (c) => {
    c.lget(7).i32(1).op(OP_I32_SUB).lset(14);
    c.lget(8).i32(0).lget(7).i32(2).op(OP_I32_SHL).memFill();
    c.i32(1).lset(15).i32(0).lset(16);

    // Pass 1: Intern midA[0..midN)
    c.block().loop()
      .lget(16).lget(5).op(OP_I32_GE_S).brIf(1)
      .lget(4).lget(16).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(25)
      .load32(0).lset(17).lget(25).load32(4).lset(18)
      .lget(18).lget(17).op(OP_I32_SUB).lset(19);
      emitInlineHash(c, 0, 17, 19, 20, 25);
    c .lget(20).lget(14).op(OP_I32_AND).lset(21)
      .lget(20).i32(-65536).op(OP_I32_AND).lset(29) // hTag = h & 0xffff0000
      .block().loop()
        .loadArr32(8, 21).ltee(23)
        .op(OP_I32_EQZ).iff()
          .lget(15).lset(22)
          .lget(15).i32(1).op(OP_I32_ADD).lset(15)
          .addr32(8, 21).lget(29).lget(22).op(OP_I32_OR).store32(0)
          .addr32(11, 22).i32(0).store32(0)
          .addr32(13, 22).lget(16).store32(0)
          .br(2)
        .end()
        .lget(23).i32(-65536).op(OP_I32_AND).lget(29).op(OP_I32_EQ).iff()
          .lget(23).i32(65535).op(OP_I32_AND).lset(24)
          .lget(4).loadArr32(13, 24).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(25)
          .load32(0).lset(27).lget(25).load32(4).lget(27).op(OP_I32_SUB).lget(19).op(OP_I32_EQ).iff()
            .lget(0).lget(17).op(OP_I32_ADD).lget(0).lget(27).op(OP_I32_ADD).lget(19).call(0).iff()
              .lget(24).lset(22).br(4)
            .end()
          .end()
        .end()
        .lget(21).i32(1).op(OP_I32_ADD).lget(14).op(OP_I32_AND).lset(21).br(0)
      .end().end()
      .addr32(9, 16).lget(22).store32(0)
      .addr32(11, 22).loadArr32(11, 22).i32(1).op(OP_I32_ADD).store32(0)
      .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
    .end().end();

    c.lget(12).i32(0).lget(15).i32(1).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).memFill();

    // Pass 2: Intern midB[0..midM) with hint-skipping fast path (hint, hint+1)
    c.i32(0).lset(26).i32(0).lset(16);
    c.block().loop()
      .lget(16).lget(6).op(OP_I32_GE_S).brIf(1)
      .lget(4).lget(16).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(3).op(OP_I32_ADD).ltee(25)
      .load32(0).lset(17).lget(25).load32(4).lset(18)
      .lget(18).lget(17).op(OP_I32_SUB).lset(19)
      .block()
        .lget(26).lget(5).op(OP_I32_GE_S).brIf(0)
        .lget(4).lget(26).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(25)
        .load32(0).lset(27).lget(25).load32(4).lset(28)
        .lget(28).lget(27).op(OP_I32_SUB).lget(19).op(OP_I32_EQ).iff()
          .lget(2).lget(17).op(OP_I32_ADD).lget(0).lget(27).op(OP_I32_ADD).lget(19).call(0).iff()
            .loadArr32(9, 26).lset(22)
            .addr32(10, 16).lget(22).store32(0)
            .addr32(12, 22).loadArr32(12, 22).i32(1).op(OP_I32_ADD).store32(0)
            .lget(26).i32(1).op(OP_I32_ADD).lset(26)
            .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(3)
          .end()
        .end()
        .lget(26).i32(1).op(OP_I32_ADD).lget(5).op(OP_I32_GE_S).brIf(0)
        .lget(4).lget(26).op(OP_I32_ADD).i32(1).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(25)
        .load32(0).lset(27).lget(25).load32(4).lset(28)
        .lget(28).lget(27).op(OP_I32_SUB).lget(19).op(OP_I32_EQ).iff()
          .lget(2).lget(17).op(OP_I32_ADD).lget(0).lget(27).op(OP_I32_ADD).lget(19).call(0).iff()
            .lget(26).i32(1).op(OP_I32_ADD).lset(30)
            .loadArr32(9, 30).lset(22)
            .addr32(10, 16).lget(22).store32(0)
            .addr32(12, 22).loadArr32(12, 22).i32(1).op(OP_I32_ADD).store32(0)
            .lget(26).i32(2).op(OP_I32_ADD).lset(26)
            .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(3)
          .end()
        .end()
      .end();
      emitInlineHash(c, 2, 17, 19, 20, 25);
    c .lget(20).lget(14).op(OP_I32_AND).lset(21)
      .lget(20).i32(-65536).op(OP_I32_AND).lset(29)
      .i32(-2).lset(22)
      .block().loop()
        .loadArr32(8, 21).ltee(23).op(OP_I32_EQZ).brIf(1)
        .lget(23).i32(-65536).op(OP_I32_AND).lget(29).op(OP_I32_EQ).iff()
          .lget(23).i32(65535).op(OP_I32_AND).lset(24)
          .lget(4).loadArr32(13, 24).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(25)
          .load32(0).lset(27).lget(25).load32(4).lget(27).op(OP_I32_SUB).lget(19).op(OP_I32_EQ).iff()
            .lget(2).lget(17).op(OP_I32_ADD).lget(0).lget(27).op(OP_I32_ADD).lget(19).call(0).iff()
              .lget(24).lset(22).br(4)
            .end()
          .end()
        .end()
        .lget(21).i32(1).op(OP_I32_ADD).lget(14).op(OP_I32_AND).lset(21).br(0)
      .end().end()
      .addr32(10, 16).lget(22).store32(0)
      .lget(22).i32(0).op(OP_I32_GT_S).iff()
        .addr32(12, 22).loadArr32(12, 22).i32(1).op(OP_I32_ADD).store32(0)
        .loadArr32(11, 22).i32(1).op(OP_I32_EQ).iff()
          .loadArr32(13, 22).i32(1).op(OP_I32_ADD).lset(26)
        .els()
          .lget(26).i32(1).op(OP_I32_ADD).lset(26)
        .end()
      .end()
      .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
    .end().end();

    // Mark unmatched old lines as -1
    c.i32(0).lset(16);
    c.block().loop()
      .lget(16).lget(5).op(OP_I32_GE_S).brIf(1)
      .loadArr32(9, 16).lset(22)
      .loadArr32(12, 22).op(OP_I32_EQZ).iff().addr32(9, 16).i32(-1).store32(0).end()
      .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
    .end().end();
    c.lget(15);
  });
}

function buildPatienceLis(out) {
  emitFunc(out, [[8, I32]], (c) => {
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
      .lget(10).i32(1).op(OP_I32_ADD).lset(10).br(0)
    .end().end();
    c.lget(9).lget(16).store32(0);
    c.lget(17);
  });
}

function buildSmallEditDist(out) {
  emitFunc(out, [[10, I32]], (c) => {
    c.block().loop()
      .lget(2).lget(3).op(OP_I32_GE_S).brIf(1)
      .lget(4).lget(5).op(OP_I32_GE_S).brIf(1)
      .loadArr32(0, 2).loadArr32(1, 4).op(OP_I32_NE).brIf(1)
      .lget(2).i32(1).op(OP_I32_ADD).lset(2)
      .lget(4).i32(1).op(OP_I32_ADD).lset(4).br(0)
    .end().end();
    c.block().loop()
      .lget(3).lget(2).op(OP_I32_LE_S).brIf(1)
      .lget(5).lget(4).op(OP_I32_LE_S).brIf(1)
      .lget(3).i32(1).op(OP_I32_SUB).lset(13)
      .lget(5).i32(1).op(OP_I32_SUB).lset(14)
      .loadArr32(0, 13).loadArr32(1, 14).op(OP_I32_NE).brIf(1)
      .lget(13).lset(3).lget(14).lset(5).br(0)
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
          .lget(14).i32(1).op(OP_I32_ADD).lset(14).br(0)
        .end().end()
        .addr32(6, 15).lget(13).store32(0)
        .lget(13).lget(7).op(OP_I32_GE_S).iff().lget(14).lget(8).op(OP_I32_GE_S).iff().lget(11).ret().end().end()
        .lget(12).i32(2).op(OP_I32_ADD).lset(12).br(0)
      .end().end()
      .lget(11).i32(1).op(OP_I32_ADD).lset(11).br(0)
    .end().end();
    c.lget(9);
  });
}

function buildMyersChunk(out) {
  emitFunc(out, [[17, I32]], (c) => {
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
            .lget(17).i32(2).op(OP_I32_ADD).lset(17).br(2)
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
          .lget(24).i32(1).op(OP_I32_ADD).lset(24).br(0)
        .end().end()
        .addr32(7, 18).lget(23).store32(0)
        .addr32(8, 15).lget(23).store32(0)
        .lget(15).i32(1).op(OP_I32_ADD).lset(15)
        .lget(23).lget(3).op(OP_I32_GE_S).iff()
          .lget(24).lget(5).op(OP_I32_GE_S).iff()
            .lget(16).lset(25).br(5)
          .end()
        .end()
        .lget(17).i32(2).op(OP_I32_ADD).lset(17).br(0)
      .end().end()
      .lget(6).lset(26).lget(7).lset(6).lget(26).lset(7)
      .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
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
  });
}

function buildWriteUint(out) {
  emitFunc(out, [[3, I32]], (c) => {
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
  });
}

function emitAscii(c, dstL, str) {
  for (let i = 0; i < str.length; i++) c.lget(dstL).i32(str.charCodeAt(i)).store8(i);
  c.lget(dstL).i32(str.length).op(OP_I32_ADD).lset(dstL);
}

function emitNewline(c, dstL, jsonModeL) {
  c.lget(jsonModeL).iff()
    .lget(dstL).i32(92).store8(0).lget(dstL).i32(110).store8(1)
    .lget(dstL).i32(2).op(OP_I32_ADD).lset(dstL)
  .els()
    .lget(dstL).i32(10).store8(0)
    .lget(dstL).i32(1).op(OP_I32_ADD).lset(dstL)
  .end();
}

function emitCopyLineUnified(c, dstL, opChar, ptrBaseL, pStartsL, lineIdxL, bareIdxL, jsonModeL, sL, lenL) {
  c.lget(dstL).i32(opChar).store8(0);
  c.lget(dstL).i32(1).op(OP_I32_ADD).lset(dstL);
  c.addr32(pStartsL, lineIdxL).ltee(sL);
  c.load32(4).lget(sL).load32(0).ltee(sL).op(OP_I32_SUB).lset(lenL);
  c.lget(dstL).lget(ptrBaseL).lget(sL).op(OP_I32_ADD).lget(lenL).memCopy();
  c.lget(dstL).lget(lenL).op(OP_I32_ADD).lset(dstL);
  c.lget(lineIdxL).lget(bareIdxL).op(OP_I32_EQ).iff()
    .lget(jsonModeL).iff()
      .lget(dstL).i32(92).store8(0).lget(dstL).i32(110).store8(1)
      .lget(dstL).i32(37).store8(2)
      .lget(dstL).i32(92).store8(3).lget(dstL).i32(110).store8(4)
      .lget(dstL).i32(5).op(OP_I32_ADD).lset(dstL)
    .els()
      .lget(dstL).i32(10).store8(0).lget(dstL).i32(37).store8(1).lget(dstL).i32(10).store8(2)
      .lget(dstL).i32(3).op(OP_I32_ADD).lset(dstL)
    .end()
  .end();
}

function buildFormatPatch(out) {
  // Unified pure memory.copy formatter for BOTH raw (jsonMode=0) and raw-JSON (jsonMode=1)!
  // params: 0=ptrA, 1=pStartsA, 2=n, 3=ptrB, 4=pStartsB, 5=m,
  //         6=pChO, 7=pChP, 8=pChDels, 9=pChIns, 10=numCh, 11=pOut, 12=pHunkBounds,
  //         13=jsonMode, 14=oldBare, 15=newBare
  // locals: 16=dst, 17=delTot, 18=insTot, 19=numHunks, 20=ci, 21=co, 22=prevEnd,
  //         23=hi, 24=hStart, 25=hEnd, 26=oldS, 27=newS, 28=oldE, 29=newE,
  //         30=at, 31=k, 32=o, 33=p, 34=d, 35=ins, 36=rem, 37=tmp, 38=sL, 39=lenL
  emitFunc(out, [[24, I32]], (c) => {
    c.lget(11).lset(16).i32(0).lset(17).i32(0).lset(18).i32(0).lset(19);
    c.lget(13).iff().lget(16).i32(34).store8(0).lget(16).i32(1).op(OP_I32_ADD).lset(16).end();

    c.i32(0).lset(20);
    c.block().loop()
      .lget(20).lget(10).op(OP_I32_GE_S).brIf(1)
      .lget(17).loadArr32(8, 20).op(OP_I32_ADD).lset(17)
      .lget(18).loadArr32(9, 20).op(OP_I32_ADD).lset(18)
      .loadArr32(6, 20).lset(21)
      .lget(20).op(OP_I32_EQZ).iff()
        .lget(12).i32(0).store32(0).i32(1).lset(19)
      .els()
        .lget(20).i32(1).op(OP_I32_SUB).lset(37)
        .loadArr32(6, 37).loadArr32(8, 37).op(OP_I32_ADD).lset(22)
        .lget(21).lget(22).op(OP_I32_SUB).i32(6).op(OP_I32_GT_S).iff()
          .lget(19).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_SUB).lset(37)
          .addr32(12, 37).lget(20).store32(0)
          .lget(19).i32(1).op(OP_I32_SHL).lset(37)
          .addr32(12, 37).lget(20).store32(0)
          .lget(19).i32(1).op(OP_I32_ADD).lset(19)
        .end()
      .end()
      .lget(20).i32(1).op(OP_I32_ADD).lset(20).br(0)
    .end().end();
    c.lget(10).i32(0).op(OP_I32_GT_S).iff()
      .lget(19).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_SUB).lset(37)
      .addr32(12, 37).lget(10).store32(0)
    .end();

    emitAscii(c, 16, 'makefun-diff/1 old=');
    c.lget(16).lget(2).call(7).lset(16);
    emitAscii(c, 16, ' new=');
    c.lget(16).lget(5).call(7).lset(16);
    emitAscii(c, 16, ' hunks=');
    c.lget(16).lget(19).call(7).lset(16);
    emitAscii(c, 16, ' deleted=');
    c.lget(16).lget(17).call(7).lset(16);
    emitAscii(c, 16, ' inserted=');
    c.lget(16).lget(18).call(7).lset(16);
    emitNewline(c, 16, 13);

    c.i32(0).lset(23);
    c.block().loop()
      .lget(23).lget(19).op(OP_I32_GE_S).brIf(1)
      .lget(23).i32(1).op(OP_I32_SHL).lset(37).loadArr32(12, 37).lset(24)
      .lget(37).i32(1).op(OP_I32_ADD).lset(37).loadArr32(12, 37).lset(25)
      .loadArr32(6, 24).lset(32).loadArr32(7, 24).lset(33)
      .lget(32).i32(3).op(OP_I32_GT_S).iff(I32).lget(32).i32(3).op(OP_I32_SUB).els().i32(0).end().lset(26)
      .lget(33).lget(32).lget(26).op(OP_I32_SUB).op(OP_I32_SUB).lset(27)
      .lget(25).i32(1).op(OP_I32_SUB).lset(37)
      .loadArr32(6, 37).loadArr32(8, 37).op(OP_I32_ADD).lset(34)
      .loadArr32(7, 37).loadArr32(9, 37).op(OP_I32_ADD).lset(35)
      .lget(2).lget(34).op(OP_I32_SUB).ltee(36).i32(3).op(OP_I32_GT_S).iff().i32(3).lset(36).end()
      .lget(34).lget(36).op(OP_I32_ADD).lset(28)
      .lget(35).lget(36).op(OP_I32_ADD).lset(29)

      .lget(16).i32(64).store8(0).lget(16).i32(32).store8(1).lget(16).i32(2).op(OP_I32_ADD).lset(16)
      .lget(16).lget(26).i32(1).op(OP_I32_ADD).call(7).lset(16)
      .lget(16).i32(32).store8(0).lget(16).i32(1).op(OP_I32_ADD).lset(16)
      .lget(16).lget(28).lget(26).op(OP_I32_SUB).call(7).lset(16)
      .lget(16).i32(32).store8(0).lget(16).i32(1).op(OP_I32_ADD).lset(16)
      .lget(16).lget(27).i32(1).op(OP_I32_ADD).call(7).lset(16)
      .lget(16).i32(32).store8(0).lget(16).i32(1).op(OP_I32_ADD).lset(16)
      .lget(16).lget(29).lget(27).op(OP_I32_SUB).call(7).lset(16);
      emitNewline(c, 16, 13);

    c .lget(26).lset(30).lget(24).lset(31)
      .block().loop()
        .lget(31).lget(25).op(OP_I32_GE_S).brIf(1)
        .loadArr32(6, 31).lset(32).loadArr32(7, 31).lset(33)
        .loadArr32(8, 31).lset(34).loadArr32(9, 31).lset(35)
        .block().loop()
          .lget(30).lget(32).op(OP_I32_GE_S).brIf(1)
          .lget(30).lset(37);
          emitCopyLineUnified(c, 16, 61, 0, 1, 37, 14, 13, 38, 39);
    c     .lget(30).i32(1).op(OP_I32_ADD).lset(30).br(0)
        .end().end()
        .i32(0).lset(36)
        .block().loop()
          .lget(36).lget(34).op(OP_I32_GE_S).brIf(1)
          .lget(32).lget(36).op(OP_I32_ADD).lset(37);
          emitCopyLineUnified(c, 16, 45, 0, 1, 37, 14, 13, 38, 39);
    c     .lget(36).i32(1).op(OP_I32_ADD).lset(36).br(0)
        .end().end()
        .i32(0).lset(36)
        .block().loop()
          .lget(36).lget(35).op(OP_I32_GE_S).brIf(1)
          .lget(33).lget(36).op(OP_I32_ADD).lset(37);
          emitCopyLineUnified(c, 16, 43, 3, 4, 37, 15, 13, 38, 39);
    c     .lget(36).i32(1).op(OP_I32_ADD).lset(36).br(0)
        .end().end()
        .lget(32).lget(34).op(OP_I32_ADD).lset(30)
        .lget(31).i32(1).op(OP_I32_ADD).lset(31).br(0)
      .end().end()
      .block().loop()
        .lget(30).lget(28).op(OP_I32_GE_S).brIf(1)
        .lget(30).lset(37);
        emitCopyLineUnified(c, 16, 61, 0, 1, 37, 14, 13, 38, 39);
    c   .lget(30).i32(1).op(OP_I32_ADD).lset(30).br(0)
      .end().end()
      .lget(23).i32(1).op(OP_I32_ADD).lset(23).br(0)
    .end().end();

    c.lget(13).iff().lget(16).i32(34).store8(0).lget(16).i32(1).op(OP_I32_ADD).lset(16).end();
    c.lget(16).lget(11).op(OP_I32_SUB);
  });
}

function buildPushChangeWasm(out) {
  emitFunc(out, [[2, I32]], (c) => {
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
  });
}

function buildSolveLeafWasm(out) {
  emitFunc(out, [[10, I32]], (c) => {
    c.ctxLoad(0, 0).lset(5).ctxLoad(0, 2).lset(6).ctxLoad(0, 7).lset(7);
    c.block().loop()
      .lget(2).op(OP_I32_EQZ).brIf(1).lget(4).op(OP_I32_EQZ).brIf(1)
      .loadArr32(5, 1).loadArr32(6, 3).op(OP_I32_NE).brIf(1)
      .lget(1).i32(1).op(OP_I32_ADD).lset(1).lget(3).i32(1).op(OP_I32_ADD).lset(3)
      .lget(2).i32(1).op(OP_I32_SUB).lset(2).lget(4).i32(1).op(OP_I32_SUB).lset(4).br(0)
    .end().end();
    c.lget(2).op(OP_I32_EQZ).iff()
      .lget(4).i32(0).op(OP_I32_GT_S).iff()
        .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).i32(0).lget(4).call(9)
      .end().i32(0).ret()
    .end();
    c.lget(4).op(OP_I32_EQZ).iff()
      .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).lget(2).i32(0).call(9)
      .i32(0).ret()
    .end();
    c.lget(2).i32(1).op(OP_I32_EQ).iff()
      .loadArr32(5, 1).ltee(9).i32(0).op(OP_I32_GE_S).iff()
        .i32(1).lset(8)
        .block().loop()
          .lget(8).lget(4).op(OP_I32_GE_S).brIf(1)
          .lget(3).lget(8).op(OP_I32_ADD).lset(10).loadArr32(6, 10).lget(9).op(OP_I32_EQ).iff()
            .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).i32(0).lget(8).call(9)
            .lget(8).i32(1).op(OP_I32_ADD).lget(4).op(OP_I32_LT_S).iff()
              .lget(0).lget(7).lget(1).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
              .lget(7).lget(3).op(OP_I32_ADD).lget(8).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
              .i32(0).lget(4).lget(8).op(OP_I32_SUB).i32(1).op(OP_I32_SUB).call(9)
            .end().i32(0).ret()
          .end()
          .lget(8).i32(1).op(OP_I32_ADD).lset(8).br(0)
        .end().end()
      .end()
      .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).i32(1).lget(4).call(9)
      .i32(0).ret()
    .end();
    c.lget(4).i32(1).op(OP_I32_EQ).iff()
      .loadArr32(6, 3).ltee(9).i32(0).op(OP_I32_GE_S).iff()
        .i32(1).lset(8)
        .block().loop()
          .lget(8).lget(2).op(OP_I32_GE_S).brIf(1)
          .lget(1).lget(8).op(OP_I32_ADD).lset(10).loadArr32(5, 10).lget(9).op(OP_I32_EQ).iff()
            .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).lget(8).i32(0).call(9)
            .lget(8).i32(1).op(OP_I32_ADD).lget(2).op(OP_I32_LT_S).iff()
              .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(8).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
              .lget(7).lget(3).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
              .lget(2).lget(8).op(OP_I32_SUB).i32(1).op(OP_I32_SUB).i32(0).call(9)
            .end().i32(0).ret()
          .end()
          .lget(8).i32(1).op(OP_I32_ADD).lset(8).br(0)
        .end().end()
      .end()
      .lget(0).lget(7).lget(1).op(OP_I32_ADD).lget(7).lget(3).op(OP_I32_ADD).lget(2).i32(1).call(9)
      .i32(0).ret()
    .end();
    c.lget(2).lget(4).op(OP_I32_ADD).i32(950).op(OP_I32_GT_S).iff()
      .lget(0).i32(1).store32(52 << 2)
      .lget(0).lget(1).lget(3).i32(0).lget(2).op(OP_I32_SUB).i32(0).lget(4).op(OP_I32_SUB).call(9)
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
      .lget(0).lget(7).loadArr32(12, 8).op(OP_I32_ADD).lget(7).loadArr32(13, 8).op(OP_I32_ADD)
      .lget(14).op(OP_I32_EQZ).lget(14).i32(1).op(OP_I32_EQ).call(9)
      .lget(8).i32(1).op(OP_I32_ADD).lset(8).br(0)
    .end().end();
    c.i32(0);
  });
}

function buildSolveCertifiedWasm(out) {
  emitFunc(out, [[58, I32]], (c) => {
    c.ctxLoad(0, 0).lset(1).ctxLoad(0, 1).lset(2)
     .ctxLoad(0, 2).lset(3).ctxLoad(0, 3).lset(4)
     .ctxLoad(0, 4).lset(5).ctxLoad(0, 5).lset(6)
     .ctxLoad(0, 6).lset(7).ctxLoad(0, 8).lset(8)
     .ctxLoad(0, 9).lset(9).ctxLoad(0, 15).lset(10)
     .ctxLoad(0, 16).lset(11).ctxLoad(0, 17).lset(12);
    c.lget(0).i32(0).store32(31 << 2);
    c.lget(0).lget(2).lget(4).op(OP_I32_ADD).store32(51 << 2);
    c.lget(0).i32(0).store32(52 << 2);

    c.lget(2).lget(4).op(OP_I32_ADD).i32(128).op(OP_I32_LE_S).iff()
      .lget(0).i32(0).lget(2).i32(0).lget(4).call(10).i32(0).op(OP_I32_LT_S).iff().i32(-1).ret().end()
      .ctxLoad(0, 31).ret()
    .end();

    // Step 1: 1-to-1 unique lines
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
    c.ctxLoad(0, 18).load32(0).lset(14);
    c.lget(13).i32(4).op(OP_I32_LT_S).iff().i32(-1).ret().end();

    c.lget(13).i32(1).op(OP_I32_SUB).lset(15);
    c.ctxLoad32(0, 11, 15).lset(18);
    c.lget(13).lset(15);
    c.block().loop()
      .lget(15).i32(1).op(OP_I32_LT_S).brIf(1)
      .ctxLoad32(0, 12, 18).lset(29).ctxLoad32(0, 13, 18).lset(30)
      .addr32(10, 15).lget(29).store32(0).addr32(11, 15).lget(30).store32(0)
      .loadArr32(1, 29).lset(17)
      .lget(9).lget(17).op(OP_I32_ADD).loadArr8(9, 17).i32(2).op(OP_I32_OR).store8(0)
      .ctxLoad32(0, 14, 18).lset(18)
      .lget(15).i32(1).op(OP_I32_SUB).lset(15).br(0)
    .end().end();
    c.lget(10).i32(-1).store32(0).lget(11).i32(-1).store32(0);
    c.lget(13).i32(1).op(OP_I32_ADD).lset(15);
    c.addr32(10, 15).lget(2).store32(0).addr32(11, 15).lget(4).store32(0);

    // Step 3: Pair tight non-LIS unique lines
    c.lget(12).i32(0).lget(13).i32(2).op(OP_I32_ADD).memFill();
    c.i32(0).lset(19);
    c.lget(14).lget(13).op(OP_I32_GT_S).iff()
      .i32(0).lset(20).i32(0).lset(15)
      .block().loop()
        .lget(15).lget(2).op(OP_I32_GE_S).brIf(1)
        .loadArr32(1, 15).ltee(17).i32(0).op(OP_I32_GT_S).iff()
          .loadArr8(9, 17).i32(3).op(OP_I32_AND).i32(1).op(OP_I32_EQ).iff()
            .block().loop()
              .lget(20).lget(13).op(OP_I32_GE_S).brIf(1)
              .lget(20).i32(1).op(OP_I32_ADD).lset(58).loadArr32(10, 58).lget(15).op(OP_I32_GE_S).brIf(1)
              .lget(20).i32(1).op(OP_I32_ADD).lset(20).br(0)
            .end().end()
            .loadArr32(8, 17).i32(1).op(OP_I32_SUB).lset(16)
            .i32(0).lset(22).lget(13).lset(23)
            .block().loop()
              .lget(22).lget(23).op(OP_I32_GE_S).brIf(1)
              .lget(22).lget(23).op(OP_I32_ADD).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_U).lset(24)
              .loadArr32(11, 24).lget(16).op(OP_I32_LT_S).iff().lget(24).lset(22)
              .els().lget(24).i32(1).op(OP_I32_SUB).lset(23).end().br(0)
            .end().end()
            .lget(22).lset(21)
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

    // Step 4: Collect non-empty gaps (fast-skip empty adjacent LIS pairs!)
    c.i32(0).lset(28).i32(0).lset(15);
    c.block().loop()
      .lget(15).lget(13).op(OP_I32_GT_S).brIf(1)
      .lget(15).op(OP_I32_EQZ).iff().i32(0).lset(29).i32(0).lset(30)
      .els().loadArr32(10, 15).i32(1).op(OP_I32_ADD).lset(29).loadArr32(11, 15).i32(1).op(OP_I32_ADD).lset(30).end()
      .lget(15).i32(1).op(OP_I32_ADD).lset(58)
      .loadArr32(10, 58).lset(31).loadArr32(11, 58).lset(32)
      .lget(29).lget(31).op(OP_I32_NE).lget(30).lget(32).op(OP_I32_NE).op(OP_I32_OR).iff()
        .block().loop()
          .lget(29).lget(31).op(OP_I32_GE_S).brIf(1).lget(30).lget(32).op(OP_I32_GE_S).brIf(1)
          .loadArr32(1, 29).loadArr32(3, 30).op(OP_I32_NE).brIf(1)
          .lget(29).i32(1).op(OP_I32_ADD).lset(29).lget(30).i32(1).op(OP_I32_ADD).lset(30).br(0)
        .end().end()
        .block().loop()
          .lget(31).lget(29).op(OP_I32_LE_S).brIf(1).lget(32).lget(30).op(OP_I32_LE_S).brIf(1)
          .lget(31).i32(1).op(OP_I32_SUB).lset(22).lget(32).i32(1).op(OP_I32_SUB).lset(23)
          .loadArr32(1, 22).loadArr32(3, 23).op(OP_I32_NE).brIf(1)
          .lget(22).lset(31).lget(23).lset(32).br(0)
        .end().end()
        .lget(29).lget(31).op(OP_I32_NE).lget(30).lget(32).op(OP_I32_NE).op(OP_I32_OR).iff()
          .lget(31).lget(29).op(OP_I32_SUB).lget(32).lget(30).op(OP_I32_SUB).op(OP_I32_ADD).i32(900).op(OP_I32_GT_S).iff().i32(-2).ret().end()
          .lget(1).lget(3).lget(29).lget(31).lget(30).lget(32).ctxLoad(0, 19).call(5).lset(33)
          .i32(0).lset(34).i32(0).lset(35).lget(29).lset(16)
          .block().loop()
            .lget(16).lget(31).op(OP_I32_GE_S).brIf(1)
            .loadArr32(1, 16).ltee(17).i32(0).op(OP_I32_LT_S).iff()
              .lget(34).i32(1).op(OP_I32_ADD).lset(34).lget(35).i32(1).op(OP_I32_ADD).lset(35)
            .els().loadArr8(9, 17).i32(12).op(OP_I32_AND).iff().lget(35).i32(1).op(OP_I32_ADD).lset(35).end().end()
            .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
          .end().end()
          .lget(30).lset(16)
          .block().loop()
            .lget(16).lget(32).op(OP_I32_GE_S).brIf(1)
            .loadArr32(3, 16).ltee(17).i32(0).op(OP_I32_LT_S).iff()
              .lget(34).i32(1).op(OP_I32_ADD).lset(34).lget(35).i32(1).op(OP_I32_ADD).lset(35)
            .els().loadArr8(9, 17).i32(12).op(OP_I32_AND).iff().lget(35).i32(1).op(OP_I32_ADD).lset(35).end().end()
            .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
          .end().end()
          .ctxAddr32(0, 32, 28).lget(29).store32(0).ctxAddr32(0, 33, 28).lget(30).store32(0)
          .ctxAddr32(0, 34, 28).lget(31).store32(0).ctxAddr32(0, 35, 28).lget(32).store32(0)
          .ctxAddr32(0, 36, 28).lget(33).store32(0).ctxAddr32(0, 37, 28).lget(34).store32(0)
          .ctxAddr32(0, 38, 28).lget(35).store32(0).ctxAddr32(0, 39, 28).lget(15).store32(0)
          .ctxAddr32(0, 40, 28).lget(15).i32(1).op(OP_I32_ADD).store32(0)
          .lget(28).i32(1).op(OP_I32_ADD).lset(28)
        .end()
      .end()
      .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
    .end().end();

    c.lget(28).op(OP_I32_EQZ).iff().i32(0).ret().end();

    // Step 5: Merge tiny adjacent under-guarded gaps
    c.i32(1).lset(36);
    c.block().loop()
      .lget(36).op(OP_I32_EQZ).brIf(1)
      .i32(0).lset(36).i32(0).lset(37).i32(0).lset(15)
      .block().loop()
        .lget(15).lget(28).op(OP_I32_GE_S).brIf(1)
        .block()
          .lget(37).op(OP_I32_EQZ).brIf(0)
          .lget(37).i32(1).op(OP_I32_SUB).lset(38)
          .ctxLoad32(0, 36, 38).ctxLoad32(0, 38, 38).op(OP_I32_SUB).ltee(39)
          .i32(0).op(OP_I32_GT_S).iff(I32).lget(39).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).els().i32(0).end().lset(39)
          .ctxLoad32(0, 36, 15).ctxLoad32(0, 38, 15).op(OP_I32_SUB).ltee(40)
          .i32(0).op(OP_I32_GT_S).iff(I32).lget(40).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).els().i32(0).end().lset(40)
          .lget(39).lget(40).op(OP_I32_ADD).op(OP_I32_EQZ).brIf(0)
          .ctxLoad32(0, 36, 38).ctxLoad32(0, 36, 15).op(OP_I32_ADD).i32(80).op(OP_I32_GT_S).brIf(0)
          .ctxLoad32(0, 34, 15).ctxLoad32(0, 32, 38).op(OP_I32_SUB)
          .ctxLoad32(0, 35, 15).ctxLoad32(0, 33, 38).op(OP_I32_SUB).op(OP_I32_ADD).i32(240).op(OP_I32_GT_S).brIf(0)
          .i32(0).lset(41).i32(0).lset(42)
          .ctxLoad32(0, 40, 38).lset(25).ctxLoad32(0, 39, 15).lset(26).lget(25).lset(27)
          .block().loop()
            .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
            .loadArr8(12, 27).ltee(58).op(OP_I32_EQZ).iff().lget(41).i32(1).op(OP_I32_ADD).lset(41)
            .els().lget(58).i32(2).op(OP_I32_EQ).iff().i32(1).lset(42).br(3).end().end()
            .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
          .end().end()
          .lget(42).brIf(0)
          .lget(41).lget(39).lget(40).op(OP_I32_ADD).op(OP_I32_GE_S).brIf(0)
          .ctxLoad32(0, 32, 38).lset(29).ctxLoad32(0, 33, 38).lset(30)
          .ctxLoad32(0, 34, 15).lset(31).ctxLoad32(0, 35, 15).lset(32)
          .lget(1).lget(3).lget(29).lget(31).lget(30).lget(32).ctxLoad(0, 19).call(5).lset(33)
          .lget(25).lset(27)
          .block().loop()
            .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
            .lget(12).lget(27).op(OP_I32_ADD).i32(3).store8(0)
            .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
          .end().end()
          .ctxAddr32(0, 34, 38).lget(31).store32(0).ctxAddr32(0, 35, 38).lget(32).store32(0)
          .ctxAddr32(0, 40, 38).ctxLoad32(0, 40, 15).store32(0).ctxAddr32(0, 36, 38).lget(33).store32(0)
          .i32(0).lset(34).i32(0).lset(35).lget(29).lset(16)
          .block().loop()
            .lget(16).lget(31).op(OP_I32_GE_S).brIf(1)
            .loadArr32(1, 16).ltee(17).i32(0).op(OP_I32_LT_S).iff()
              .lget(34).i32(1).op(OP_I32_ADD).lset(34).lget(35).i32(1).op(OP_I32_ADD).lset(35)
            .els().loadArr8(9, 17).i32(12).op(OP_I32_AND).iff().lget(35).i32(1).op(OP_I32_ADD).lset(35).end().end()
            .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
          .end().end()
          .lget(30).lset(16)
          .block().loop()
            .lget(16).lget(32).op(OP_I32_GE_S).brIf(1)
            .loadArr32(3, 16).ltee(17).i32(0).op(OP_I32_LT_S).iff()
              .lget(34).i32(1).op(OP_I32_ADD).lset(34).lget(35).i32(1).op(OP_I32_ADD).lset(35)
            .els().loadArr8(9, 17).i32(12).op(OP_I32_AND).iff().lget(35).i32(1).op(OP_I32_ADD).lset(35).end().end()
            .lget(16).i32(1).op(OP_I32_ADD).lset(16).br(0)
          .end().end()
          .ctxAddr32(0, 37, 38).lget(34).store32(0).ctxAddr32(0, 38, 38).lget(35).store32(0)
          .i32(1).lset(36).lget(15).i32(1).op(OP_I32_ADD).lset(15).br(1)
        .end()
        .lget(37).lget(15).op(OP_I32_NE).iff()
          .ctxAddr32(0, 32, 37).ctxLoad32(0, 32, 15).store32(0).ctxAddr32(0, 33, 37).ctxLoad32(0, 33, 15).store32(0)
          .ctxAddr32(0, 34, 37).ctxLoad32(0, 34, 15).store32(0).ctxAddr32(0, 35, 37).ctxLoad32(0, 35, 15).store32(0)
          .ctxAddr32(0, 36, 37).ctxLoad32(0, 36, 15).store32(0).ctxAddr32(0, 37, 37).ctxLoad32(0, 37, 15).store32(0)
          .ctxAddr32(0, 38, 37).ctxLoad32(0, 38, 15).store32(0).ctxAddr32(0, 39, 37).ctxLoad32(0, 39, 15).store32(0)
          .ctxAddr32(0, 40, 37).ctxLoad32(0, 40, 15).store32(0)
        .end()
        .lget(37).i32(1).op(OP_I32_ADD).lset(37).lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
      .end().end()
      .lget(37).lset(28).br(0)
    .end().end();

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
        .lget(39).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).lset(39)
        .lget(15).i32(0).op(OP_I32_GT_S).iff()
          .lget(15).i32(1).op(OP_I32_SUB).lset(58).ctxLoad32(0, 40, 58).lset(25)
          .i32(0).lset(41).ctxLoad32(0, 39, 15).lset(27)
          .block().loop()
            .lget(27).lget(25).op(OP_I32_LT_S).brIf(1).lget(41).lget(39).op(OP_I32_GE_S).brIf(1)
            .loadArr8(12, 27).op(OP_I32_EQZ).iff()
              .lget(12).lget(27).op(OP_I32_ADD).i32(1).store8(0).lget(41).i32(1).op(OP_I32_ADD).lset(41)
            .end()
            .lget(27).i32(1).op(OP_I32_SUB).lset(27).br(0)
          .end().end()
          .ctxAddr32(0, 42, 15).lget(41).store32(0)
        .end()
        .lget(15).lget(28).i32(1).op(OP_I32_SUB).op(OP_I32_LT_S).iff()
          .lget(15).i32(1).op(OP_I32_ADD).lset(58).ctxLoad32(0, 39, 58).lset(26)
          .ctxLoad32(0, 36, 58).ctxLoad32(0, 38, 58).op(OP_I32_SUB).ltee(40)
          .i32(0).op(OP_I32_GT_S).iff(I32).lget(40).i32(1).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).els().i32(0).end().lset(40)
          .i32(0).lset(42).ctxLoad32(0, 40, 15).lset(27)
          .block().loop()
            .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
            .loadArr8(12, 27).op(OP_I32_EQZ).iff().lget(42).i32(1).op(OP_I32_ADD).lset(42).end()
            .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
          .end().end()
          .lget(39).lset(38)
          .lget(40).i32(0).op(OP_I32_GT_S).iff()
            .lget(42).lget(39).lget(40).op(OP_I32_ADD).op(OP_I32_LT_S).iff()
              .lget(42).lget(39).op(OP_I32_MUL).lget(39).lget(40).op(OP_I32_ADD).op(OP_I32_DIV_S).ltee(58)
              .lget(38).op(OP_I32_LT_S).iff().lget(58).lset(38).end()
            .end()
          .end()
          .i32(0).lset(41).ctxLoad32(0, 40, 15).lset(27)
          .block().loop()
            .lget(27).lget(26).op(OP_I32_GT_S).brIf(1).lget(41).lget(38).op(OP_I32_GE_S).brIf(1)
            .loadArr8(12, 27).op(OP_I32_EQZ).iff()
              .lget(12).lget(27).op(OP_I32_ADD).i32(1).store8(0).lget(41).i32(1).op(OP_I32_ADD).lset(41)
            .end()
            .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
          .end().end()
          .ctxAddr32(0, 43, 15).lget(41).store32(0)
        .end()
      .end()
      .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
    .end().end();

    // Step 7: Pair wide non-LIS unique lines
    c.lget(19).i32(0).op(OP_I32_GT_S).iff()
      .lget(13).i32(1).op(OP_I32_ADD).lset(41)
      .ctxAddr32(0, 47, 41).lget(41).store32(0).lget(13).lset(27)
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
        .lget(25).lget(26).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_U).lset(24)
        .lget(24).lset(27)
        .block().loop()
          .lget(27).lget(13).op(OP_I32_GT_S).brIf(1).loadArr8(12, 27).op(OP_I32_EQZ).brIf(1)
          .ctxLoad32(0, 47, 27).lset(27).br(0)
        .end().end()
        .lget(24).lset(58)
        .block().loop()
          .lget(58).lget(27).op(OP_I32_GE_S).brIf(1)
          .ctxLoad32(0, 47, 58).lset(41).ctxAddr32(0, 47, 58).lget(27).store32(0).lget(41).lset(58).br(0)
        .end().end()
        .lget(27).lget(26).op(OP_I32_GT_S).iff()
          .lget(25).lset(27)
          .block().loop()
            .lget(27).lget(13).op(OP_I32_GT_S).brIf(1).loadArr8(12, 27).op(OP_I32_EQZ).brIf(1)
            .ctxLoad32(0, 47, 27).lset(27).br(0)
          .end().end()
          .lget(25).lset(58)
          .block().loop()
            .lget(58).lget(27).op(OP_I32_GE_S).brIf(1)
            .ctxLoad32(0, 47, 58).lset(41).ctxAddr32(0, 47, 58).lget(27).store32(0).lget(41).lset(58).br(0)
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

    // Step 8: Verify exact gW[t] & globalSlack
    c.i32(0).lset(44).i32(0).lset(15);
    c.block().loop()
      .lget(15).lget(28).op(OP_I32_GE_S).brIf(1)
      .ctxLoad32(0, 37, 15).lset(34)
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
                .lget(12).lget(27).op(OP_I32_ADD).i32(1).store8(0).lget(41).i32(1).op(OP_I32_ADD).lset(41)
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
                .lget(12).lget(27).op(OP_I32_ADD).i32(1).store8(0).lget(41).i32(1).op(OP_I32_ADD).lset(41)
              .end()
              .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
            .end().end()
            .ctxAddr32(0, 43, 15).lget(41).store32(0)
          .end()
        .end()
      .end()
      .ctxLoad32(0, 36, 15).lset(33)
      .lget(15).op(OP_I32_EQZ).iff(I32).lget(33).els().lget(34).ctxLoad32(0, 42, 15).i32(1).op(OP_I32_SHL).op(OP_I32_ADD).end().lset(39)
      .lget(15).lget(28).i32(1).op(OP_I32_SUB).op(OP_I32_EQ).iff(I32).lget(33).els().lget(34).ctxLoad32(0, 43, 15).i32(1).op(OP_I32_SHL).op(OP_I32_ADD).end().lset(40)
      .lget(33).lset(35)
      .lget(39).lget(35).op(OP_I32_LT_S).iff().lget(39).lset(35).end()
      .lget(40).lget(35).op(OP_I32_LT_S).iff().lget(40).lset(35).end()
      .ctxAddr32(0, 41, 15).lget(35).store32(0)
      .lget(44).lget(35).op(OP_I32_ADD).lset(44)
      .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
    .end().end();

    c.lget(43).lget(44).op(OP_I32_SUB).i32(1).op(OP_I32_SHR_S).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_ADD).lset(45);
    c.i32(0).lset(46);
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
            .lget(41).i32(1).op(OP_I32_SHR_S).lset(42).i32(0).lset(38).lget(25).lset(27)
            .block().loop()
              .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
              .loadArr8(12, 27).op(OP_I32_EQZ).iff()
                .lget(38).lget(42).op(OP_I32_EQ).iff()
                  .ctxAddr32(0, 48, 46).loadArr32(10, 27).store32(0)
                  .ctxAddr32(0, 49, 46).loadArr32(11, 27).store32(0)
                  .ctxAddr32(0, 50, 46).lget(15).store32(0)
                  .lget(46).i32(1).op(OP_I32_ADD).lset(46).br(3)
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

    c.lget(46).op(OP_I32_EQZ).iff().lget(0).lget(43).store32(51 << 2).i32(-3).ret().end();

    // Level-2 local-slack refinement & solveLeafWasm
    c.i32(0).lset(47).i32(0).lset(48).i32(0).lset(49).i32(0).lset(50);
    c.block().loop()
      .lget(50).lget(46).op(OP_I32_GT_S).brIf(1)
      .lget(50).lget(46).op(OP_I32_LT_S).iff()
        .ctxLoad32(0, 48, 50).lset(51).ctxLoad32(0, 49, 50).lset(52).ctxLoad32(0, 50, 50).lset(53)
      .els()
        .lget(2).lset(51).lget(4).lset(52).lget(28).i32(1).op(OP_I32_SUB).lset(53)
      .end()
      .block()
        .lget(53).lget(49).op(OP_I32_LE_S).brIf(0)
        .lget(51).lget(47).op(OP_I32_SUB).lget(52).lget(48).op(OP_I32_SUB).op(OP_I32_ADD).i32(12).op(OP_I32_LE_S).brIf(0)
        .i32(0).lset(54).lget(49).lset(15)
        .block().loop()
          .lget(15).lget(53).op(OP_I32_GT_S).brIf(1)
          .lget(54).ctxLoad32(0, 36, 15).ctxLoad32(0, 41, 15).op(OP_I32_SUB).op(OP_I32_ADD).lset(54)
          .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
        .end().end()
        .lget(54).i32(1).op(OP_I32_SHR_S).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_ADD).ltee(55)
        .lget(45).op(OP_I32_GE_S).brIf(0)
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
              .lget(41).i32(1).op(OP_I32_SHR_S).lset(42).i32(0).lset(38).lget(25).lset(27)
              .block().loop()
                .lget(27).lget(26).op(OP_I32_GT_S).brIf(1)
                .loadArr8(12, 27).op(OP_I32_EQZ).iff()
                  .lget(38).lget(42).op(OP_I32_EQ).iff()
                    .loadArr32(10, 27).lset(29).loadArr32(11, 27).lset(30)
                    .lget(0).lget(56).lget(29).lget(56).op(OP_I32_SUB).lget(57).lget(30).lget(57).op(OP_I32_SUB).call(10)
                    .i32(0).op(OP_I32_LT_S).iff().i32(-4).ret().end()
                    .lget(29).i32(1).op(OP_I32_ADD).lset(56).lget(30).i32(1).op(OP_I32_ADD).lset(57).br(3)
                  .end()
                  .lget(38).i32(1).op(OP_I32_ADD).lset(38)
                .end()
                .lget(27).i32(1).op(OP_I32_ADD).lset(27).br(0)
              .end().end()
            .end()
          .end()
          .lget(15).i32(1).op(OP_I32_ADD).lset(15).br(0)
        .end().end()
        .lget(0).lget(56).lget(51).lget(56).op(OP_I32_SUB).lget(57).lget(52).lget(57).op(OP_I32_SUB).call(10)
        .i32(0).op(OP_I32_LT_S).iff().i32(-4).ret().end()
        .lget(51).i32(1).op(OP_I32_ADD).lset(47).lget(52).i32(1).op(OP_I32_ADD).lset(48)
        .lget(53).i32(1).op(OP_I32_ADD).lset(49).lget(50).i32(1).op(OP_I32_ADD).lset(50).br(1)
      .end()
      .lget(0).lget(47).lget(51).lget(47).op(OP_I32_SUB).lget(48).lget(52).lget(48).op(OP_I32_SUB).call(10)
      .i32(0).op(OP_I32_LT_S).iff().i32(-4).ret().end()
      .lget(51).i32(1).op(OP_I32_ADD).lset(47).lget(52).i32(1).op(OP_I32_ADD).lset(48)
      .lget(53).i32(1).op(OP_I32_ADD).lset(49).lget(50).i32(1).op(OP_I32_ADD).lset(50).br(0)
    .end().end();

    c.ctxLoad(0, 31);
  });
}

function emitSection(out, id, fn) {
  const s = scratchSecBuf;
  s.p = 0;
  fn(s);
  out.b(id).uleb(s.p).bytes(s.u, s.p);
}

function buildWasmBinary() {
  const out = new Buf(16384);
  out.b4(0x00, 0x61, 0x73, 0x6d).b4(0x01, 0x00, 0x00, 0x00);

  // Type section
  const types = [
    [3, 1],  // 0: eqBytes, scanLines
    [5, 1],  // 1: scanJsonRawSimd
    [14, 1], // 2: internMiddle
    [10, 1], // 3: patienceLis
    [7, 1],  // 4: smallEditDist
    [13, 1], // 5: myersChunk
    [2, 1],  // 6: writeUint
    [16, 1], // 7: formatPatch
    [5, 0],  // 8: pushChangeWasm
    [1, 1],  // 9: solveCertifiedWasm
  ];
  emitSection(out, 1, (s) => {
    s.uleb(types.length);
    for (let i = 0; i < types.length; i++) {
      const [np, nr] = types[i];
      s.b(0x60).uleb(np);
      for (let j = 0; j < np; j++) s.b(I32);
      s.uleb(nr);
      if (nr) s.b(I32);
    }
  });

  // Import memory: initial 400 pages = 25 MiB (zero-copy raw-JSON fits max 40k-line sets with zero grow)
  emitSection(out, 2, (s) => {
    s.b(1).str('env').str('mem').b2(0x02, 0x00).uleb(400);
  });

  // Function section
  const funcTypes = [0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 1, 9];
  emitSection(out, 3, (s) => {
    s.uleb(funcTypes.length);
    for (let i = 0; i < funcTypes.length; i++) s.b(funcTypes[i]);
  });

  // Export section
  const exports = [
    ['eqBytes', 0],
    ['scanLines', 1],
    ['scanJsonRawSimd', 2],
    ['internMiddle', 3],
    ['formatPatch', 8],
    ['solveCertifiedWasm', 11],
  ];
  emitSection(out, 7, (s) => {
    s.uleb(exports.length);
    for (let i = 0; i < exports.length; i++) {
      s.str(exports[i][0]).b2(0x00, exports[i][1]);
    }
  });

  // Code section
  emitSection(out, 10, (s) => {
    s.uleb(12);
    buildEqBytes(s);
    buildScanLines(s);
    buildScanJsonRawSimd(s);
    buildInternMiddle(s);
    buildPatienceLis(s);
    buildSmallEditDist(s);
    buildMyersChunk(s);
    buildWriteUint(s);
    buildFormatPatch(s);
    buildPushChangeWasm(s);
    buildSolveLeafWasm(s);
    buildSolveCertifiedWasm(s);
  });

  return out.u.subarray(0, out.p);
}

let cached = null;

export function getWasmCore() {
  if (cached !== null) return cached;
  const memory = new WebAssembly.Memory({ initial: 400 });
  const mod = new WebAssembly.Module(buildWasmBinary());
  const inst = new WebAssembly.Instance(mod, { env: { mem: memory } });
  cached = { memory, exports: inst.exports };
  return cached;
}
