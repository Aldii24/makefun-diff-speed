// Zero-dependency inline WebAssembly bytecode generator for makefun-diff.
// Emits a compact WebAssembly module with 64-bit SWAR line scanning, i64-accelerated
// open-addressing line interning, Patience LIS, exact Myers diff kernels, and
// memory.copy patch formatting directly in shared linear memory.

const I32 = 0x7f;
const I64 = 0x7e;
const VOID = 0x40;

// WebAssembly opcodes
const OP_BLOCK = 0x02;
const OP_LOOP = 0x03;
const OP_IF = 0x04;
const OP_ELSE = 0x05;
const OP_END = 0x0b;
const OP_BR = 0x0c;
const OP_BR_IF = 0x0d;
const OP_RETURN = 0x0f;
const OP_CALL = 0x10;
const OP_DROP = 0x1a;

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
const OP_I32_LT_U = 0x49;
const OP_I32_GT_S = 0x4a;
const OP_I32_LE_S = 0x4c;
const OP_I32_GE_S = 0x4e;
const OP_I32_GE_U = 0x4f;

const OP_I64_EQZ = 0x50;
const OP_I64_NE = 0x52;

const OP_I32_ADD = 0x6a;
const OP_I32_SUB = 0x6b;
const OP_I32_MUL = 0x6c;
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
    if ((x === 0 && (b & 0x40) === 0) || (x === -1 && (b & 0x40) !== 0)) {
      more = false;
    } else {
      b |= 0x80;
    }
    out.push(b);
  }
}

function sleb64(out, v) {
  let x = BigInt(v);
  let more = true;
  while (more) {
    let b = Number(x & 0x7fn);
    x >>= 7n;
    if ((x === 0n && (b & 0x40) === 0) || (x === -1n && (b & 0x40) !== 0)) {
      more = false;
    } else {
      b |= 0x80;
    }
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
  constructor() {
    this.b = [];
  }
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
  // Helpers for array element addressing: base + (idx << 2)
  addr32(baseLocal, idxLocal) {
    return this.lget(baseLocal).lget(idxLocal).i32(2).op(OP_I32_SHL).op(OP_I32_ADD);
  }
  loadArr32(baseLocal, idxLocal) {
    return this.addr32(baseLocal, idxLocal).load32(0);
  }
  loadArr8(baseLocal, idxLocal) {
    return this.lget(baseLocal).lget(idxLocal).op(OP_I32_ADD).load8u(0);
  }
}

function ulebArr(v) {
  const a = [];
  uleb(a, v);
  return a;
}

function encodeFunc(locals, builder) {
  // Compress consecutive locals of the same type
  const groups = [];
  for (const t of locals) {
    if (groups.length > 0 && groups[groups.length - 1][1] === t) groups[groups.length - 1][0]++;
    else groups.push([1, t]);
  }
  const body = [];
  uleb(body, groups.length);
  for (const [cnt, t] of groups) {
    uleb(body, cnt);
    body.push(t);
  }
  for (let i = 0; i < builder.b.length; i++) body.push(builder.b[i]);
  body.push(OP_END);
  const out = [];
  uleb(out, body.length);
  for (let i = 0; i < body.length; i++) out.push(body[i]);
  return out;
}

// Function indices in module:
// 0: eqBytes(p1, p2, len) -> i32
// 1: hashSlice(base, len) -> i32
// 2: scanLines(ptr, len, pStarts) -> i32
// 3: internMiddle(ptrA, pStartsA, ptrB, pStartsB, prefix, midN, midM, htSize, pHtId, pHtHash, pIdStart, pIdEnd, pAIds, pBIds, pCntA, pCntB, pFirstPosA) -> i32
// 4: patienceLis(pAIds, n, pFlags, pPosB, pTailsVal, pTailsIdx, pMatchA, pMatchB, pPrevMatch, pOutMc) -> i32
// 5: smallEditDist(pA, pB, x0, x1, y0, y1, pV) -> i32
// 6: myersChunk(pA, pB, baseA, n, baseB, m, pVP, pVC, pTrace, pOff, pOpKind, pOpX, pOpY) -> i32
// 7: writeUint(dst, val) -> i32 (returns new dst)
// 8: formatPatch(ptrA, pStartsA, n, ptrB, pStartsB, m, pChO, pChP, pChDels, pChIns, numChanges, pOut, pScratch) -> i32

function buildEqBytes() {
  // params: 0=p1, 1=p2, 2=len
  // locals: 3=lim (i32)
  const c = new CodeBuilder();
  // Compare 8 bytes at a time via i64.load (unaligned safe on x86_64/arm64 WASM)
  c.block().loop()
    .lget(2).i32(8).op(OP_I32_LT_S).brIf(1)
    .lget(0).load64(0).lget(1).load64(0).op(OP_I64_NE)
    .iff().i32(0).ret().end()
    .lget(0).i32(8).op(OP_I32_ADD).lset(0)
    .lget(1).i32(8).op(OP_I32_ADD).lset(1)
    .lget(2).i32(8).op(OP_I32_SUB).lset(2)
    .br(0)
  .end().end();
  // Compare remaining 4 bytes if len >= 4
  c.lget(2).i32(4).op(OP_I32_GE_S).iff()
    .lget(0).load32(0).lget(1).load32(0).op(OP_I32_NE)
    .iff().i32(0).ret().end()
    .lget(0).i32(4).op(OP_I32_ADD).lset(0)
    .lget(1).i32(4).op(OP_I32_ADD).lset(1)
    .lget(2).i32(4).op(OP_I32_SUB).lset(2)
  .end();
  // Remaining 0..3 bytes
  c.block().loop()
    .lget(2).op(OP_I32_EQZ).brIf(1)
    .lget(0).load8u(0).lget(1).load8u(0).op(OP_I32_NE)
    .iff().i32(0).ret().end()
    .lget(0).i32(1).op(OP_I32_ADD).lset(0)
    .lget(1).i32(1).op(OP_I32_ADD).lset(1)
    .lget(2).i32(1).op(OP_I32_SUB).lset(2)
    .br(0)
  .end().end();
  c.i32(1);
  return encodeFunc([], c);
}

function buildHashSlice() {
  // params: 0=base, 1=len -> i32
  // locals: 2=h, 3=i, 4=mid
  const c = new CodeBuilder();
  c.i32(-2128831035).lget(1).op(OP_I32_XOR).lset(2);
  c.lget(1).i32(4).op(OP_I32_GE_S).iff()
    // w0 = load32(base)
    .lget(2).lget(0).load32(0).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).lset(2)
    // w1 = load32(base + len - 4)
    .lget(2).lget(0).lget(1).op(OP_I32_ADD).i32(4).op(OP_I32_SUB).load32(0).op(OP_I32_XOR).i32(-1028477387).op(OP_I32_MUL).lset(2)
    // if len >= 8: also mix middle 4 bytes
    .lget(1).i32(8).op(OP_I32_GE_S).iff()
      .lget(0).lget(1).i32(1).op(OP_I32_SHR_U).op(OP_I32_ADD).i32(2).op(OP_I32_SUB).lset(4)
      .lget(2).lget(4).load32(0).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).lset(2)
    .end()
    // if len >= 16: mix q1 and q3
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
  // Final avalanche mix
  c.lget(2).lget(2).i32(16).op(OP_I32_SHR_U).op(OP_I32_XOR).i32(-2048144789).op(OP_I32_MUL).ltee(2)
   .lget(2).i32(13).op(OP_I32_SHR_U).op(OP_I32_XOR);
  return encodeFunc([I32, I32, I32], c);
}

function buildScanLines() {
  // params: 0=ptr, 1=len, 2=pStarts -> count (writes starts[0..count], where starts[count]=len)
  // locals: 3=pos, 4=count, 5=lim8, 6=word(i64), 7=mask(i64), 8=off
  const c = new CodeBuilder();
  c.lget(1).op(OP_I32_EQZ).iff().lget(2).i32(0).store32(0).i32(0).ret().end();
  // starts[0] = 0; count = 0; pos = 0;
  c.lget(2).i32(0).store32(0);
  c.i32(0).lset(3).i32(0).lset(4);
  c.lget(1).i32(8).op(OP_I32_SUB).lset(5); // lim8 = len - 8

  // 64-bit SWAR scan for 0x0A ('\n')
  const NL_BROADCAST = 0x0a0a0a0a0a0a0a0an;
  const LO_BITS = 0x0101010101010101n;
  const HI_BITS = -0x7f7f7f7f7f7f7f80n; // 0x8080808080808080n as signed i64

  c.block().loop()
    .lget(3).lget(5).op(OP_I32_GT_S).brIf(1)
    // word = load64(ptr + pos) ^ 0x0a0a...
    .lget(0).lget(3).op(OP_I32_ADD).load64(0).i64(NL_BROADCAST).op(OP_I64_XOR).ltee(6)
    // mask = (word - 0x0101...) & (~word) & 0x8080...
    .i64(LO_BITS).op(OP_I64_SUB)
    .lget(6).i64(-1n).op(OP_I64_XOR).op(OP_I64_AND)
    .i64(HI_BITS).op(OP_I64_AND)
    .ltee(7)
    .op(OP_I64_EQZ)
    .iff()
      // No '\n' in these 8 bytes
      .lget(3).i32(8).op(OP_I32_ADD).lset(3)
      .br(1)
    .end()
    // Extract all '\n' positions in this 8-byte word via ctz
    .block().loop()
      .lget(7).op(OP_I64_EQZ).brIf(1)
      // off = (i32.wrap_i64(ctz(mask)) >> 3)
      .lget(7).op(OP_I64_CTZ).op(OP_I32_WRAP_I64).i32(3).op(OP_I32_SHR_U).lset(8)
      // count++; starts[count] = pos + off + 1
      .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
      .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
      .lget(3).lget(8).op(OP_I32_ADD).i32(1).op(OP_I32_ADD)
      .store32(0)
      // clear lowest set bit: mask &= mask - 1
      .lget(7).lget(7).i64(1n).op(OP_I64_SUB).op(OP_I64_AND).lset(7)
      .br(0)
    .end().end()
    .lget(3).i32(8).op(OP_I32_ADD).lset(3)
    .br(0)
  .end().end();

  // Tail byte-by-byte for remaining < 8 bytes
  c.block().loop()
    .lget(3).lget(1).op(OP_I32_GE_S).brIf(1)
    .lget(0).lget(3).op(OP_I32_ADD).load8u(0).i32(10).op(OP_I32_EQ).iff()
      .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
      .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
      .lget(3).i32(1).op(OP_I32_ADD)
      .store32(0)
    .end()
    .lget(3).i32(1).op(OP_I32_ADD).lset(3)
    .br(0)
  .end().end();

  // If last line did not end with '\n' (starts[count] < len), add bare final line
  c.loadArr32(2, 4).lget(1).op(OP_I32_LT_S).iff()
    .lget(4).i32(1).op(OP_I32_ADD).ltee(4)
    .i32(2).op(OP_I32_SHL).lget(2).op(OP_I32_ADD)
    .lget(1).store32(0)
  .end();

  c.lget(4);
  return encodeFunc([I32, I32, I32, I64, I64, I32], c);
}

function buildInternMiddle() {
  // params:
  // 0=ptrA, 1=pStartsA, 2=ptrB, 3=pStartsB, 4=prefix, 5=midN, 6=midM, 7=htSize
  // 8=pHtId, 9=pHtHash, 10=pIdStart, 11=pIdEnd, 12=pAIds, 13=pBIds, 14=pCntA, 15=pCntB, 16=pFirstPosA
  // returns: nextId
  // locals: 17=mask, 18=nextId, 19=i, 20=s, 21=e, 22=len, 23=h, 24=slot, 25=id, 26=cand, 27=cs, 28=hintA, 29=as, 30=ae, 31=idx
  const c = new CodeBuilder();
  c.lget(7).i32(1).op(OP_I32_SUB).lset(17); // mask = htSize - 1
  // zero htId[0..htSize)
  c.lget(8).i32(0).lget(7).i32(2).op(OP_I32_SHL).memFill();
  c.i32(1).lset(18); // nextId = 1

  // Pass 1: intern A[prefix .. prefix + midN)
  c.i32(0).lset(19);
  c.block().loop()
    .lget(19).lget(5).op(OP_I32_GE_S).brIf(1)
    .lget(4).lget(19).op(OP_I32_ADD).ltee(31)
    .i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(27)
    .load32(0).lset(20) // s = startsA[prefix+i]
    .lget(27).load32(4).lset(21) // e = startsA[prefix+i+1]
    .lget(21).lget(20).op(OP_I32_SUB).lset(22) // len = e - s
    .lget(0).lget(20).op(OP_I32_ADD).lget(22).call(1).lset(23) // h = hashSlice(ptrA + s, len)
    .lget(23).lget(17).op(OP_I32_AND).lset(24) // slot = h & mask
    .block().loop()
      .loadArr32(8, 24).ltee(26) // cand = htId[slot]
      .op(OP_I32_EQZ).iff()
        // New ID
        .lget(18).lset(25)
        .lget(18).i32(1).op(OP_I32_ADD).lset(18)
        .addr32(8, 24).lget(25).store32(0) // htId[slot] = id
        .addr32(9, 24).lget(23).store32(0) // htHash[slot] = h
        .addr32(10, 25).lget(20).store32(0) // idStart[id] = s
        .addr32(11, 25).lget(21).store32(0) // idEnd[id] = e
        .addr32(14, 25).i32(0).store32(0) // cntA[id] = 0
        .addr32(16, 25).lget(19).store32(0) // firstPosA[id] = i
        .br(2)
      .end()
      .loadArr32(9, 24).lget(23).op(OP_I32_EQ).iff()
        .loadArr32(10, 26).lset(27) // cs = idStart[cand]
        .loadArr32(11, 26).lget(27).op(OP_I32_SUB).lget(22).op(OP_I32_EQ).iff()
          .lget(0).lget(20).op(OP_I32_ADD)
          .lget(0).lget(27).op(OP_I32_ADD)
          .lget(22).call(0).iff()
            .lget(26).lset(25)
            .br(4)
          .end()
        .end()
      .end()
      .lget(24).i32(1).op(OP_I32_ADD).lget(17).op(OP_I32_AND).lset(24)
      .br(0)
    .end().end()
    // aIds[i] = id; cntA[id]++
    .addr32(12, 19).lget(25).store32(0)
    .addr32(14, 25).loadArr32(14, 25).i32(1).op(OP_I32_ADD).store32(0)
    .lget(19).i32(1).op(OP_I32_ADD).lset(19)
    .br(0)
  .end().end();

  // Zero cntB[0..nextId]
  c.lget(15).i32(0).lget(18).i32(1).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).memFill();

  // Pass 2: intern B[prefix .. prefix + midM) with hintA run-skipping
  c.i32(0).lset(28); // hintA = 0
  c.i32(0).lset(19); // j = 0
  c.block().loop()
    .lget(19).lget(6).op(OP_I32_GE_S).brIf(1)
    .lget(4).lget(19).op(OP_I32_ADD)
    .i32(2).op(OP_I32_SHL).lget(3).op(OP_I32_ADD).ltee(27)
    .load32(0).lset(20) // s
    .lget(27).load32(4).lset(21) // e
    .lget(21).lget(20).op(OP_I32_SUB).lset(22) // len

    // Check hintA fast path
    .block()
      .lget(28).lget(5).op(OP_I32_GE_S).brIf(0)
      .lget(4).lget(28).op(OP_I32_ADD).i32(2).op(OP_I32_SHL).lget(1).op(OP_I32_ADD).ltee(27)
      .load32(0).lset(29) // as
      .lget(27).load32(4).lset(30) // ae
      .lget(30).lget(29).op(OP_I32_SUB).lget(22).op(OP_I32_EQ).iff()
        .lget(2).lget(20).op(OP_I32_ADD).lget(0).lget(29).op(OP_I32_ADD).lget(22).call(0).iff()
          // Match at hintA!
          .loadArr32(12, 28).lset(25)
          .addr32(13, 19).lget(25).store32(0)
          .addr32(15, 25).loadArr32(15, 25).i32(1).op(OP_I32_ADD).store32(0)
          .lget(28).i32(1).op(OP_I32_ADD).lset(28)
          .lget(19).i32(1).op(OP_I32_ADD).lset(19)
          .br(3) // continue outer j loop
        .end()
      .end()
      // Check hintA + 1 (1-line deletion)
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

    // Hash lookup in htId
    .lget(2).lget(20).op(OP_I32_ADD).lget(22).call(1).lset(23)
    .lget(23).lget(17).op(OP_I32_AND).lset(24)
    .i32(-2).lset(25)
    .block().loop()
      .loadArr32(8, 24).ltee(26)
      .op(OP_I32_EQZ).brIf(1)
      .loadArr32(9, 24).lget(23).op(OP_I32_EQ).iff()
        .loadArr32(10, 26).lset(27)
        .loadArr32(11, 26).lget(27).op(OP_I32_SUB).lget(22).op(OP_I32_EQ).iff()
          .lget(2).lget(20).op(OP_I32_ADD).lget(0).lget(27).op(OP_I32_ADD).lget(22).call(0).iff()
            .lget(26).lset(25)
            .br(4)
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

  // Pass 3: mark unmatched lines in A (cntB[id] == 0) as -1
  c.i32(0).lset(19);
  c.block().loop()
    .lget(19).lget(5).op(OP_I32_GE_S).brIf(1)
    .loadArr32(12, 19).lset(25)
    .loadArr32(15, 25).op(OP_I32_EQZ).iff()
      .addr32(12, 19).i32(-1).store32(0)
    .end()
    .lget(19).i32(1).op(OP_I32_ADD).lset(19)
    .br(0)
  .end().end();

  c.lget(18);
  return encodeFunc(new Array(15).fill(I32), c);
}

function buildPatienceLis() {
  // params: 0=pAIds, 1=n, 2=pFlags, 3=pPosB, 4=pTailsVal, 5=pTailsIdx, 6=pMatchA, 7=pMatchB, 8=pPrevMatch, 9=pOutMc -> lis
  // locals: 10=i, 11=id, 12=jb, 13=lo, 14=hi, 15=mid, 16=mc, 17=lis
  const c = new CodeBuilder();
  c.i32(0).lset(16).i32(0).lset(17).i32(0).lset(10);
  c.block().loop()
    .lget(10).lget(1).op(OP_I32_GE_S).brIf(1)
    .loadArr32(0, 10).ltee(11)
    .i32(0).op(OP_I32_GT_S).iff()
      .loadArr8(2, 11).i32(1).op(OP_I32_AND).iff()
        .loadArr32(3, 11).i32(1).op(OP_I32_SUB).lset(12) // jb = posB[id] - 1
        // Fast path: append to end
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
        // matchA[mc] = i; matchB[mc] = jb; prevMatch[mc] = lo > 0 ? tailsIdx[lo-1] : -1
        .addr32(6, 16).lget(10).store32(0)
        .addr32(7, 16).lget(12).store32(0)
        .addr32(8, 16)
          .lget(13).i32(0).op(OP_I32_GT_S).iff(I32)
            .lget(13).i32(1).op(OP_I32_SUB).lset(15).loadArr32(5, 15)
          .els()
            .i32(-1)
          .end()
        .store32(0)
        .addr32(4, 13).lget(12).store32(0)
        .addr32(5, 13).lget(16).store32(0)
        .lget(13).lget(17).op(OP_I32_EQ).iff()
          .lget(17).i32(1).op(OP_I32_ADD).lset(17)
        .end()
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
  // params: 0=pA, 1=pB, 2=x0, 3=x1, 4=y0, 5=y1, 6=pV -> d
  // locals: 7=gn, 8=gm, 9=gMax, 10=off, 11=d, 12=k, 13=px, 14=py, 15=idx, 16=val
  const c = new CodeBuilder();
  // Trim common prefix
  c.block().loop()
    .lget(2).lget(3).op(OP_I32_GE_S).brIf(1)
    .lget(4).lget(5).op(OP_I32_GE_S).brIf(1)
    .loadArr32(0, 2).loadArr32(1, 4).op(OP_I32_NE).brIf(1)
    .lget(2).i32(1).op(OP_I32_ADD).lset(2)
    .lget(4).i32(1).op(OP_I32_ADD).lset(4)
    .br(0)
  .end().end();
  // Trim common suffix
  c.block().loop()
    .lget(3).lget(2).op(OP_I32_LE_S).brIf(1)
    .lget(5).lget(4).op(OP_I32_LE_S).brIf(1)
    .lget(3).i32(1).op(OP_I32_SUB).lset(13)
    .lget(5).i32(1).op(OP_I32_SUB).lset(14)
    .loadArr32(0, 13).loadArr32(1, 14).op(OP_I32_NE).brIf(1)
    .lget(13).lset(3).lget(14).lset(5)
    .br(0)
  .end().end();

  c.lget(3).lget(2).op(OP_I32_SUB).lset(7); // gn
  c.lget(5).lget(4).op(OP_I32_SUB).lset(8); // gm
  c.lget(7).op(OP_I32_EQZ).iff().lget(8).ret().end();
  c.lget(8).op(OP_I32_EQZ).iff().lget(7).ret().end();

  // gn == 1 fast path
  c.lget(7).i32(1).op(OP_I32_EQ).iff()
    .loadArr32(0, 2).ltee(16)
    .i32(0).op(OP_I32_GE_S).iff()
      .lget(4).lset(14)
      .block().loop()
        .lget(14).lget(5).op(OP_I32_GE_S).brIf(1)
        .loadArr32(1, 14).lget(16).op(OP_I32_EQ).iff()
          .lget(8).i32(1).op(OP_I32_SUB).ret()
        .end()
        .lget(14).i32(1).op(OP_I32_ADD).lset(14)
        .br(0)
      .end().end()
    .end()
    .lget(8).i32(1).op(OP_I32_ADD).ret()
  .end();

  // gm == 1 fast path
  c.lget(8).i32(1).op(OP_I32_EQ).iff()
    .loadArr32(1, 4).ltee(16)
    .i32(0).op(OP_I32_GE_S).iff()
      .lget(2).lset(13)
      .block().loop()
        .lget(13).lget(3).op(OP_I32_GE_S).brIf(1)
        .loadArr32(0, 13).lget(16).op(OP_I32_EQ).iff()
          .lget(7).i32(1).op(OP_I32_SUB).ret()
        .end()
        .lget(13).i32(1).op(OP_I32_ADD).lset(13)
        .br(0)
      .end().end()
    .end()
    .lget(7).i32(1).op(OP_I32_ADD).ret()
  .end();

  c.lget(7).lget(8).op(OP_I32_ADD).lset(9); // gMax
  c.lget(9).i32(1).op(OP_I32_ADD).lset(10); // off
  // V[off] = 0 (already trimmed prefix)
  c.addr32(6, 10).i32(0).store32(0);

  c.i32(1).lset(11); // d = 1
  c.block().loop()
    .lget(11).lget(9).op(OP_I32_GT_S).brIf(1)
    .i32(0).lget(11).op(OP_I32_SUB).lset(12) // k = -d
    .block().loop()
      .lget(12).lget(11).op(OP_I32_GT_S).brIf(1)
      .lget(10).lget(12).op(OP_I32_ADD).lset(15) // idx = off + k
      // if (k == -d || (k != d && V[idx-1] < V[idx+1])) px = V[idx+1]; else px = V[idx-1] + 1;
      .lget(12).i32(0).lget(11).op(OP_I32_SUB).op(OP_I32_EQ).iff()
        .lget(15).i32(1).op(OP_I32_ADD).lset(16).loadArr32(6, 16).lset(13)
      .els()
        .lget(12).lget(11).op(OP_I32_NE).iff()
          .lget(15).i32(1).op(OP_I32_SUB).lset(16).loadArr32(6, 16)
          .lget(15).i32(1).op(OP_I32_ADD).lset(16).loadArr32(6, 16)
          .op(OP_I32_LT_S).iff()
            .loadArr32(6, 16).lset(13)
          .els()
            .lget(15).i32(1).op(OP_I32_SUB).lset(16).loadArr32(6, 16).i32(1).op(OP_I32_ADD).lset(13)
          .end()
        .els()
          .lget(15).i32(1).op(OP_I32_SUB).lset(16).loadArr32(6, 16).i32(1).op(OP_I32_ADD).lset(13)
        .end()
      .end()
      .lget(13).lget(12).op(OP_I32_SUB).lset(14) // py = px - k
      // snake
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
      .lget(13).lget(7).op(OP_I32_GE_S).iff()
        .lget(14).lget(8).op(OP_I32_GE_S).iff()
          .lget(11).ret()
        .end()
      .end()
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
  // Exact forward Myers with makefun-diff tie-breaking (deletion >= insertion, bounds checked)
  // params: 0=pA, 1=pB, 2=baseA, 3=n, 4=baseB, 5=m, 6=pVP, 7=pVC, 8=pTrace, 9=pOff, 10=pOpKind, 11=pOpX, 12=pOpY
  // returns: finalD (fills opKind[0..finalD), opX[0..finalD), opY[0..finalD) in global coords!)
  // NOTE: Caller guarantees prefix trimmed, n >= 2, m >= 2, and scratch buffers large enough!
  // locals:
  // 13=maxEdit, 14=offset, 15=traceLen, 16=d, 17=k, 18=idx, 19=remX, 20=addX,
  // 21=byDel, 22=byIns, 23=x, 24=y, 25=finalD, 26=tmp, 27=pOffVal, 28=kDel, 29=kIns
  const c = new CodeBuilder();
  c.lget(3).lget(5).op(OP_I32_ADD).lset(13); // maxEdit = n + m
  c.lget(13).i32(1).op(OP_I32_ADD).lset(14); // offset = maxEdit + 1
  c.addr32(6, 14).i32(0).store32(0); // vp[offset] = 0
  c.lget(9).i32(0).store32(0); // traceOff[0] = 0
  c.lget(8).i32(0).store32(0); // traceBuf[0] = 0
  c.i32(1).lset(15); // traceLen = 1
  c.i32(-1).lset(25); // finalD = -1

  c.i32(1).lset(16); // d = 1
  c.block().loop()
    .lget(16).lget(13).op(OP_I32_GT_S).brIf(1)
    .addr32(9, 16).lget(15).store32(0) // traceOff[d] = traceLen
    .i32(0).lget(16).op(OP_I32_SUB).lset(17) // k = -d
    .block().loop()
      .lget(17).lget(16).op(OP_I32_GT_S).brIf(1)
      .lget(14).lget(17).op(OP_I32_ADD).lset(18) // idx = offset + k
      // remX = k > -d ? vp[idx-1] : -1
      .lget(17).i32(0).lget(16).op(OP_I32_SUB).op(OP_I32_GT_S).iff(I32)
        .lget(18).i32(1).op(OP_I32_SUB).lset(26).loadArr32(6, 26)
      .els().i32(-1).end().lset(19)
      // addX = k < d ? vp[idx+1] : -1
      .lget(17).lget(16).op(OP_I32_LT_S).iff(I32)
        .lget(18).i32(1).op(OP_I32_ADD).lset(26).loadArr32(6, 26)
      .els().i32(-1).end().lset(20)
      // byDel = (remX >= 0 && remX < n) ? remX + 1 : -1
      .lget(19).i32(0).op(OP_I32_GE_S).iff(I32)
        .lget(19).lget(3).op(OP_I32_LT_S).iff(I32)
          .lget(19).i32(1).op(OP_I32_ADD)
        .els().i32(-1).end()
      .els().i32(-1).end().lset(21)
      // byIns = (addX >= 0 && addX - k - 1 < m) ? addX : -1
      .lget(20).i32(0).op(OP_I32_GE_S).iff(I32)
        .lget(20).lget(17).op(OP_I32_SUB).i32(1).op(OP_I32_SUB).lget(5).op(OP_I32_LT_S).iff(I32)
          .lget(20)
        .els().i32(-1).end()
      .els().i32(-1).end().lset(22)

      // if (byDel < 0 && byIns < 0)
      .lget(21).i32(0).op(OP_I32_LT_S).iff()
        .lget(22).i32(0).op(OP_I32_LT_S).iff()
          .addr32(7, 18).i32(-1).store32(0)
          .addr32(8, 15).i32(-1).store32(0)
          .lget(15).i32(1).op(OP_I32_ADD).lset(15)
          .lget(17).i32(2).op(OP_I32_ADD).lset(17)
          .br(2)
        .end()
      .end()

      // x = byDel >= byIns ? byDel : byIns
      .lget(21).lget(22).op(OP_I32_GE_S).iff(I32).lget(21).els().lget(22).end().lset(23)
      .lget(23).lget(17).op(OP_I32_SUB).lset(24) // y = x - k

      // snake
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
          .lget(16).lset(25) // finalD = d
          .br(5) // break outer d block!
        .end()
      .end()

      .lget(17).i32(2).op(OP_I32_ADD).lset(17)
      .br(0)
    .end().end()

    // swap vp (6) and vc (7)
    .lget(6).lset(26).lget(7).lset(6).lget(26).lset(7)
    .lget(16).i32(1).op(OP_I32_ADD).lset(16)
    .br(0)
  .end().end();

  // Backtrack from d = finalD down to 1
  c.lget(3).lget(5).op(OP_I32_SUB).lset(17); // k = n - m
  c.lget(25).lset(16); // d = finalD
  c.block().loop()
    .lget(16).i32(1).op(OP_I32_LT_S).brIf(1)
    .lget(16).i32(1).op(OP_I32_SUB).lset(26) // d - 1
    .loadArr32(9, 26).lset(27) // pOffVal = traceOff[d-1]
    .lget(17).i32(1).op(OP_I32_SUB).lset(28) // kDel = k - 1
    .lget(17).i32(1).op(OP_I32_ADD).lset(29) // kIns = k + 1
    // remX = (kDel >= -(d-1) && kDel <= d-1) ? traceBuf[pOffVal + ((kDel + d - 1) >> 1)] : -1
    .lget(28).i32(0).lget(26).op(OP_I32_SUB).op(OP_I32_GE_S).iff(I32)
      .lget(28).lget(26).op(OP_I32_LE_S).iff(I32)
        .lget(27).lget(28).lget(26).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).op(OP_I32_ADD).lset(18)
        .loadArr32(8, 18)
      .els().i32(-1).end()
    .els().i32(-1).end().lset(19)
    // addX = (kIns >= -(d-1) && kIns <= d-1) ? traceBuf[pOffVal + ((kIns + d - 1) >> 1)] : -1
    .lget(29).i32(0).lget(26).op(OP_I32_SUB).op(OP_I32_GE_S).iff(I32)
      .lget(29).lget(26).op(OP_I32_LE_S).iff(I32)
        .lget(27).lget(29).lget(26).op(OP_I32_ADD).i32(1).op(OP_I32_SHR_S).op(OP_I32_ADD).lset(18)
        .loadArr32(8, 18)
      .els().i32(-1).end()
    .els().i32(-1).end().lset(20)

    .lget(19).i32(0).op(OP_I32_GE_S).iff(I32)
      .lget(19).lget(3).op(OP_I32_LT_S).iff(I32)
        .lget(19).i32(1).op(OP_I32_ADD)
      .els().i32(-1).end()
    .els().i32(-1).end().lset(21)

    .lget(20).i32(0).op(OP_I32_GE_S).iff(I32)
      .lget(20).lget(17).op(OP_I32_SUB).i32(1).op(OP_I32_SUB).lget(5).op(OP_I32_LT_S).iff(I32)
        .lget(20)
      .els().i32(-1).end()
    .els().i32(-1).end().lset(22)

    .lget(21).lget(22).op(OP_I32_GE_S).iff()
      // DELETE: opKind[d-1] = 0; opX[d-1] = baseA + remX; opY[d-1] = baseB + remX - kDel; k = kDel
      .lget(10).lget(26).op(OP_I32_ADD).i32(0).store8(0)
      .addr32(11, 26).lget(2).lget(19).op(OP_I32_ADD).store32(0)
      .addr32(12, 26).lget(4).lget(19).op(OP_I32_ADD).lget(28).op(OP_I32_SUB).store32(0)
      .lget(28).lset(17)
    .els()
      // INSERT: opKind[d-1] = 1; opX[d-1] = baseA + addX; opY[d-1] = baseB + addX - kIns; k = kIns
      .lget(10).lget(26).op(OP_I32_ADD).i32(1).store8(0)
      .addr32(11, 26).lget(2).lget(20).op(OP_I32_ADD).store32(0)
      .addr32(12, 26).lget(4).lget(20).op(OP_I32_ADD).lget(29).op(OP_I32_SUB).store32(0)
      .lget(29).lset(17)
    .end()
    .lget(26).lset(16)
    .br(0)
  .end().end();

  c.lget(25);
  return encodeFunc(new Array(17).fill(I32), c);
}

function buildWriteUint() {
  // params: 0=dst, 1=val -> newDst
  // locals: 2=start, 3=end, 4=tmp
  const c = new CodeBuilder();
  c.lget(1).op(OP_I32_EQZ).iff()
    .lget(0).i32(48).store8(0)
    .lget(0).i32(1).op(OP_I32_ADD).ret()
  .end();
  c.lget(0).lset(2).lget(0).lset(3);
  c.block().loop()
    .lget(1).op(OP_I32_EQZ).brIf(1)
    .lget(3).lget(1).i32(10).op(OP_I32_REM_U).i32(48).op(OP_I32_ADD).store8(0)
    .lget(1).i32(10).op(OP_I32_DIV_U).lset(1)
    .lget(3).i32(1).op(OP_I32_ADD).lset(3)
    .br(0)
  .end().end();
  // Reverse digits [start .. end - 1]
  c.lget(3).lset(0); // return value = end
  c.lget(3).i32(1).op(OP_I32_SUB).lset(3);
  c.block().loop()
    .lget(2).lget(3).op(OP_I32_GE_S).brIf(1)
    .lget(2).load8u(0).lset(4)
    .lget(2).lget(3).load8u(0).store8(0)
    .lget(3).lget(4).store8(0)
    .lget(2).i32(1).op(OP_I32_ADD).lset(2)
    .lget(3).i32(1).op(OP_I32_SUB).lset(3)
    .br(0)
  .end().end();
  c.lget(0);
  return encodeFunc([I32, I32, I32], c);
}

function emitAscii(c, dstLocal, str) {
  for (let i = 0; i < str.length; i++) {
    c.lget(dstLocal).i32(str.charCodeAt(i)).store8(i);
  }
  c.lget(dstLocal).i32(str.length).op(OP_I32_ADD).lset(dstLocal);
}

function emitCopyLine(c, dstLocal, opChar, ptrBaseLocal, pStartsLocal, lineIdxLocal, bareIdxLocal, sLocal, lenLocal) {
  // dst[0] = opChar; dst++
  c.lget(dstLocal).i32(opChar).store8(0);
  c.lget(dstLocal).i32(1).op(OP_I32_ADD).lset(dstLocal);
  // s = starts[idx]; len = starts[idx+1] - s
  c.addr32(pStartsLocal, lineIdxLocal).ltee(sLocal);
  c.load32(4).lget(sLocal).load32(0).ltee(sLocal).op(OP_I32_SUB).lset(lenLocal);
  // memory.copy(dst, ptrBase + s, len)
  c.lget(dstLocal).lget(ptrBaseLocal).lget(sLocal).op(OP_I32_ADD).lget(lenLocal).memCopy();
  c.lget(dstLocal).lget(lenLocal).op(OP_I32_ADD).lset(dstLocal);
  // if (idx === bareIdx) write "\n%\n"
  c.lget(lineIdxLocal).lget(bareIdxLocal).op(OP_I32_EQ).iff()
    .lget(dstLocal).i32(10).store8(0)
    .lget(dstLocal).i32(37).store8(1)
    .lget(dstLocal).i32(10).store8(2)
    .lget(dstLocal).i32(3).op(OP_I32_ADD).lset(dstLocal)
  .end();
}

function buildFormatPatch() {
  // params:
  // 0=ptrA, 1=pStartsA, 2=n, 3=ptrB, 4=pStartsB, 5=m,
  // 6=pChO, 7=pChP, 8=pChDels, 9=pChIns, 10=numChanges, 11=pOut, 12=pHunkBounds (i32[2*numChanges+2])
  // returns: outLen
  // locals:
  // 13=dst, 14=deleted, 15=inserted, 16=numHunks, 17=i, 18=o, 19=prevEnd,
  // 20=oldBare, 21=newBare, 22=hi, 23=hs, 24=he, 25=oldStart, 26=newStart,
  // 27=oldEnd, 28=newEnd, 29=at, 30=ci, 31=co, 32=cp, 33=cd, 34=cins, 35=k, 36=idx, 37=s, 38=len
  const c = new CodeBuilder();
  c.lget(11).lset(13); // dst = pOut
  c.i32(0).lset(14).i32(0).lset(15).i32(0).lset(16);

  // Pass 1: sum deleted/inserted & record hunk start/end indices in pHunkBounds[2*h], [2*h+1]
  c.i32(0).lset(17);
  c.block().loop()
    .lget(17).lget(10).op(OP_I32_GE_S).brIf(1)
    .lget(14).loadArr32(8, 17).op(OP_I32_ADD).lset(14)
    .lget(15).loadArr32(9, 17).op(OP_I32_ADD).lset(15)
    .loadArr32(6, 17).lset(18) // o
    .lget(17).op(OP_I32_EQZ).iff()
      // First hunk starts at 0
      .lget(12).i32(0).store32(0)
      .i32(1).lset(16)
    .els()
      .lget(17).i32(1).op(OP_I32_SUB).lset(36)
      .loadArr32(6, 36).loadArr32(8, 36).op(OP_I32_ADD).lset(19) // prevEnd
      .lget(18).lget(19).op(OP_I32_SUB).i32(6).op(OP_I32_GT_S).iff()
        // Close previous hunk and open new hunk
        .lget(16).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_SUB).lset(36)
        .addr32(12, 36).lget(17).store32(0) // prev end = i
        .lget(16).i32(1).op(OP_I32_SHL).lset(36)
        .addr32(12, 36).lget(17).store32(0) // new start = i
        .lget(16).i32(1).op(OP_I32_ADD).lset(16)
      .end()
    .end()
    .lget(17).i32(1).op(OP_I32_ADD).lset(17)
    .br(0)
  .end().end();
  c.lget(10).i32(0).op(OP_I32_GT_S).iff()
    .lget(16).i32(1).op(OP_I32_SHL).i32(1).op(OP_I32_SUB).lset(36)
    .addr32(12, 36).lget(10).store32(0)
  .end();

  // Write header: "makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I\n"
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
  c.lget(13).i32(10).store8(0);
  c.lget(13).i32(1).op(OP_I32_ADD).lset(13);

  // Determine bare last line indices (-1 if ends with '\n' or empty)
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

  // Emit each hunk
  c.i32(0).lset(22);
  c.block().loop()
    .lget(22).lget(16).op(OP_I32_GE_S).brIf(1)
    .lget(22).i32(1).op(OP_I32_SHL).lset(36)
    .loadArr32(12, 36).lset(23) // hs
    .lget(36).i32(1).op(OP_I32_ADD).lset(36)
    .loadArr32(12, 36).lset(24) // he
    // firstO = chO[hs], firstP = chP[hs]
    .loadArr32(6, 23).lset(31)
    .loadArr32(7, 23).lset(32)
    .lget(31).i32(3).op(OP_I32_GT_S).iff(I32).lget(31).i32(3).op(OP_I32_SUB).els().i32(0).end().lset(25) // oldStart
    .lget(32).lget(31).lget(25).op(OP_I32_SUB).op(OP_I32_SUB).lset(26) // newStart
    // lastIdx = he - 1
    .lget(24).i32(1).op(OP_I32_SUB).lset(36)
    .loadArr32(6, 36).loadArr32(8, 36).op(OP_I32_ADD).lset(33) // lastOEnd
    .loadArr32(7, 36).loadArr32(9, 36).op(OP_I32_ADD).lset(34) // lastPEnd
    // after = min(3, n - lastOEnd)
    .lget(2).lget(33).op(OP_I32_SUB).ltee(35)
    .i32(3).op(OP_I32_GT_S).iff().i32(3).lset(35).end()
    .lget(33).lget(35).op(OP_I32_ADD).lset(27) // oldEnd
    .lget(34).lget(35).op(OP_I32_ADD).lset(28) // newEnd

    // "@ (oldStart+1) (oldEnd-oldStart) (newStart+1) (newEnd-newStart)\n"
    .lget(13).i32(64).store8(0).lget(13).i32(32).store8(1).lget(13).i32(2).op(OP_I32_ADD).lset(13)
    .lget(13).lget(25).i32(1).op(OP_I32_ADD).call(7).lset(13)
    .lget(13).i32(32).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13)
    .lget(13).lget(27).lget(25).op(OP_I32_SUB).call(7).lset(13)
    .lget(13).i32(32).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13)
    .lget(13).lget(26).i32(1).op(OP_I32_ADD).call(7).lset(13)
    .lget(13).i32(32).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13)
    .lget(13).lget(28).lget(26).op(OP_I32_SUB).call(7).lset(13)
    .lget(13).i32(10).store8(0).lget(13).i32(1).op(OP_I32_ADD).lset(13)

    // Loop over changes in hunk
    .lget(25).lset(29) // at = oldStart
    .lget(23).lset(30) // ci = hs
    .block().loop()
      .lget(30).lget(24).op(OP_I32_GE_S).brIf(1)
      .loadArr32(6, 30).lset(31) // co
      .loadArr32(7, 30).lset(32) // cp
      .loadArr32(8, 30).lset(33) // cd
      .loadArr32(9, 30).lset(34) // cins
      // Kept lines before co
      .block().loop()
        .lget(29).lget(31).op(OP_I32_GE_S).brIf(1)
        .lget(29).lset(36);
        emitCopyLine(c, 13, 61, 0, 1, 36, 20, 37, 38); // '='
  c     .lget(29).i32(1).op(OP_I32_ADD).lset(29)
        .br(0)
      .end().end()
      // Deleted lines
      .i32(0).lset(35)
      .block().loop()
        .lget(35).lget(33).op(OP_I32_GE_S).brIf(1)
        .lget(31).lget(35).op(OP_I32_ADD).lset(36);
        emitCopyLine(c, 13, 45, 0, 1, 36, 20, 37, 38); // '-'
  c     .lget(35).i32(1).op(OP_I32_ADD).lset(35)
        .br(0)
      .end().end()
      // Inserted lines
      .i32(0).lset(35)
      .block().loop()
        .lget(35).lget(34).op(OP_I32_GE_S).brIf(1)
        .lget(32).lget(35).op(OP_I32_ADD).lset(36);
        emitCopyLine(c, 13, 43, 3, 4, 36, 21, 37, 38); // '+'
  c     .lget(35).i32(1).op(OP_I32_ADD).lset(35)
        .br(0)
      .end().end()
      .lget(31).lget(33).op(OP_I32_ADD).lset(29) // at = co + cd
      .lget(30).i32(1).op(OP_I32_ADD).lset(30)
      .br(0)
    .end().end()
    // Trailing kept lines [at .. oldEnd)
    .block().loop()
      .lget(29).lget(27).op(OP_I32_GE_S).brIf(1)
      .lget(29).lset(36);
      emitCopyLine(c, 13, 61, 0, 1, 36, 20, 37, 38); // '='
  c   .lget(29).i32(1).op(OP_I32_ADD).lset(29)
      .br(0)
    .end().end()
    .lget(22).i32(1).op(OP_I32_ADD).lset(22)
    .br(0)
  .end().end();

  c.lget(13).lget(11).op(OP_I32_SUB); // return dst - pOut
  return encodeFunc(new Array(26).fill(I32), c);
}

function buildWasmBinary() {
  const types = [
    [[I32, I32, I32], [I32]], // 0: eqBytes, scanLines
    [[I32, I32], [I32]], // 1: hashSlice, writeUint
    [new Array(17).fill(I32), [I32]], // 2: internMiddle
    [new Array(10).fill(I32), [I32]], // 3: patienceLis
    [new Array(7).fill(I32), [I32]], // 4: smallEditDist
    [new Array(13).fill(I32), [I32]], // 5: myersChunk, formatPatch
  ];
  const funcTypeIdx = [0, 1, 0, 2, 3, 4, 5, 1, 5];
  const exports = [
    ['eqBytes', 0],
    ['scanLines', 2],
    ['internMiddle', 3],
    ['patienceLis', 4],
    ['smallEditDist', 5],
    ['myersChunk', 6],
    ['formatPatch', 8],
  ];

  // Type section (1)
  const tSec = [];
  uleb(tSec, types.length);
  for (const [params, res] of types) {
    tSec.push(0x60);
    uleb(tSec, params.length);
    for (const p of params) tSec.push(p);
    uleb(tSec, res.length);
    for (const r of res) tSec.push(r);
  }

  // Import section (2): import env.mem (min 256 pages = 16 MiB)
  const iSec = [];
  uleb(iSec, 1);
  encodeStr(iSec, 'env');
  encodeStr(iSec, 'mem');
  iSec.push(0x02, 0x00); // memory, min-only limits
  uleb(iSec, 256);

  // Function section (3)
  const fSec = [];
  uleb(fSec, funcTypeIdx.length);
  for (const idx of funcTypeIdx) uleb(fSec, idx);

  // Export section (7)
  const eSec = [];
  uleb(eSec, exports.length);
  for (const [name, idx] of exports) {
    encodeStr(eSec, name);
    eSec.push(0x00);
    uleb(eSec, idx);
  }

  // Code section (10)
  const bodies = [
    buildEqBytes(),
    buildHashSlice(),
    buildScanLines(),
    buildInternMiddle(),
    buildPatienceLis(),
    buildSmallEditDist(),
    buildMyersChunk(),
    buildWriteUint(),
    buildFormatPatch(),
  ];
  const cSec = [];
  uleb(cSec, bodies.length);
  for (const body of bodies) {
    for (let i = 0; i < body.length; i++) cSec.push(body[i]);
  }

  const bytes = [
    0x00, 0x61, 0x73, 0x6d, // \0asm
    0x01, 0x00, 0x00, 0x00, // version 1
    ...section(1, tSec),
    ...section(2, iSec),
    ...section(3, fSec),
    ...section(7, eSec),
    ...section(10, cSec),
  ];
  return new Uint8Array(bytes);
}

let cached = null;

export function getWasmCore() {
  if (cached !== null) return cached;
  const memory = new WebAssembly.Memory({ initial: 256 });
  const mod = new WebAssembly.Module(buildWasmBinary());
  const inst = new WebAssembly.Instance(mod, { env: { mem: memory } });
  cached = { memory, exports: inst.exports };
  return cached;
}
