// High-speed exact drop-in implementation of makefun-diff 1.0.0 (V14).
// Single-module inline-assembled WebAssembly SIMD128 engine:
// - Compact macro-encoded symbolic WASM assembler (minimal parse & build CPU)
// - Bounds-free direct-pointer SIMD128 raw-JSON line scanner with 16-bit \r\n fast-path
// - SIMD128 prefix/suffix trimmer & Block-Sync interning with compact u16 IDs & L2-sized hash table
// - Lockstep-block collapsing + Pareto-frontier weighted LIS in L2-resident 576 KB scratch
// - Two-level certified slack decomposition + unique-anchor suffix trimming + exact forward Myers
// - Unified pure memory.copy raw/JSON patch formatter, with exact pure-JS fallback for UTF-16 & >65530 lines.

import { openSync, fstatSync, readSync, closeSync } from 'node:fs';

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

// ============================================================================
// Compact symbolic WebAssembly SIMD128 assembler
// ============================================================================

const I32 = 0x7f, I64 = 0x7e, V128 = 0x7b, VOID = 0x40;
const BLK = 0x02, LP = 0x03, IF = 0x04, ELSE = 0x05, END = 0x0b;
const BR = 0x0c, BR_IF = 0x0d, RET = 0x0f, CALL = 0x10;
const LGET = 0x20, LSET = 0x21, LTEE = 0x22;
const LD32 = 0x28, LD64 = 0x29, LD8U = 0x2d, LD16U = 0x2f;
const ST32 = 0x36, ST8 = 0x3a, ST16 = 0x3b;
const I32C = 0x41;
const EQZ = 0x45, EQ = 0x46, NE = 0x47, LT_S = 0x48, GT_S = 0x4a, LE_S = 0x4c, GE_S = 0x4e;
const I64_NE = 0x52;
const CTZ = 0x68, ADD = 0x6a, SUB = 0x6b, MUL = 0x6c, DIV_S = 0x6d, DIV_U = 0x6e, REM_U = 0x70;
const AND = 0x71, OR = 0x72, XOR = 0x73, SHL = 0x74, SHR_S = 0x75, SHR_U = 0x76;
const I64_XOR = 0x85, I64_SHR_U = 0x88, I32_WRAP = 0xa7;
const SIMD = 0xfd;

// Macro opcodes decoded directly into linear Uint8Array in one pass
const IC = -1;     // (v) -> i32.const sleb128(v)
const A32 = -2;    // (base, idx) -> base + (idx << 2)
const L32 = -3;    // (base, idx) -> load32(base + (idx << 2))
const A16 = -4;    // (base, idx) -> base + (idx << 1)
const L16 = -5;    // (base, idx) -> load16u(base + (idx << 1))
const L8 = -6;     // (base, idx) -> load8u(base + idx)
const CLD = -7;    // (slot) -> load32(ctx + slot*4)
const CA32 = -8;   // (slot, idx) -> CLD(slot) + (idx << 2)
const CL32 = -9;   // (slot, idx) -> load32(CA32(slot, idx))
const CST = -10;   // (slot) -> store32 at ctx + slot*4
const VSPLAT = -11;// (byte) -> v128.const splat(byte)
const MCOPY = -12; // memory.copy 0 0
const MFILL = -13; // memory.fill 0
const ASCII = -14; // (dst, strId) -> emit literal ASCII + advance dst
const HASH = -15;  // (ptr, start, len, h, tmp, i64Tmp) -> inline 64-bit hash
const EQIN = -16;  // (p1, p2, len, tmp, res) -> inline overlapping/SIMD128 eqBytes
const COPYL = -17; // (dst, ch, ptr, pStarts, li, bare, jm, sL, lenL) -> copy line
const NL = -18;    // (dst, jm) -> emit \n or \\n
const BL = -19;    // BLK, VOID, LP, VOID
const EE = -20;    // END, END
const IFV = -21;   // IF, VOID
const INC = -22;   // (l) -> l = l + 1
const DEC = -23;   // (l) -> l = l - 1
const S32 = -24;   // ST32, 0, 0
const S16 = -25;   // ST16, 0, 0
const S8 = -26;    // ST8, 0, 0
const Z0 = -27;    // (l) -> l = 0

const ASCII_TBL = ['makefun-diff/1 old=', ' new=', ' hunks=', ' deleted=', ' inserted='];

function writeUleb(u, p, v) {
  let x = v >>> 0;
  while (x >= 0x80) { u[p++] = (x & 0x7f) | 0x80; x >>>= 7; }
  u[p++] = x;
  return p;
}

function writeSleb(u, p, v) {
  let x = v | 0;
  for (;;) {
    const b = x & 0x7f;
    x >>= 7;
    if ((x === 0 && (b & 0x40) === 0) || (x === -1 && (b & 0x40) !== 0)) { u[p++] = b; return p; }
    u[p++] = b | 0x80;
  }
}

function writeI32C(u, p, v) {
  u[p++] = I32C;
  return v >= -64 && v <= 63 ? (u[p++] = v & 0x7f, p) : writeSleb(u, p, v);
}

function writeMemOp(u, p, op, off) {
  u[p++] = op; u[p++] = 0;
  return off < 128 ? (u[p++] = off, p) : writeUleb(u, p, off);
}

function emitEqInline(u, p, p1, p2, len, tmp, res) {
  const E = (arr) => { for (let i = 0; i < arr.length; i++) u[p++] = arr[i]; };
  E([
    I32C, 1, LSET, res,
    BLK, VOID,
      LGET, len, I32C, 16, GE_S, IF, VOID,
        I32C, 0, LSET, tmp,
        BLK, VOID, LP, VOID,
          LGET, tmp, I32C, 16, ADD, LGET, len, GE_S, BR_IF, 1,
          LGET, p1, LGET, tmp, ADD, SIMD, 0, 0, 0, LGET, p2, LGET, tmp, ADD, SIMD, 0, 0, 0,
          SIMD, 0x51, SIMD, 0x53, IF, VOID, I32C, 0, LSET, res, BR, 4, END,
          LGET, tmp, I32C, 16, ADD, LSET, tmp, BR, 0,
        END, END,
        LGET, len, I32C, 16, SUB, LSET, tmp,
        LGET, p1, LGET, tmp, ADD, SIMD, 0, 0, 0, LGET, p2, LGET, tmp, ADD, SIMD, 0, 0, 0,
        SIMD, 0x51, SIMD, 0x53, IF, VOID, I32C, 0, LSET, res, END, BR, 1,
      END,
      LGET, len, I32C, 8, GE_S, IF, VOID,
        LGET, p1, LD64, 0, 0, LGET, p2, LD64, 0, 0, I64_NE, IF, VOID, I32C, 0, LSET, res, BR, 2, END,
        LGET, len, I32C, 8, SUB, LSET, tmp,
        LGET, p1, LGET, tmp, ADD, LD64, 0, 0, LGET, p2, LGET, tmp, ADD, LD64, 0, 0, I64_NE,
        IF, VOID, I32C, 0, LSET, res, END, BR, 1,
      END,
      LGET, len, I32C, 4, GE_S, IF, VOID,
        LGET, p1, LD32, 0, 0, LGET, p2, LD32, 0, 0, NE, IF, VOID, I32C, 0, LSET, res, BR, 2, END,
        LGET, len, I32C, 4, SUB, LSET, tmp,
        LGET, p1, LGET, tmp, ADD, LD32, 0, 0, LGET, p2, LGET, tmp, ADD, LD32, 0, 0, NE,
        IF, VOID, I32C, 0, LSET, res, END, BR, 1,
      END,
      LGET, len, IF, VOID,
        LGET, p1, LD8U, 0, 0, LGET, p2, LD8U, 0, 0, NE, IF, VOID, I32C, 0, LSET, res, BR, 2, END,
        LGET, len, I32C, 1, GT_S, IF, VOID,
          LGET, len, I32C, 1, SUB, LSET, tmp,
          LGET, p1, LGET, tmp, ADD, LD8U, 0, 0, LGET, p2, LGET, tmp, ADD, LD8U, 0, 0, NE,
          IF, VOID, I32C, 0, LSET, res, BR, 3, END,
          LGET, len, I32C, 3, EQ, IF, VOID,
            LGET, p1, LD8U, 0, 1, LGET, p2, LD8U, 0, 1, NE, IF, VOID, I32C, 0, LSET, res, END,
          END,
        END,
      END,
    END,
  ]);
  return p;
}

function emitHashInline(u, p, ptrL, startL, lenL, hL, tmpL, i64L) {
  const E = (arr) => { for (let i = 0; i < arr.length; i++) u[p++] = arr[i]; };
  E([LGET, ptrL, LGET, startL, ADD, LSET, tmpL, LGET, lenL, I32C, 8, GE_S, IF, VOID]);
    E([
      LGET, tmpL, LD64, 0, 0, LGET, tmpL, LGET, lenL, ADD, I32C, 8, SUB, LD64, 0, 0,
      I64_XOR, LTEE, i64L, I32_WRAP, LGET, i64L, 0x42, 32, I64_SHR_U, I32_WRAP, XOR,
      LGET, lenL, XOR, LSET, hL,
      LGET, lenL, I32C, 16, GE_S, IF, VOID, LGET, hL,
    ]);
    p = writeI32C(u, p, -2048144789);
    E([MUL, LGET, tmpL, LGET, lenL, I32C, 1, SHR_U, ADD, I32C, 2, SUB, LD32, 0, 0, XOR, LSET, hL, END]);
  E([ELSE, LGET, lenL, I32C, 4, GE_S, IF, VOID, LGET, lenL, LGET, tmpL, LD32, 0, 0, XOR]);
    p = writeI32C(u, p, -2048144789);
    E([MUL, LGET, tmpL, LGET, lenL, ADD, I32C, 4, SUB, LD32, 0, 0, XOR, LSET, hL]);
  E([ELSE]);
    p = writeI32C(u, p, -2128831035);
    E([LGET, lenL, XOR, LSET, hL, LGET, lenL, IF, VOID, LGET, hL, LGET, tmpL, LD8U, 0, 0, XOR]);
    p = writeI32C(u, p, 16777619); E([MUL, LSET, hL, LGET, lenL, I32C, 1, GT_S, IF, VOID, LGET, hL, LGET, tmpL, LD8U, 0, 1, XOR]);
    p = writeI32C(u, p, 16777619); E([MUL, LSET, hL, LGET, lenL, I32C, 2, GT_S, IF, VOID, LGET, hL, LGET, tmpL, LD8U, 0, 2, XOR]);
    p = writeI32C(u, p, 16777619); E([MUL, LSET, hL, END, END, END, END, END]);
  E([LGET, hL, LGET, hL, I32C, 16, SHR_U, XOR]);
  p = writeI32C(u, p, -2048144789);
  E([MUL, LTEE, hL, LGET, hL, I32C, 13, SHR_U, XOR, LSET, hL]);
  return p;
}

function decodeOps(ops, u, p) {
  const n = ops.length;
  for (let i = 0; i < n; ) {
    const op = ops[i++];
    if (op >= 0) { u[p++] = op; continue; }
    switch (op) {
      case IC: p = writeI32C(u, p, ops[i++]); break;
      case A32: { const b = ops[i++], x = ops[i++]; u[p++]=LGET; u[p++]=b; u[p++]=LGET; u[p++]=x; u[p++]=I32C; u[p++]=2; u[p++]=SHL; u[p++]=ADD; break; }
      case L32: { const b = ops[i++], x = ops[i++]; u[p++]=LGET; u[p++]=b; u[p++]=LGET; u[p++]=x; u[p++]=I32C; u[p++]=2; u[p++]=SHL; u[p++]=ADD; u[p++]=LD32; u[p++]=0; u[p++]=0; break; }
      case A16: { const b = ops[i++], x = ops[i++]; u[p++]=LGET; u[p++]=b; u[p++]=LGET; u[p++]=x; u[p++]=I32C; u[p++]=1; u[p++]=SHL; u[p++]=ADD; break; }
      case L16: { const b = ops[i++], x = ops[i++]; u[p++]=LGET; u[p++]=b; u[p++]=LGET; u[p++]=x; u[p++]=I32C; u[p++]=1; u[p++]=SHL; u[p++]=ADD; u[p++]=LD16U; u[p++]=0; u[p++]=0; break; }
      case L8: { const b = ops[i++], x = ops[i++]; u[p++]=LGET; u[p++]=b; u[p++]=LGET; u[p++]=x; u[p++]=ADD; u[p++]=LD8U; u[p++]=0; u[p++]=0; break; }
      case CLD: u[p++]=LGET; u[p++]=0; p = writeMemOp(u, p, LD32, ops[i++] << 2); break;
      case CA32: { const s = ops[i++], x = ops[i++]; u[p++]=LGET; u[p++]=0; p = writeMemOp(u, p, LD32, s << 2); u[p++]=LGET; u[p++]=x; u[p++]=I32C; u[p++]=2; u[p++]=SHL; u[p++]=ADD; break; }
      case CL32: { const s = ops[i++], x = ops[i++]; u[p++]=LGET; u[p++]=0; p = writeMemOp(u, p, LD32, s << 2); u[p++]=LGET; u[p++]=x; u[p++]=I32C; u[p++]=2; u[p++]=SHL; u[p++]=ADD; u[p++]=LD32; u[p++]=0; u[p++]=0; break; }
      case CST: p = writeMemOp(u, p, ST32, ops[i++] << 2); break;
      case VSPLAT: { const v = ops[i++]; u[p++]=SIMD; u[p++]=0x0c; for (let k=0;k<16;k++) u[p++]=v; break; }
      case MCOPY: u[p++]=0xfc; u[p++]=0x0a; u[p++]=0; u[p++]=0; break;
      case MFILL: u[p++]=0xfc; u[p++]=0x0b; u[p++]=0; break;
      case BL: u[p++]=BLK; u[p++]=VOID; u[p++]=LP; u[p++]=VOID; break;
      case EE: u[p++]=END; u[p++]=END; break;
      case IFV: u[p++]=IF; u[p++]=VOID; break;
      case INC: { const l = ops[i++]; u[p++]=LGET; u[p++]=l; u[p++]=I32C; u[p++]=1; u[p++]=ADD; u[p++]=LSET; u[p++]=l; break; }
      case DEC: { const l = ops[i++]; u[p++]=LGET; u[p++]=l; u[p++]=I32C; u[p++]=1; u[p++]=SUB; u[p++]=LSET; u[p++]=l; break; }
      case S32: u[p++]=ST32; u[p++]=0; u[p++]=0; break;
      case S16: u[p++]=ST16; u[p++]=0; u[p++]=0; break;
      case S8: u[p++]=ST8; u[p++]=0; u[p++]=0; break;
      case Z0: { const l = ops[i++]; u[p++]=I32C; u[p++]=0; u[p++]=LSET; u[p++]=l; break; }
      case ASCII: {
        const dst = ops[i++], s = ASCII_TBL[ops[i++]];
        for (let k = 0; k < s.length; k++) { u[p++]=LGET; u[p++]=dst; p = writeI32C(u, p, s.charCodeAt(k)); u[p++]=ST8; u[p++]=0; u[p++]=k; }
        u[p++]=LGET; u[p++]=dst; p = writeI32C(u, p, s.length); u[p++]=ADD; u[p++]=LSET; u[p++]=dst;
        break;
      }
      case HASH: p = emitHashInline(u, p, ops[i++], ops[i++], ops[i++], ops[i++], ops[i++], ops[i++]); break;
      case EQIN: p = emitEqInline(u, p, ops[i++], ops[i++], ops[i++], ops[i++], ops[i++]); break;
      case NL: {
        const dst = ops[i++], jm = ops[i++];
        u[p++]=LGET; u[p++]=jm; u[p++]=IF; u[p++]=VOID;
          u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,92); u[p++]=ST8; u[p++]=0; u[p++]=0;
          u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,110); u[p++]=ST8; u[p++]=0; u[p++]=1;
          u[p++]=LGET; u[p++]=dst; u[p++]=I32C; u[p++]=2; u[p++]=ADD; u[p++]=LSET; u[p++]=dst;
        u[p++]=ELSE;
          u[p++]=LGET; u[p++]=dst; u[p++]=I32C; u[p++]=10; u[p++]=ST8; u[p++]=0; u[p++]=0;
          u[p++]=LGET; u[p++]=dst; u[p++]=I32C; u[p++]=1; u[p++]=ADD; u[p++]=LSET; u[p++]=dst;
        u[p++]=END;
        break;
      }
      case COPYL: {
        const dst=ops[i++], ch=ops[i++], ptr=ops[i++], ps=ops[i++], li=ops[i++], bare=ops[i++], jm=ops[i++], sL=ops[i++], lenL=ops[i++];
        u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,ch); u[p++]=ST8; u[p++]=0; u[p++]=0;
        u[p++]=LGET; u[p++]=dst; u[p++]=I32C; u[p++]=1; u[p++]=ADD; u[p++]=LSET; u[p++]=dst;
        u[p++]=LGET; u[p++]=ps; u[p++]=LGET; u[p++]=li; u[p++]=I32C; u[p++]=2; u[p++]=SHL; u[p++]=ADD; u[p++]=LTEE; u[p++]=sL;
        u[p++]=LD32; u[p++]=0; u[p++]=4; u[p++]=LGET; u[p++]=sL; u[p++]=LD32; u[p++]=0; u[p++]=0; u[p++]=LTEE; u[p++]=sL; u[p++]=SUB; u[p++]=LSET; u[p++]=lenL;
        u[p++]=LGET; u[p++]=dst; u[p++]=LGET; u[p++]=ptr; u[p++]=LGET; u[p++]=sL; u[p++]=ADD; u[p++]=LGET; u[p++]=lenL;
        u[p++]=0xfc; u[p++]=0x0a; u[p++]=0; u[p++]=0;
        u[p++]=LGET; u[p++]=dst; u[p++]=LGET; u[p++]=lenL; u[p++]=ADD; u[p++]=LSET; u[p++]=dst;
        u[p++]=LGET; u[p++]=li; u[p++]=LGET; u[p++]=bare; u[p++]=EQ; u[p++]=IF; u[p++]=VOID;
          u[p++]=LGET; u[p++]=jm; u[p++]=IF; u[p++]=VOID;
            u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,92); u[p++]=ST8; u[p++]=0; u[p++]=0;
            u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,110); u[p++]=ST8; u[p++]=0; u[p++]=1;
            u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,37); u[p++]=ST8; u[p++]=0; u[p++]=2;
            u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,92); u[p++]=ST8; u[p++]=0; u[p++]=3;
            u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,110); u[p++]=ST8; u[p++]=0; u[p++]=4;
            u[p++]=LGET; u[p++]=dst; u[p++]=I32C; u[p++]=5; u[p++]=ADD; u[p++]=LSET; u[p++]=dst;
          u[p++]=ELSE;
            u[p++]=LGET; u[p++]=dst; u[p++]=I32C; u[p++]=10; u[p++]=ST8; u[p++]=0; u[p++]=0;
            u[p++]=LGET; u[p++]=dst; p=writeI32C(u,p,37); u[p++]=ST8; u[p++]=0; u[p++]=1;
            u[p++]=LGET; u[p++]=dst; u[p++]=I32C; u[p++]=10; u[p++]=ST8; u[p++]=0; u[p++]=2;
            u[p++]=LGET; u[p++]=dst; u[p++]=I32C; u[p++]=3; u[p++]=ADD; u[p++]=LSET; u[p++]=dst;
          u[p++]=END;
        u[p++]=END;
        break;
      }
    }
  }
  return p;
}

function buildWasmBinary() {
  const FUNCS = [
    // 0: eqBytes(p1, p2, len) -> i32
    [[[2, I32]], [EQIN, 0, 1, 2, 3, 4, LGET, 4]],

    // 1: scanLines(ptr, len, pStarts) -> i32
    [[[5, I32], [1, V128]], [
      LGET, 1, EQZ, IFV, LGET, 2, I32C, 0, S32, I32C, 0, RET, END,
      LGET, 2, I32C, 0, S32, Z0, 3, Z0, 4, LGET, 1, I32C, 16, SUB, LSET, 5, VSPLAT, 10, LSET, 8,
      BL,
        LGET, 3, LGET, 5, GT_S, BR_IF, 1,
        LGET, 0, LGET, 3, ADD, SIMD, 0, 0, 0, LGET, 8, SIMD, 0x23, SIMD, 0x64, LTEE, 6,
        EQZ, IFV, LGET, 3, I32C, 16, ADD, LSET, 3, BR, 1, END,
        BL,
          LGET, 6, EQZ, BR_IF, 1, LGET, 6, CTZ, LSET, 7,
          LGET, 4, I32C, 1, ADD, LTEE, 4, I32C, 2, SHL, LGET, 2, ADD,
          LGET, 3, LGET, 7, ADD, I32C, 1, ADD, S32,
          LGET, 6, LGET, 6, I32C, 1, SUB, AND, LSET, 6, BR, 0,
        EE,
        LGET, 3, I32C, 16, ADD, LSET, 3, BR, 0,
      EE,
      BL,
        LGET, 3, LGET, 1, GE_S, BR_IF, 1,
        LGET, 0, LGET, 3, ADD, LD8U, 0, 0, I32C, 10, EQ, IFV,
          LGET, 4, I32C, 1, ADD, LTEE, 4, I32C, 2, SHL, LGET, 2, ADD, LGET, 3, I32C, 1, ADD, S32,
        END, INC, 3, BR, 0,
      EE,
      L32, 2, 4, LGET, 1, LT_S, IFV, LGET, 4, I32C, 1, ADD, LTEE, 4, I32C, 2, SHL, LGET, 2, ADD, LGET, 1, S32, END,
      LGET, 4,
    ]],

    // 2: scanJsonRawSimd(pRaw, pos, rawEnd, pStarts, pMeta) -> i32 (direct-pointer SIMD128!)
    // locals: 5=maxOutPtr, 6=outPtr, 7=ptrEndSafe, 8=mask, 9=k, 10=curPtr, 11=b, 12=esc, 13=start0Ptr, 14=ptr, 15=ptrEnd
    //         16=v, 17=v32, 18=v96, 19=v34, 20=v92
    [[[11, I32], [5, V128]], [
      LGET, 3, LGET, 4, LD32, 0, 0, I32C, 2, SHL, ADD, LSET, 5,
      LGET, 1, LGET, 2, GE_S, IFV, IC, -1, RET, END,
      LGET, 0, LGET, 1, ADD, LTEE, 14, LD8U, 0, 0, IC, 34, NE, IFV, IC, -1, RET, END,
      LGET, 14, I32C, 1, ADD, LTEE, 14, LSET, 13,
      LGET, 3, LTEE, 6, LGET, 13, LGET, 0, SUB, S32,
      LGET, 0, LGET, 2, ADD, LTEE, 15, I32C, 20, SUB, LSET, 7,
      VSPLAT, 32, LSET, 17, VSPLAT, 96, LSET, 18, VSPLAT, 34, LSET, 19, VSPLAT, 92, LSET, 20,
      BL,
        LGET, 14, LGET, 7, GT_S, BR_IF, 1,
        LGET, 14, SIMD, 0, 0, 0, LTEE, 16,
        LGET, 17, SIMD, 0x71, LGET, 18, SIMD, 0x2c,
        LGET, 16, LGET, 19, SIMD, 0x23, SIMD, 0x50,
        LGET, 16, LGET, 20, SIMD, 0x23, SIMD, 0x50,
        SIMD, 0x64, LTEE, 8,
        EQZ, IFV, LGET, 14, I32C, 16, ADD, LSET, 14, BR, 1, END,
        BL,
          LGET, 8, EQZ, BR_IF, 1,
          LGET, 8, CTZ, LSET, 9,
          LGET, 14, LGET, 9, ADD, LTEE, 10, LD8U, 0, 0, LSET, 11,
          LGET, 11, IC, 92, EQ, IFV,
            LGET, 10, LD8U, 0, 1, LSET, 12,
            LGET, 12, IC, 110, EQ, IFV,
              LGET, 6, I32C, 4, ADD, LTEE, 6, LGET, 5, GE_S, IFV, IC, -2, RET, END,
              LGET, 6, LGET, 10, LGET, 0, SUB, I32C, 2, ADD, S32,
            ELSE, LGET, 12, IC, 114, EQ, IFV,
              LGET, 10, LD16U, 0, 2, IC, 0x6e5c, EQ, IFV,
                LGET, 6, I32C, 4, ADD, LTEE, 6, LGET, 5, GE_S, IFV, IC, -2, RET, END,
                LGET, 6, LGET, 10, LGET, 0, SUB, I32C, 4, ADD, S32,
                LGET, 9, I32C, 4, ADD, LTEE, 9, I32C, 16, LT_S, IFV,
                  LGET, 8, IC, -1, LGET, 9, SHL, AND, LSET, 8, BR, 5,
                ELSE, LGET, 10, I32C, 4, ADD, LSET, 14, BR, 7, END,
              END,
            ELSE,
              LGET, 12, IC, 34, NE, LGET, 12, IC, 92, NE, AND,
              LGET, 12, IC, 116, NE, AND, LGET, 12, IC, 98, NE, AND, LGET, 12, IC, 102, NE, AND,
              IFV, IC, -1, RET, END,
            END, END,
            LGET, 9, I32C, 2, ADD, LTEE, 9, I32C, 16, LT_S, IFV,
              LGET, 8, IC, -1, LGET, 9, SHL, AND, LSET, 8, BR, 2,
            ELSE, LGET, 10, I32C, 2, ADD, LSET, 14, BR, 4, END,
          END,
          LGET, 11, IC, 34, EQ, IFV,
            Z0, 12, LGET, 10, LGET, 0, SUB, LSET, 9,
            LGET, 6, LD32, 0, 0, LGET, 9, LT_S, IFV,
              I32C, 1, LSET, 12,
              LGET, 6, I32C, 4, ADD, LTEE, 6, LGET, 5, GE_S, IFV, IC, -2, RET, END,
              LGET, 6, LGET, 9, S32,
            END,
            LGET, 4, LGET, 9, I32C, 1, ADD, S32,
            LGET, 4, LGET, 12, ST32, 0, 4,
            LGET, 4, LGET, 10, LGET, 13, SUB, ST32, 0, 8,
            LGET, 6, LGET, 3, SUB, I32C, 2, SHR_U, RET,
          END,
          IC, -1, RET,
        EE,
        LGET, 14, I32C, 16, ADD, LSET, 14, BR, 0,
      EE,
      BL,
        LGET, 14, LGET, 15, GE_S, IFV, IC, -1, RET, END,
        LGET, 14, LD8U, 0, 0, LSET, 11,
        LGET, 11, IC, 34, EQ, IFV,
          Z0, 12, LGET, 14, LGET, 0, SUB, LSET, 9,
          LGET, 6, LD32, 0, 0, LGET, 9, LT_S, IFV,
            I32C, 1, LSET, 12,
            LGET, 6, I32C, 4, ADD, LTEE, 6, LGET, 5, GE_S, IFV, IC, -2, RET, END,
            LGET, 6, LGET, 9, S32,
          END,
          LGET, 4, LGET, 9, I32C, 1, ADD, S32,
          LGET, 4, LGET, 12, ST32, 0, 4,
          LGET, 4, LGET, 14, LGET, 13, SUB, ST32, 0, 8,
          LGET, 6, LGET, 3, SUB, I32C, 2, SHR_U, RET,
        END,
        LGET, 11, IC, 92, EQ, IFV,
          LGET, 14, I32C, 1, ADD, LGET, 15, GE_S, IFV, IC, -1, RET, END,
          LGET, 14, LD8U, 0, 1, LSET, 12,
          LGET, 12, IC, 110, EQ, IFV,
            LGET, 6, I32C, 4, ADD, LTEE, 6, LGET, 5, GE_S, IFV, IC, -2, RET, END,
            LGET, 6, LGET, 14, LGET, 0, SUB, I32C, 2, ADD, S32,
          ELSE,
            LGET, 12, IC, 114, NE, LGET, 12, IC, 34, NE, AND, LGET, 12, IC, 92, NE, AND,
            LGET, 12, IC, 116, NE, AND, LGET, 12, IC, 98, NE, AND, LGET, 12, IC, 102, NE, AND,
            IFV, IC, -1, RET, END,
          END,
          LGET, 14, I32C, 2, ADD, LSET, 14, BR, 1,
        END,
        LGET, 11, IC, 32, LT_S, LGET, 11, IC, 128, GE_S, OR, IFV, IC, -1, RET, END,
        INC, 14, BR, 0,
      EE,
      IC, -1,
    ]],

    // 3: trimPreSuf(ptrA, pStartsA, n, ptrB, pStartsB, m, pMeta) -> prefix (stores suffix at pMeta[0])
    [[[14, I32]], [
      LGET, 2, LGET, 5, LT_S, IF, I32, LGET, 2, ELSE, LGET, 5, END, LSET, 9,
      Z0, 7, Z0, 8,
      LGET, 9, IFV,
        LGET, 1, LD32, 0, 0, LSET, 10, LGET, 4, LD32, 0, 0, LSET, 11,
        L32, 1, 9, LGET, 10, SUB, LSET, 12,
        L32, 4, 9, LGET, 11, SUB, LTEE, 19, LGET, 12, LT_S, IFV, LGET, 19, LSET, 12, END,
        Z0, 13,
        BL,
          LGET, 13, I32C, 16, ADD, LGET, 12, GT_S, BR_IF, 1,
          LGET, 0, LGET, 10, ADD, LGET, 13, ADD, SIMD, 0, 0, 0,
          LGET, 3, LGET, 11, ADD, LGET, 13, ADD, SIMD, 0, 0, 0,
          SIMD, 0x51, SIMD, 0x53, BR_IF, 1,
          LGET, 13, I32C, 16, ADD, LSET, 13, BR, 0,
        EE,
        LGET, 10, LGET, 13, ADD, LSET, 14,
        BL,
          LGET, 7, LGET, 9, GE_S, BR_IF, 1,
          A32, 1, 7, LTEE, 19, LD32, 0, 4, LTEE, 15, LGET, 14, GT_S, BR_IF, 1,
          LGET, 15, LGET, 19, LD32, 0, 0, SUB,
          A32, 4, 7, LTEE, 19, LD32, 0, 4, LGET, 19, LD32, 0, 0, SUB, NE, BR_IF, 1,
          INC, 7, BR, 0,
        EE,
        BL,
          LGET, 7, LGET, 9, GE_S, BR_IF, 1,
          A32, 1, 7, LTEE, 19, LD32, 0, 0, LSET, 10, LGET, 19, LD32, 0, 4, LGET, 10, SUB, LSET, 16,
          A32, 4, 7, LTEE, 19, LD32, 0, 0, LSET, 11, LGET, 19, LD32, 0, 4, LGET, 11, SUB, LGET, 16, NE, BR_IF, 1,
          LGET, 0, LGET, 10, ADD, LSET, 17, LGET, 3, LGET, 11, ADD, LSET, 18,
          EQIN, 17, 18, 16, 19, 20, LGET, 20, EQZ, BR_IF, 1, INC, 7, BR, 0,
        EE,
      END,
      LGET, 9, LGET, 7, SUB, LSET, 12,
      BL,
        LGET, 8, LGET, 12, GE_S, BR_IF, 1,
        LGET, 2, I32C, 1, SUB, LGET, 8, SUB, LSET, 15,
        A32, 1, 15, LTEE, 19, LD32, 0, 0, LSET, 10, LGET, 19, LD32, 0, 4, LGET, 10, SUB, LSET, 16,
        LGET, 5, I32C, 1, SUB, LGET, 8, SUB, LSET, 15,
        A32, 4, 15, LTEE, 19, LD32, 0, 0, LSET, 11, LGET, 19, LD32, 0, 4, LGET, 11, SUB, LGET, 16, NE, BR_IF, 1,
        LGET, 0, LGET, 10, ADD, LSET, 17, LGET, 3, LGET, 11, ADD, LSET, 18,
        EQIN, 17, 18, 16, 19, 20, LGET, 20, EQZ, BR_IF, 1, INC, 8, BR, 0,
      EE,
      LGET, 6, LGET, 8, S32, LGET, 7,
    ]],

    // 4: internMiddle(ptrA, pStartsA, ptrB, pStartsB, prefix, midN, midM, htSize, pHt, pAIds, pBIds, pCntA, pCntB, pFirstPosA) -> maxId
    // Running saPtr/prevEnd in Pass 1 + compact u16 arrays + 64-bit hash + inlined eq + SIMD128 Block-Sync!
    // locals: 14=mask, 15=nextId, 16=i, 17=s, 18=e, 19=len, 20=h, 21=slot, 22=id, 23=entry, 24=cand, 25=tmp,
    //         26=hint, 27=s0, 28=e0, 29=hTag, 30=p1, 31=p2, 32=eq, 33=endAMid, 34=endBMid, 35=maxB, 36=d, 37=limA, 38=saPtr, 39=i64Tmp(I64)
    [[[25, I32], [1, I64]], [
      LGET, 7, I32C, 1, SUB, LSET, 14,
      LGET, 8, I32C, 0, LGET, 7, I32C, 2, SHL, MFILL,
      I32C, 1, LSET, 15, Z0, 16,
      LGET, 1, LGET, 4, I32C, 2, SHL, ADD, LTEE, 38, LD32, 0, 0, LSET, 18,
      // Pass 1: Intern midA[0..midN) using running saPtr
      BL,
        LGET, 16, LGET, 5, GE_S, BR_IF, 1,
        LGET, 18, LSET, 17, LGET, 38, I32C, 4, ADD, LTEE, 38, LD32, 0, 0, LTEE, 18, LGET, 17, SUB, LSET, 19,
        HASH, 0, 17, 19, 20, 25, 39,
        LGET, 20, LGET, 14, AND, LSET, 21, LGET, 20, IC, -65536, AND, LSET, 29,
        LGET, 0, LGET, 17, ADD, LSET, 30,
        BL,
          L32, 8, 21, LTEE, 23, EQZ, IFV,
            LGET, 15, LSET, 22, INC, 15,
            A32, 8, 21, LGET, 29, LGET, 22, OR, S32,
            A16, 11, 22, I32C, 1, S16, A16, 13, 22, LGET, 16, S16, A16, 9, 16, LGET, 22, S16, BR, 2,
          END,
          LGET, 23, IC, -65536, AND, LGET, 29, EQ, IFV,
            LGET, 23, IC, 65535, AND, LSET, 24,
            LGET, 4, L16, 13, 24, ADD, I32C, 2, SHL, LGET, 1, ADD, LTEE, 25,
            LD32, 0, 0, LSET, 27, LGET, 25, LD32, 0, 4, LGET, 27, SUB, LGET, 19, EQ, IFV,
              LGET, 0, LGET, 27, ADD, LSET, 31, EQIN, 30, 31, 19, 25, 32,
              LGET, 32, IFV,
                A16, 11, 24, L16, 11, 24, I32C, 1, ADD, S16, A16, 9, 16, LGET, 24, S16, BR, 4,
              END,
            END,
          END,
          LGET, 21, I32C, 1, ADD, LGET, 14, AND, LSET, 21, BR, 0,
        EE,
        INC, 16, BR, 0,
      EE,
      // Pass 2: Intern midB[0..midM) with Predictive Match + SIMD128 Block-Sync
      LGET, 12, I32C, 0, LGET, 15, I32C, 2, ADD, I32C, 1, SHL, MFILL,
      LGET, 18, LSET, 33, // endAMid already in local 18!
      LGET, 4, LGET, 6, ADD, I32C, 2, SHL, LGET, 3, ADD, LD32, 0, 0, LSET, 34,
      Z0, 26, Z0, 16,
      BL,
        LGET, 16, LGET, 6, GE_S, BR_IF, 1,
        LGET, 4, LGET, 16, ADD, I32C, 2, SHL, LGET, 3, ADD, LTEE, 25,
        LD32, 0, 0, LSET, 17, LGET, 25, LD32, 0, 4, LSET, 18, LGET, 18, LGET, 17, SUB, LSET, 19,
        LGET, 2, LGET, 17, ADD, LSET, 30,
        BLK, VOID,
          LGET, 26, LGET, 5, GE_S, BR_IF, 0,
          LGET, 4, LGET, 26, ADD, I32C, 2, SHL, LGET, 1, ADD, LTEE, 25,
          LD32, 0, 0, LSET, 27, LGET, 25, LD32, 0, 4, LSET, 28,
          LGET, 28, LGET, 27, SUB, LGET, 19, EQ, IFV,
            LGET, 0, LGET, 27, ADD, LSET, 31, EQIN, 30, 31, 19, 25, 32,
            LGET, 32, IFV,
              L16, 9, 26, LSET, 22, A16, 10, 16, LGET, 22, S16,
              A16, 12, 22, L16, 12, 22, I32C, 1, ADD, S16, INC, 26, INC, 16,
              LGET, 26, LGET, 5, LT_S, LGET, 16, LGET, 6, LT_S, AND, IFV,
                LGET, 4, LGET, 26, ADD, I32C, 2, SHL, LGET, 1, ADD, LTEE, 38, LD32, 0, 0, LSET, 27,
                LGET, 4, LGET, 16, ADD, I32C, 2, SHL, LGET, 3, ADD, LTEE, 25, LD32, 0, 0, LSET, 17,
                LGET, 33, LGET, 27, SUB, LSET, 35,
                LGET, 34, LGET, 17, SUB, LTEE, 24, LGET, 35, LT_S, IFV, LGET, 24, LSET, 35, END,
                Z0, 36,
                BL,
                  LGET, 36, I32C, 16, ADD, LGET, 35, GT_S, BR_IF, 1,
                  LGET, 0, LGET, 27, ADD, LGET, 36, ADD, SIMD, 0, 0, 0,
                  LGET, 2, LGET, 17, ADD, LGET, 36, ADD, SIMD, 0, 0, 0,
                  SIMD, 0x51, SIMD, 0x53, BR_IF, 1,
                  LGET, 36, I32C, 16, ADD, LSET, 36, BR, 0,
                EE,
                LGET, 36, IFV,
                  LGET, 27, LGET, 36, ADD, LSET, 37,
                  BL,
                    LGET, 26, LGET, 5, GE_S, BR_IF, 1, LGET, 16, LGET, 6, GE_S, BR_IF, 1,
                    LGET, 38, LD32, 0, 4, LTEE, 28, LGET, 37, GT_S, BR_IF, 1,
                    LGET, 28, LGET, 27, SUB, LGET, 25, LD32, 0, 4, LTEE, 18, LGET, 17, SUB, NE, BR_IF, 1,
                    L16, 9, 26, LSET, 22, A16, 10, 16, LGET, 22, S16,
                    A16, 12, 22, L16, 12, 22, I32C, 1, ADD, S16,
                    LGET, 28, LSET, 27, LGET, 18, LSET, 17,
                    LGET, 38, I32C, 4, ADD, LSET, 38, LGET, 25, I32C, 4, ADD, LSET, 25,
                    INC, 26, INC, 16, BR, 0,
                  EE,
                END,
              END,
              BR, 3,
            END,
          END,
          LGET, 26, I32C, 1, ADD, LTEE, 24, LGET, 5, LT_S, IFV,
            LGET, 4, LGET, 24, ADD, I32C, 2, SHL, LGET, 1, ADD, LTEE, 25,
            LD32, 0, 0, LSET, 27, LGET, 25, LD32, 0, 4, LGET, 27, SUB, LGET, 19, EQ, IFV,
              LGET, 0, LGET, 27, ADD, LSET, 31, EQIN, 30, 31, 19, 25, 32,
              LGET, 32, IFV,
                L16, 9, 24, LSET, 22, A16, 10, 16, LGET, 22, S16,
                A16, 12, 22, L16, 12, 22, I32C, 1, ADD, S16,
                LGET, 26, I32C, 2, ADD, LSET, 26, INC, 16, BR, 4,
              END,
            END,
          END,
        END,
        HASH, 2, 17, 19, 20, 25, 39,
        LGET, 20, LGET, 14, AND, LSET, 21, LGET, 20, IC, -65536, AND, LSET, 29, IC, 65535, LSET, 22,
        BL,
          L32, 8, 21, LTEE, 23, EQZ, BR_IF, 1,
          LGET, 23, IC, -65536, AND, LGET, 29, EQ, IFV,
            LGET, 23, IC, 65535, AND, LSET, 24,
            LGET, 4, L16, 13, 24, ADD, I32C, 2, SHL, LGET, 1, ADD, LTEE, 25,
            LD32, 0, 0, LSET, 27, LGET, 25, LD32, 0, 4, LGET, 27, SUB, LGET, 19, EQ, IFV,
              LGET, 0, LGET, 27, ADD, LSET, 31, EQIN, 30, 31, 19, 25, 32,
              LGET, 32, IFV, LGET, 24, LSET, 22, BR, 4, END,
            END,
          END,
          LGET, 21, I32C, 1, ADD, LGET, 14, AND, LSET, 21, BR, 0,
        EE,
        A16, 10, 16, LGET, 22, S16,
        LGET, 22, IC, 65534, LT_S, IFV,
          A16, 12, 22, L16, 12, 22, I32C, 1, ADD, S16,
          L16, 11, 22, I32C, 1, EQ, IFV, L16, 13, 22, I32C, 1, ADD, LSET, 26, ELSE, INC, 26, END,
        END,
        INC, 16, BR, 0,
      EE,
      LGET, 15, I32C, 1, SUB,
    ]],

    // 5: smallEditDist(pA, pB, x0, x1, y0, y1, pV) -> i32 (u16 IDs)
    [[[10, I32]], [
      BL,
        LGET, 2, LGET, 3, GE_S, BR_IF, 1, LGET, 4, LGET, 5, GE_S, BR_IF, 1,
        L16, 0, 2, L16, 1, 4, NE, BR_IF, 1, INC, 2, INC, 4, BR, 0,
      EE,
      BL,
        LGET, 3, LGET, 2, LE_S, BR_IF, 1, LGET, 5, LGET, 4, LE_S, BR_IF, 1,
        LGET, 3, I32C, 1, SUB, LSET, 13, LGET, 5, I32C, 1, SUB, LSET, 14,
        L16, 0, 13, L16, 1, 14, NE, BR_IF, 1, LGET, 13, LSET, 3, LGET, 14, LSET, 5, BR, 0,
      EE,
      LGET, 3, LGET, 2, SUB, LSET, 7, LGET, 5, LGET, 4, SUB, LSET, 8,
      LGET, 7, EQZ, IFV, LGET, 8, RET, END, LGET, 8, EQZ, IFV, LGET, 7, RET, END,
      LGET, 7, I32C, 1, EQ, IFV,
        L16, 0, 2, LSET, 16, LGET, 4, LSET, 14,
        BL, LGET, 14, LGET, 5, GE_S, BR_IF, 1, L16, 1, 14, LGET, 16, EQ, IFV, LGET, 8, I32C, 1, SUB, RET, END, INC, 14, BR, 0, EE,
        LGET, 8, I32C, 1, ADD, RET,
      END,
      LGET, 8, I32C, 1, EQ, IFV,
        L16, 1, 4, LTEE, 16, IC, 65534, LT_S, IFV,
          LGET, 2, LSET, 13,
          BL, LGET, 13, LGET, 3, GE_S, BR_IF, 1, L16, 0, 13, LGET, 16, EQ, IFV, LGET, 7, I32C, 1, SUB, RET, END, INC, 13, BR, 0, EE,
        END, LGET, 7, I32C, 1, ADD, RET,
      END,
      LGET, 7, LGET, 8, ADD, LSET, 9, LGET, 9, I32C, 1, ADD, LSET, 10,
      A32, 6, 10, I32C, 0, S32, I32C, 1, LSET, 11,
      BL,
        LGET, 11, LGET, 9, GT_S, BR_IF, 1, I32C, 0, LGET, 11, SUB, LSET, 12,
        BL,
          LGET, 12, LGET, 11, GT_S, BR_IF, 1, LGET, 10, LGET, 12, ADD, LSET, 15,
          LGET, 12, I32C, 0, LGET, 11, SUB, EQ, IFV, LGET, 15, I32C, 1, ADD, LSET, 16, L32, 6, 16, LSET, 13,
          ELSE, LGET, 12, LGET, 11, NE, IFV,
            LGET, 15, I32C, 1, SUB, LSET, 16, L32, 6, 16, LGET, 15, I32C, 1, ADD, LSET, 16, L32, 6, 16, LT_S,
            IFV, L32, 6, 16, LSET, 13, ELSE, LGET, 15, I32C, 1, SUB, LSET, 16, L32, 6, 16, I32C, 1, ADD, LSET, 13, END,
          ELSE, LGET, 15, I32C, 1, SUB, LSET, 16, L32, 6, 16, I32C, 1, ADD, LSET, 13, END, END,
          LGET, 13, LGET, 12, SUB, LSET, 14,
          BL,
            LGET, 13, LGET, 7, GE_S, BR_IF, 1, LGET, 14, LGET, 8, GE_S, BR_IF, 1,
            LGET, 2, LGET, 13, ADD, LSET, 16, L16, 0, 16, LGET, 4, LGET, 14, ADD, LSET, 16, L16, 1, 16, NE, BR_IF, 1,
            INC, 13, INC, 14, BR, 0,
          EE,
          A32, 6, 15, LGET, 13, S32,
          LGET, 13, LGET, 7, GE_S, IFV, LGET, 14, LGET, 8, GE_S, IFV, LGET, 11, RET, END, END,
          LGET, 12, I32C, 2, ADD, LSET, 12, BR, 0,
        EE, INC, 11, BR, 0,
      EE, LGET, 9,
    ]],

    // 6: myersChunk(pA, pB, baseA, n, baseB, m, pVP, pVC, pTrace, pOff, pOpKind, pOpX, pOpY) -> d
    [[[17, I32]], [
      LGET, 3, LGET, 5, ADD, LSET, 13, LGET, 13, I32C, 1, ADD, LSET, 14,
      A32, 6, 14, I32C, 0, S32, LGET, 9, I32C, 0, S32, LGET, 8, I32C, 0, S32,
      I32C, 1, LSET, 15, IC, -1, LSET, 25, I32C, 1, LSET, 16,
      BL,
        LGET, 16, LGET, 13, GT_S, BR_IF, 1, A32, 9, 16, LGET, 15, S32, I32C, 0, LGET, 16, SUB, LSET, 17,
        BL,
          LGET, 17, LGET, 16, GT_S, BR_IF, 1, LGET, 14, LGET, 17, ADD, LSET, 18,
          LGET, 17, I32C, 0, LGET, 16, SUB, GT_S, IF, I32, LGET, 18, I32C, 1, SUB, LSET, 26, L32, 6, 26, ELSE, IC, -1, END, LSET, 19,
          LGET, 17, LGET, 16, LT_S, IF, I32, LGET, 18, I32C, 1, ADD, LSET, 26, L32, 6, 26, ELSE, IC, -1, END, LSET, 20,
          LGET, 19, I32C, 0, GE_S, IF, I32, LGET, 19, LGET, 3, LT_S, IF, I32, LGET, 19, I32C, 1, ADD, ELSE, IC, -1, END, ELSE, IC, -1, END, LSET, 21,
          LGET, 20, I32C, 0, GE_S, IF, I32, LGET, 20, LGET, 17, SUB, I32C, 1, SUB, LGET, 5, LT_S, IF, I32, LGET, 20, ELSE, IC, -1, END, ELSE, IC, -1, END, LSET, 22,
          LGET, 21, I32C, 0, LT_S, IFV, LGET, 22, I32C, 0, LT_S, IFV,
            A32, 7, 18, IC, -1, S32, A32, 8, 15, IC, -1, S32, INC, 15, LGET, 17, I32C, 2, ADD, LSET, 17, BR, 2,
          END, END,
          LGET, 21, LGET, 22, GE_S, IF, I32, LGET, 21, ELSE, LGET, 22, END, LSET, 23, LGET, 23, LGET, 17, SUB, LSET, 24,
          BL,
            LGET, 23, LGET, 3, GE_S, BR_IF, 1, LGET, 24, LGET, 5, GE_S, BR_IF, 1,
            LGET, 2, LGET, 23, ADD, LSET, 26, L16, 0, 26, LGET, 4, LGET, 24, ADD, LSET, 26, L16, 1, 26, NE, BR_IF, 1,
            INC, 23, INC, 24, BR, 0,
          EE,
          A32, 7, 18, LGET, 23, S32, A32, 8, 15, LGET, 23, S32, INC, 15,
          LGET, 23, LGET, 3, GE_S, IFV, LGET, 24, LGET, 5, GE_S, IFV, LGET, 16, LSET, 25, BR, 5, END, END,
          LGET, 17, I32C, 2, ADD, LSET, 17, BR, 0,
        EE,
        LGET, 6, LSET, 26, LGET, 7, LSET, 6, LGET, 26, LSET, 7, INC, 16, BR, 0,
      EE,
      LGET, 3, LGET, 5, SUB, LSET, 17, LGET, 25, LSET, 16,
      BL,
        LGET, 16, I32C, 1, LT_S, BR_IF, 1, LGET, 16, I32C, 1, SUB, LSET, 26,
        L32, 9, 26, LSET, 27, LGET, 17, I32C, 1, SUB, LSET, 28, LGET, 17, I32C, 1, ADD, LSET, 29,
        LGET, 28, I32C, 0, LGET, 26, SUB, GE_S, IF, I32,
          LGET, 28, LGET, 26, LE_S, IF, I32, LGET, 27, LGET, 28, LGET, 26, ADD, I32C, 1, SHR_S, ADD, LSET, 18, L32, 8, 18, ELSE, IC, -1, END,
        ELSE, IC, -1, END, LSET, 19,
        LGET, 29, I32C, 0, LGET, 26, SUB, GE_S, IF, I32,
          LGET, 29, LGET, 26, LE_S, IF, I32, LGET, 27, LGET, 29, LGET, 26, ADD, I32C, 1, SHR_S, ADD, LSET, 18, L32, 8, 18, ELSE, IC, -1, END,
        ELSE, IC, -1, END, LSET, 20,
        LGET, 19, I32C, 0, GE_S, IF, I32, LGET, 19, LGET, 3, LT_S, IF, I32, LGET, 19, I32C, 1, ADD, ELSE, IC, -1, END, ELSE, IC, -1, END, LSET, 21,
        LGET, 20, I32C, 0, GE_S, IF, I32, LGET, 20, LGET, 17, SUB, I32C, 1, SUB, LGET, 5, LT_S, IF, I32, LGET, 20, ELSE, IC, -1, END, ELSE, IC, -1, END, LSET, 22,
        LGET, 21, LGET, 22, GE_S, IFV,
          LGET, 10, LGET, 26, ADD, I32C, 0, S8,
          A32, 11, 26, LGET, 2, LGET, 19, ADD, S32, A32, 12, 26, LGET, 4, LGET, 19, ADD, LGET, 28, SUB, S32, LGET, 28, LSET, 17,
        ELSE,
          LGET, 10, LGET, 26, ADD, I32C, 1, S8,
          A32, 11, 26, LGET, 2, LGET, 20, ADD, S32, A32, 12, 26, LGET, 4, LGET, 20, ADD, LGET, 29, SUB, S32, LGET, 29, LSET, 17,
        END,
        LGET, 26, LSET, 16, BR, 0,
      EE, LGET, 25,
    ]],

    // 7: writeUint(dst, val) -> newDst
    [[[3, I32]], [
      LGET, 1, EQZ, IFV, LGET, 0, IC, 48, S8, LGET, 0, I32C, 1, ADD, RET, END,
      LGET, 0, LSET, 2, LGET, 0, LSET, 3,
      BL, LGET, 1, EQZ, BR_IF, 1, LGET, 3, LGET, 1, I32C, 10, REM_U, IC, 48, ADD, S8, LGET, 1, I32C, 10, DIV_U, LSET, 1, INC, 3, BR, 0, EE,
      LGET, 3, LSET, 0, DEC, 3,
      BL, LGET, 2, LGET, 3, GE_S, BR_IF, 1, LGET, 2, LD8U, 0, 0, LSET, 4, LGET, 2, LGET, 3, LD8U, 0, 0, S8, LGET, 3, LGET, 4, S8, INC, 2, DEC, 3, BR, 0, EE,
      LGET, 0,
    ]],

    // 8: formatPatch
    [[[24, I32]], [
      LGET, 11, LSET, 16, Z0, 17, Z0, 18, Z0, 19,
      LGET, 13, IFV, LGET, 16, IC, 34, S8, INC, 16, END, Z0, 20,
      BL,
        LGET, 20, LGET, 10, GE_S, BR_IF, 1,
        LGET, 17, L32, 8, 20, ADD, LSET, 17, LGET, 18, L32, 9, 20, ADD, LSET, 18, L32, 6, 20, LSET, 21,
        LGET, 20, EQZ, IFV, LGET, 12, I32C, 0, S32, I32C, 1, LSET, 19,
        ELSE,
          LGET, 20, I32C, 1, SUB, LSET, 37, L32, 6, 37, L32, 8, 37, ADD, LSET, 22,
          LGET, 21, LGET, 22, SUB, I32C, 6, GT_S, IFV,
            LGET, 19, I32C, 1, SHL, I32C, 1, SUB, LSET, 37, A32, 12, 37, LGET, 20, S32,
            LGET, 19, I32C, 1, SHL, LSET, 37, A32, 12, 37, LGET, 20, S32, INC, 19,
          END,
        END, INC, 20, BR, 0,
      EE,
      LGET, 10, I32C, 0, GT_S, IFV, LGET, 19, I32C, 1, SHL, I32C, 1, SUB, LSET, 37, A32, 12, 37, LGET, 10, S32, END,
      ASCII, 16, 0, LGET, 16, LGET, 2, CALL, 7, LSET, 16,
      ASCII, 16, 1, LGET, 16, LGET, 5, CALL, 7, LSET, 16,
      ASCII, 16, 2, LGET, 16, LGET, 19, CALL, 7, LSET, 16,
      ASCII, 16, 3, LGET, 16, LGET, 17, CALL, 7, LSET, 16,
      ASCII, 16, 4, LGET, 16, LGET, 18, CALL, 7, LSET, 16,
      NL, 16, 13, Z0, 23,
      BL,
        LGET, 23, LGET, 19, GE_S, BR_IF, 1,
        LGET, 23, I32C, 1, SHL, LSET, 37, L32, 12, 37, LSET, 24, INC, 37, L32, 12, 37, LSET, 25,
        L32, 6, 24, LSET, 32, L32, 7, 24, LSET, 33,
        LGET, 32, I32C, 3, GT_S, IF, I32, LGET, 32, I32C, 3, SUB, ELSE, I32C, 0, END, LSET, 26,
        LGET, 33, LGET, 32, LGET, 26, SUB, SUB, LSET, 27,
        LGET, 25, I32C, 1, SUB, LSET, 37,
        L32, 6, 37, L32, 8, 37, ADD, LSET, 34, L32, 7, 37, L32, 9, 37, ADD, LSET, 35,
        LGET, 2, LGET, 34, SUB, LTEE, 36, I32C, 3, GT_S, IFV, I32C, 3, LSET, 36, END,
        LGET, 34, LGET, 36, ADD, LSET, 28, LGET, 35, LGET, 36, ADD, LSET, 29,
        LGET, 16, IC, 64, S8, LGET, 16, IC, 32, ST8, 0, 1, LGET, 16, I32C, 2, ADD, LSET, 16,
        LGET, 16, LGET, 26, I32C, 1, ADD, CALL, 7, LSET, 16, LGET, 16, IC, 32, S8, INC, 16,
        LGET, 16, LGET, 28, LGET, 26, SUB, CALL, 7, LSET, 16, LGET, 16, IC, 32, S8, INC, 16,
        LGET, 16, LGET, 27, I32C, 1, ADD, CALL, 7, LSET, 16, LGET, 16, IC, 32, S8, INC, 16,
        LGET, 16, LGET, 29, LGET, 27, SUB, CALL, 7, LSET, 16, NL, 16, 13,
        LGET, 26, LSET, 30, LGET, 24, LSET, 31,
        BL,
          LGET, 31, LGET, 25, GE_S, BR_IF, 1,
          L32, 6, 31, LSET, 32, L32, 7, 31, LSET, 33, L32, 8, 31, LSET, 34, L32, 9, 31, LSET, 35,
          BL, LGET, 30, LGET, 32, GE_S, BR_IF, 1, LGET, 30, LSET, 37, COPYL, 16, 61, 0, 1, 37, 14, 13, 38, 39, INC, 30, BR, 0, EE,
          Z0, 36, BL, LGET, 36, LGET, 34, GE_S, BR_IF, 1, LGET, 32, LGET, 36, ADD, LSET, 37, COPYL, 16, 45, 0, 1, 37, 14, 13, 38, 39, INC, 36, BR, 0, EE,
          Z0, 36, BL, LGET, 36, LGET, 35, GE_S, BR_IF, 1, LGET, 33, LGET, 36, ADD, LSET, 37, COPYL, 16, 43, 3, 4, 37, 15, 13, 38, 39, INC, 36, BR, 0, EE,
          LGET, 32, LGET, 34, ADD, LSET, 30, INC, 31, BR, 0,
        EE,
        BL, LGET, 30, LGET, 28, GE_S, BR_IF, 1, LGET, 30, LSET, 37, COPYL, 16, 61, 0, 1, 37, 14, 13, 38, 39, INC, 30, BR, 0, EE,
        INC, 23, BR, 0,
      EE,
      LGET, 13, IFV, LGET, 16, IC, 34, S8, INC, 16, END, LGET, 16, LGET, 11, SUB,
    ]],

    // 9: pushChangeWasm(ctx, o, p, dels, ins) -> void
    [[[2, I32]], [
      LGET, 3, I32C, 0, GE_S, IFV, LGET, 4, I32C, 0, GE_S, IFV,
        CLD, 31, LTEE, 5, I32C, 0, GT_S, IFV,
          LGET, 5, I32C, 1, SUB, LSET, 6,
          CL32, 29, 6, I32C, 0, GE_S, IFV, CL32, 30, 6, I32C, 0, GE_S, IFV,
            CL32, 27, 6, CL32, 29, 6, ADD, LGET, 1, EQ, IFV,
              CL32, 28, 6, CL32, 30, 6, ADD, LGET, 2, EQ, IFV,
                CA32, 29, 6, CL32, 29, 6, LGET, 3, ADD, S32,
                CA32, 30, 6, CL32, 30, 6, LGET, 4, ADD, S32, RET,
              END, END, END, END, END, END, END,
      CLD, 31, LSET, 5,
      CA32, 27, 5, LGET, 1, S32, CA32, 28, 5, LGET, 2, S32,
      CA32, 29, 5, LGET, 3, S32, CA32, 30, 5, LGET, 4, S32,
      LGET, 0, LGET, 5, I32C, 1, ADD, CST, 31,
    ]],

    // 10: solveLeafWasm(ctx, baseA, cn, baseB, cm) -> i32 (u16 IDs + exact unique-anchor suffix trim!)
    [[[13, I32]], [
      CLD, 0, LSET, 5, CLD, 2, LSET, 6, CLD, 7, LSET, 7,
      BL,
        LGET, 2, EQZ, BR_IF, 1, LGET, 4, EQZ, BR_IF, 1,
        L16, 5, 1, L16, 6, 3, NE, BR_IF, 1, INC, 1, INC, 3, DEC, 2, DEC, 4, BR, 0,
      EE,
      LGET, 2, I32C, 1, GT_S, LGET, 4, I32C, 1, GT_S, AND, IFV,
        CLD, 9, LSET, 15, CLD, 6, LSET, 16, Z0, 8, Z0, 17,
        BL,
          LGET, 8, LGET, 2, GE_S, BR_IF, 1, LGET, 8, LGET, 4, GE_S, BR_IF, 1,
          LGET, 1, LGET, 2, ADD, I32C, 1, SUB, LGET, 8, SUB, LSET, 10, L16, 5, 10, LSET, 9,
          LGET, 3, LGET, 4, ADD, I32C, 1, SUB, LGET, 8, SUB, LSET, 10, L16, 6, 10, LGET, 9, NE, BR_IF, 1,
          INC, 8,
          LGET, 9, LGET, 16, LE_S, IFV, L8, 15, 9, I32C, 1, AND, IFV, LGET, 8, LSET, 17, END, END,
          BR, 0,
        EE,
        LGET, 17, IFV, LGET, 2, LGET, 17, SUB, LSET, 2, LGET, 4, LGET, 17, SUB, LSET, 4, END,
      END,
      LGET, 2, EQZ, IFV,
        LGET, 4, I32C, 0, GT_S, IFV, LGET, 0, LGET, 7, LGET, 1, ADD, LGET, 7, LGET, 3, ADD, I32C, 0, LGET, 4, CALL, 9, END,
        I32C, 0, RET,
      END,
      LGET, 4, EQZ, IFV, LGET, 0, LGET, 7, LGET, 1, ADD, LGET, 7, LGET, 3, ADD, LGET, 2, I32C, 0, CALL, 9, I32C, 0, RET, END,
      LGET, 2, I32C, 1, EQ, IFV,
        LGET, 4, I32C, 1, EQ, IFV, LGET, 0, LGET, 7, LGET, 1, ADD, LGET, 7, LGET, 3, ADD, I32C, 1, I32C, 1, CALL, 9, I32C, 0, RET, END,
        CLD, 5, LSET, 15, L16, 5, 1, LSET, 9,
        L16, 15, 9, IFV,
          I32C, 1, LSET, 8,
          BL,
            LGET, 8, LGET, 4, GE_S, BR_IF, 1,
            LGET, 3, LGET, 8, ADD, LSET, 10, L16, 6, 10, LGET, 9, EQ, IFV,
              LGET, 0, LGET, 7, LGET, 1, ADD, LGET, 7, LGET, 3, ADD, I32C, 0, LGET, 8, CALL, 9,
              LGET, 8, I32C, 1, ADD, LGET, 4, LT_S, IFV,
                LGET, 0, LGET, 7, LGET, 1, ADD, I32C, 1, ADD,
                LGET, 7, LGET, 3, ADD, LGET, 8, ADD, I32C, 1, ADD,
                I32C, 0, LGET, 4, LGET, 8, SUB, I32C, 1, SUB, CALL, 9,
              END, I32C, 0, RET,
            END, INC, 8, BR, 0,
          EE,
        END,
        LGET, 0, LGET, 7, LGET, 1, ADD, LGET, 7, LGET, 3, ADD, I32C, 1, LGET, 4, CALL, 9, I32C, 0, RET,
      END,
      LGET, 4, I32C, 1, EQ, IFV,
        L16, 6, 3, LTEE, 9, IC, 65534, LT_S, IFV,
          I32C, 1, LSET, 8,
          BL,
            LGET, 8, LGET, 2, GE_S, BR_IF, 1,
            LGET, 1, LGET, 8, ADD, LSET, 10, L16, 5, 10, LGET, 9, EQ, IFV,
              LGET, 0, LGET, 7, LGET, 1, ADD, LGET, 7, LGET, 3, ADD, LGET, 8, I32C, 0, CALL, 9,
              LGET, 8, I32C, 1, ADD, LGET, 2, LT_S, IFV,
                LGET, 0, LGET, 7, LGET, 1, ADD, LGET, 8, ADD, I32C, 1, ADD,
                LGET, 7, LGET, 3, ADD, I32C, 1, ADD,
                LGET, 2, LGET, 8, SUB, I32C, 1, SUB, I32C, 0, CALL, 9,
              END, I32C, 0, RET,
            END, INC, 8, BR, 0,
          EE,
        END,
        LGET, 0, LGET, 7, LGET, 1, ADD, LGET, 7, LGET, 3, ADD, LGET, 2, I32C, 1, CALL, 9, I32C, 0, RET,
      END,
      LGET, 2, LGET, 4, ADD, IC, 950, GT_S, IFV,
        LGET, 0, I32C, 1, CST, 52,
        LGET, 0, LGET, 1, LGET, 3, I32C, 0, LGET, 2, SUB, I32C, 0, LGET, 4, SUB, CALL, 9, I32C, 0, RET,
      END,
      CLD, 23, LSET, 11, CLD, 24, LSET, 12, CLD, 25, LSET, 13,
      LGET, 5, LGET, 6, LGET, 1, LGET, 2, LGET, 3, LGET, 4,
      CLD, 20, CLD, 21, CLD, 26, CLD, 22, LGET, 11, LGET, 12, LGET, 13, CALL, 6, LSET, 10, Z0, 8,
      BL,
        LGET, 8, LGET, 10, GE_S, BR_IF, 1, L8, 11, 8, LSET, 14,
        LGET, 0, LGET, 7, L32, 12, 8, ADD, LGET, 7, L32, 13, 8, ADD, LGET, 14, EQZ, LGET, 14, I32C, 1, EQ, CALL, 9,
        INC, 8, BR, 0,
      EE, I32C, 0,
    ]],

    // 11: findUniqOff(pA, pFlags, maxId, a0, span, rank) -> offset t
    [[[3, I32]], [
      LGET, 5, EQZ, IFV, I32C, 0, RET, END, Z0, 6, Z0, 7,
      BL,
        LGET, 6, LGET, 4, GE_S, BR_IF, 1, LGET, 3, LGET, 6, ADD, LSET, 8,
        L16, 0, 8, LTEE, 8, LGET, 2, LE_S, IFV,
          L8, 1, 8, I32C, 1, AND, IFV, LGET, 7, LGET, 5, EQ, IFV, LGET, 6, RET, END, INC, 7, END,
        END, INC, 6, BR, 0,
      EE, I32C, 0,
    ]],

    // 12: solveCertifiedWasm(ctx) -> numCh (or -5 if R >= maxSlots, <0 fallback)
    // Zero Step-0 pass! Lockstep-block collapsing + Pareto-LIS in L2-resident scratch!
    // local 76 = maxSlots (from ctx[61])
    [[[76, I32]], [
      CLD, 0, LSET, 1, CLD, 1, LSET, 2, CLD, 2, LSET, 3, CLD, 3, LSET, 4,
      CLD, 4, LSET, 5, CLD, 5, LSET, 6, CLD, 6, LSET, 7, CLD, 8, LSET, 8, CLD, 9, LSET, 9,
      CLD, 53, LSET, 10, CLD, 54, LSET, 11, CLD, 57, LSET, 12,
      CLD, 55, LSET, 59, CLD, 58, LSET, 60, CLD, 59, LSET, 61, CLD, 60, LSET, 62,
      CLD, 16, LSET, 70, CLD, 17, LSET, 71, CLD, 18, LSET, 72, CLD, 61, LSET, 76,
      LGET, 0, I32C, 0, CST, 31, LGET, 0, LGET, 2, LGET, 4, ADD, CST, 51, LGET, 0, I32C, 0, CST, 52,

      LGET, 9, I32C, 0, LGET, 7, I32C, 2, ADD, MFILL,
      LGET, 2, LGET, 4, ADD, IC, 128, LE_S, IFV,
        LGET, 0, I32C, 0, LGET, 2, I32C, 0, LGET, 4, CALL, 10, I32C, 0, LT_S, IFV, IC, -1, RET, END,
        CLD, 31, RET,
      END,

      // Step 1: Identify 1-to-1 unique lines in midB
      Z0, 16,
      BL,
        LGET, 16, LGET, 4, GE_S, BR_IF, 1,
        L16, 3, 16, LTEE, 17, LGET, 7, LE_S, IFV,
          L16, 5, 17, I32C, 1, EQ, IFV, L16, 6, 17, I32C, 1, EQ, IFV,
            A16, 8, 17, LGET, 16, S16, LGET, 9, LGET, 17, ADD, I32C, 1, S8,
          END, END,
        END, INC, 16, BR, 0,
      EE,

      // Step 2: Lockstep-block collapsing + Pareto-frontier weighted LIS!
      Z0, 14, Z0, 69, Z0, 15,
      BL,
        LGET, 15, LGET, 2, GE_S, BR_IF, 1,
        L16, 1, 15, LTEE, 17, LGET, 7, LE_S, IFV,
          L8, 9, 17, I32C, 1, AND, IFV,
            LGET, 14, LGET, 76, GE_S, IFV, IC, -5, RET, END,
            L16, 8, 17, LSET, 16, I32C, 1, LSET, 67, I32C, 1, LSET, 65, I32C, 1, LSET, 68,
            BL,
              LGET, 15, LGET, 67, ADD, LTEE, 58, LGET, 2, GE_S, BR_IF, 1,
              LGET, 16, LGET, 67, ADD, LTEE, 27, LGET, 4, GE_S, BR_IF, 1,
              L16, 1, 58, LTEE, 17, L16, 3, 27, NE, BR_IF, 1,
              INC, 67,
              LGET, 17, LGET, 7, LE_S, IFV, L8, 9, 17, I32C, 1, AND, IFV, INC, 65, LGET, 67, LSET, 68, END, END,
              BR, 0,
            EE,
            CA32, 10, 14, LGET, 15, S32, CA32, 11, 14, LGET, 16, S32,
            CA32, 12, 14, LGET, 68, S32, CA32, 13, 14, LGET, 65, S32,
            CLD, 15, LGET, 14, ADD, I32C, 0, S8,
            LGET, 16, LGET, 68, ADD, I32C, 1, SUB, LSET, 73,
            LGET, 69, EQZ, IFV,
              CA32, 14, 14, IC, -1, S32, LGET, 70, LGET, 73, S32, LGET, 71, LGET, 65, S32, LGET, 72, LGET, 14, S32, I32C, 1, LSET, 69,
            ELSE,
              LGET, 69, I32C, 1, SUB, LSET, 58,
              LGET, 16, L32, 70, 58, GT_S, IFV,
                CA32, 14, 14, L32, 72, 58, S32, A32, 70, 69, LGET, 73, S32,
                A32, 71, 69, L32, 71, 58, LGET, 65, ADD, S32, A32, 72, 69, LGET, 14, S32, INC, 69,
              ELSE,
                Z0, 22, LGET, 69, LSET, 23,
                BL,
                  LGET, 22, LGET, 23, GE_S, BR_IF, 1, LGET, 22, LGET, 23, ADD, I32C, 1, SHR_U, LSET, 24,
                  L32, 70, 24, LGET, 16, LT_S, IFV, LGET, 24, I32C, 1, ADD, LSET, 22, ELSE, LGET, 24, LSET, 23, END, BR, 0,
                EE,
                LGET, 22, I32C, 1, SUB, LTEE, 27, I32C, 0, GE_S, IFV,
                  L32, 71, 27, LGET, 65, ADD, LSET, 41, CA32, 14, 14, L32, 72, 27, S32,
                ELSE, LGET, 65, LSET, 41, CA32, 14, 14, IC, -1, S32, END,
                Z0, 22, LGET, 69, LSET, 23,
                BL,
                  LGET, 22, LGET, 23, GE_S, BR_IF, 1, LGET, 22, LGET, 23, ADD, I32C, 1, SHR_U, LSET, 24,
                  L32, 70, 24, LGET, 73, LE_S, IFV, LGET, 24, I32C, 1, ADD, LSET, 22, ELSE, LGET, 24, LSET, 23, END, BR, 0,
                EE,
                LGET, 22, I32C, 1, SUB, LSET, 27,
                BLK, VOID,
                  LGET, 27, I32C, 0, GE_S, IFV, L32, 71, 27, LGET, 41, GE_S, BR_IF, 1, END,
                  LGET, 27, I32C, 0, GE_S, IF, I32,
                    L32, 70, 27, LGET, 73, EQ, IF, I32, LGET, 27, ELSE, LGET, 27, I32C, 1, ADD, END,
                  ELSE, I32C, 0, END, LSET, 74,
                  LGET, 27, I32C, 1, ADD, LSET, 75,
                  BL, LGET, 75, LGET, 69, GE_S, BR_IF, 1, L32, 71, 75, LGET, 41, GT_S, BR_IF, 1, INC, 75, BR, 0, EE,
                  LGET, 69, LGET, 75, SUB, LTEE, 42, I32C, 0, GT_S, IFV,
                    LGET, 74, I32C, 1, ADD, LTEE, 58, LGET, 75, NE, IFV,
                      A32, 70, 58, A32, 70, 75, LGET, 42, I32C, 2, SHL, MCOPY,
                      A32, 71, 58, A32, 71, 75, LGET, 42, I32C, 2, SHL, MCOPY,
                      A32, 72, 58, A32, 72, 75, LGET, 42, I32C, 2, SHL, MCOPY,
                    END,
                  END,
                  A32, 70, 74, LGET, 73, S32, A32, 71, 74, LGET, 41, S32, A32, 72, 74, LGET, 14, S32,
                  LGET, 74, I32C, 1, ADD, LGET, 42, ADD, LSET, 69,
                END,
              END,
            END,
            INC, 14, LGET, 15, LGET, 67, ADD, LSET, 15, BR, 2,
          END,
        END, INC, 15, BR, 0,
      EE,

      LGET, 69, EQZ, IFV, IC, -1, RET, END,
      LGET, 69, I32C, 1, SUB, LSET, 58,
      L32, 71, 58, LTEE, 63, I32C, 4, LT_S, IFV, IC, -1, RET, END,
      L32, 72, 58, LSET, 64,

      Z0, 13, LGET, 64, LSET, 18,
      BL, LGET, 18, I32C, 0, LT_S, BR_IF, 1, INC, 13, CL32, 14, 18, LSET, 18, BR, 0, EE,
      LGET, 13, LSET, 15, LGET, 64, LSET, 18,
      BL,
        LGET, 15, I32C, 1, LT_S, BR_IF, 1,
        CLD, 15, LGET, 18, ADD, I32C, 1, S8,
        A32, 10, 15, CL32, 10, 18, S32, A32, 11, 15, CL32, 11, 18, S32, A32, 59, 15, CL32, 12, 18, S32,
        CL32, 13, 18, LSET, 65, CA32, 56, 15, LGET, 65, S32, A32, 12, 15, LGET, 65, S32,
        A32, 60, 15, I32C, 0, S32, A32, 61, 15, I32C, 0, S32, A32, 62, 15, I32C, 0, S32,
        CL32, 14, 18, LSET, 18, DEC, 15, BR, 0,
      EE,

      // Step 3: Pair tight non-LIS blocks, collect wide ones
      Z0, 19, Z0, 20, Z0, 15,
      BL,
        LGET, 15, LGET, 14, GE_S, BR_IF, 1,
        CLD, 15, LGET, 15, ADD, LD8U, 0, 0, EQZ, IFV,
          CL32, 10, 15, LSET, 29, CL32, 11, 15, LSET, 30, CL32, 12, 15, LSET, 67, CL32, 13, 15, LSET, 65,
          BL, LGET, 20, LGET, 13, GE_S, BR_IF, 1, LGET, 20, I32C, 1, ADD, LSET, 58, L32, 10, 58, LGET, 29, GE_S, BR_IF, 1, INC, 20, BR, 0, EE,
          Z0, 22, LGET, 13, LSET, 23,
          BL,
            LGET, 22, LGET, 23, GE_S, BR_IF, 1, LGET, 22, LGET, 23, ADD, I32C, 1, ADD, I32C, 1, SHR_U, LSET, 24,
            L32, 11, 24, LGET, 30, LT_S, IFV, LGET, 24, LSET, 22, ELSE, LGET, 24, I32C, 1, SUB, LSET, 23, END, BR, 0,
          EE,
          LGET, 22, LSET, 21,
          LGET, 20, LGET, 21, LT_S, IFV, LGET, 20, I32C, 1, ADD, LSET, 25, LGET, 21, LSET, 26,
          ELSE, LGET, 21, I32C, 1, ADD, LSET, 25, LGET, 20, LSET, 26, END,
          LGET, 25, LGET, 26, LE_S, IFV,
            LGET, 26, LGET, 25, SUB, I32C, 2, LE_S, IFV,
              Z0, 41, LGET, 25, LSET, 27,
              BL,
                LGET, 27, LGET, 26, GT_S, BR_IF, 1, LGET, 41, LGET, 65, GE_S, BR_IF, 1,
                L32, 12, 27, LTEE, 42, I32C, 0, GT_S, IFV,
                  LGET, 65, LGET, 41, SUB, LSET, 66, LGET, 42, LGET, 66, LT_S, IFV, LGET, 42, LSET, 66, END,
                  A32, 12, 27, LGET, 42, LGET, 66, SUB, S32, A32, 62, 27, L32, 62, 27, LGET, 66, ADD, S32,
                  LGET, 41, LGET, 66, ADD, LSET, 41,
                END, INC, 27, BR, 0,
              EE,
              Z0, 16, Z0, 38,
              BL,
                LGET, 38, LGET, 41, GE_S, BR_IF, 1, LGET, 16, LGET, 67, GE_S, BR_IF, 1,
                LGET, 29, LGET, 16, ADD, LSET, 58, L16, 1, 58, LTEE, 17, LGET, 7, LE_S, IFV,
                  L8, 9, 17, LTEE, 42, I32C, 1, AND, IFV, LGET, 9, LGET, 17, ADD, LGET, 42, I32C, 4, OR, S8, INC, 38, END,
                END, INC, 16, BR, 0,
              EE,
            ELSE,
              CA32, 44, 19, LGET, 15, S32, CA32, 45, 19, LGET, 25, S32, CA32, 46, 19, LGET, 26, S32, INC, 19, Z0, 16,
              BL,
                LGET, 16, LGET, 67, GE_S, BR_IF, 1,
                LGET, 29, LGET, 16, ADD, LSET, 58, L16, 1, 58, LTEE, 17, LGET, 7, LE_S, IFV,
                  L8, 9, 17, LTEE, 42, I32C, 1, AND, IFV, LGET, 9, LGET, 17, ADD, LGET, 42, I32C, 8, OR, S8, END,
                END, INC, 16, BR, 0,
              EE,
            END,
          END,
        END, INC, 15, BR, 0,
      EE,

      // Step 4: Collect non-empty gaps between consecutive LIS blocks (check cntB[id]==0 directly!)
      Z0, 28, Z0, 15,
      BL,
        LGET, 15, LGET, 13, GT_S, BR_IF, 1,
        LGET, 15, EQZ, IFV, Z0, 29, Z0, 30, ELSE, L32, 10, 15, L32, 59, 15, ADD, LSET, 29, L32, 11, 15, L32, 59, 15, ADD, LSET, 30, END,
        LGET, 15, LGET, 13, EQ, IFV, LGET, 2, LSET, 31, LGET, 4, LSET, 32, ELSE, LGET, 15, I32C, 1, ADD, LSET, 58, L32, 10, 58, LSET, 31, L32, 11, 58, LSET, 32, END,
        LGET, 29, LGET, 31, NE, LGET, 30, LGET, 32, NE, OR, IFV,
          BL, LGET, 29, LGET, 31, GE_S, BR_IF, 1, LGET, 30, LGET, 32, GE_S, BR_IF, 1, L16, 1, 29, L16, 3, 30, NE, BR_IF, 1, INC, 29, INC, 30, BR, 0, EE,
          BL, LGET, 31, LGET, 29, LE_S, BR_IF, 1, LGET, 32, LGET, 30, LE_S, BR_IF, 1, LGET, 31, I32C, 1, SUB, LSET, 22, LGET, 32, I32C, 1, SUB, LSET, 23, L16, 1, 22, L16, 3, 23, NE, BR_IF, 1, LGET, 22, LSET, 31, LGET, 23, LSET, 32, BR, 0, EE,
          LGET, 31, LGET, 29, SUB, LSET, 22, LGET, 32, LGET, 30, SUB, LSET, 23,
          LGET, 22, LGET, 23, OR, IFV,
            LGET, 22, LGET, 23, ADD, IC, 900, GT_S, IFV, IC, -2, RET, END,
            LGET, 22, EQZ, IFV, LGET, 23, LSET, 33,
            ELSE, LGET, 23, EQZ, IFV, LGET, 22, LSET, 33,
            ELSE, LGET, 22, I32C, 1, EQ, LGET, 23, I32C, 1, EQ, AND, IFV, I32C, 2, LSET, 33,
            ELSE, LGET, 1, LGET, 3, LGET, 29, LGET, 31, LGET, 30, LGET, 32, CLD, 19, CALL, 5, LSET, 33,
            END, END, END,
            Z0, 34, Z0, 35, LGET, 29, LSET, 16,
            BL,
              LGET, 16, LGET, 31, GE_S, BR_IF, 1,
              L16, 1, 16, LSET, 17,
              L16, 6, 17, EQZ, IFV, INC, 34, INC, 35,
              ELSE, L8, 9, 17, I32C, 12, AND, IFV, INC, 35, END, END,
              INC, 16, BR, 0,
            EE,
            LGET, 30, LSET, 16,
            BL,
              LGET, 16, LGET, 32, GE_S, BR_IF, 1,
              L16, 3, 16, LTEE, 17, IC, 65534, GE_S, IFV, INC, 34, INC, 35,
              ELSE, L8, 9, 17, I32C, 12, AND, IFV, INC, 35, END, END,
              INC, 16, BR, 0,
            EE,
            CA32, 32, 28, LGET, 29, S32, CA32, 33, 28, LGET, 30, S32, CA32, 34, 28, LGET, 31, S32, CA32, 35, 28, LGET, 32, S32,
            CA32, 36, 28, LGET, 33, S32, CA32, 37, 28, LGET, 34, S32, CA32, 38, 28, LGET, 35, S32,
            CA32, 39, 28, LGET, 15, S32, CA32, 40, 28, LGET, 15, I32C, 1, ADD, S32, INC, 28,
          END,
        END, INC, 15, BR, 0,
      EE,

      LGET, 28, EQZ, IFV, I32C, 0, RET, END,

      // Step 5: Merge tiny adjacent under-guarded gaps
      I32C, 1, LSET, 36,
      BL,
        LGET, 36, EQZ, BR_IF, 1, Z0, 36, Z0, 37, Z0, 15,
        BL,
          LGET, 15, LGET, 28, GE_S, BR_IF, 1,
          BLK, VOID,
            LGET, 37, EQZ, BR_IF, 0, LGET, 37, I32C, 1, SUB, LSET, 38,
            CL32, 36, 38, CL32, 38, 38, SUB, LTEE, 39, I32C, 0, GT_S, IF, I32, LGET, 39, I32C, 1, ADD, I32C, 1, SHR_S, ELSE, I32C, 0, END, LSET, 39,
            CL32, 36, 15, CL32, 38, 15, SUB, LTEE, 40, I32C, 0, GT_S, IF, I32, LGET, 40, I32C, 1, ADD, I32C, 1, SHR_S, ELSE, I32C, 0, END, LSET, 40,
            LGET, 39, LGET, 40, ADD, EQZ, BR_IF, 0,
            CL32, 36, 38, CL32, 36, 15, ADD, IC, 80, GT_S, BR_IF, 0,
            CL32, 34, 15, CL32, 32, 38, SUB, CL32, 35, 15, CL32, 33, 38, SUB, ADD, IC, 240, GT_S, BR_IF, 0,
            Z0, 41, Z0, 42, CL32, 40, 38, LSET, 25, CL32, 39, 15, LSET, 26, LGET, 25, LSET, 27,
            BL, LGET, 27, LGET, 26, GT_S, BR_IF, 1, L32, 62, 27, I32C, 0, GT_S, IFV, I32C, 1, LSET, 42, BR, 2, END, LGET, 41, L32, 12, 27, ADD, LSET, 41, INC, 27, BR, 0, EE,
            LGET, 42, BR_IF, 0, LGET, 41, LGET, 39, LGET, 40, ADD, GE_S, BR_IF, 0,
            CL32, 32, 38, LSET, 29, CL32, 33, 38, LSET, 30, CL32, 34, 15, LSET, 31, CL32, 35, 15, LSET, 32,
            LGET, 1, LGET, 3, LGET, 29, LGET, 31, LGET, 30, LGET, 32, CLD, 19, CALL, 5, LSET, 33,
            LGET, 25, LSET, 27, BL, LGET, 27, LGET, 26, GT_S, BR_IF, 1, A32, 12, 27, I32C, 0, S32, INC, 27, BR, 0, EE,
            CA32, 34, 38, LGET, 31, S32, CA32, 35, 38, LGET, 32, S32, CA32, 40, 38, CL32, 40, 15, S32, CA32, 36, 38, LGET, 33, S32,
            Z0, 34, Z0, 35, LGET, 29, LSET, 16,
            BL, LGET, 16, LGET, 31, GE_S, BR_IF, 1, L16, 1, 16, LSET, 17, L16, 6, 17, EQZ, IFV, INC, 34, INC, 35, ELSE, L8, 9, 17, I32C, 12, AND, IFV, INC, 35, END, END, INC, 16, BR, 0, EE,
            LGET, 30, LSET, 16,
            BL, LGET, 16, LGET, 32, GE_S, BR_IF, 1, L16, 3, 16, LTEE, 17, IC, 65534, GE_S, IFV, INC, 34, INC, 35, ELSE, L8, 9, 17, I32C, 12, AND, IFV, INC, 35, END, END, INC, 16, BR, 0, EE,
            CA32, 37, 38, LGET, 34, S32, CA32, 38, 38, LGET, 35, S32, I32C, 1, LSET, 36, INC, 15, BR, 1,
          END,
          LGET, 37, LGET, 15, NE, IFV,
            CA32, 32, 37, CL32, 32, 15, S32, CA32, 33, 37, CL32, 33, 15, S32, CA32, 34, 37, CL32, 34, 15, S32,
            CA32, 35, 37, CL32, 35, 15, S32, CA32, 36, 37, CL32, 36, 15, S32, CA32, 37, 37, CL32, 37, 15, S32,
            CA32, 38, 37, CL32, 38, 15, S32, CA32, 39, 37, CL32, 39, 15, S32, CA32, 40, 37, CL32, 40, 15, S32,
          END, INC, 37, INC, 15, BR, 0,
        EE, LGET, 37, LSET, 28, BR, 0,
      EE,

      CLD, 42, I32C, 0, LGET, 28, I32C, 2, SHL, MFILL, CLD, 43, I32C, 0, LGET, 28, I32C, 2, SHL, MFILL,
      Z0, 43, Z0, 15, BL, LGET, 15, LGET, 28, GE_S, BR_IF, 1, LGET, 43, CL32, 36, 15, ADD, LSET, 43, INC, 15, BR, 0, EE,

      // Step 6: Reserve disjoint guard anchors
      Z0, 15,
      BL,
        LGET, 15, LGET, 28, GE_S, BR_IF, 1,
        CL32, 36, 15, CL32, 38, 15, SUB, LTEE, 39, I32C, 0, GT_S, IFV,
          LGET, 39, I32C, 1, ADD, I32C, 1, SHR_S, LSET, 39,
          LGET, 15, I32C, 0, GT_S, IFV,
            LGET, 15, I32C, 1, SUB, LSET, 58, CL32, 40, 58, LSET, 25, Z0, 41, CL32, 39, 15, LSET, 27,
            BL,
              LGET, 27, LGET, 25, LT_S, BR_IF, 1, LGET, 41, LGET, 39, GE_S, BR_IF, 1,
              L32, 12, 27, LTEE, 42, I32C, 0, GT_S, IFV,
                LGET, 39, LGET, 41, SUB, LSET, 66, LGET, 42, LGET, 66, LT_S, IFV, LGET, 42, LSET, 66, END,
                A32, 12, 27, LGET, 42, LGET, 66, SUB, S32, A32, 60, 27, L32, 60, 27, LGET, 66, ADD, S32,
                LGET, 41, LGET, 66, ADD, LSET, 41,
              END, DEC, 27, BR, 0,
            EE, CA32, 42, 15, LGET, 41, S32,
          END,
          LGET, 15, LGET, 28, I32C, 1, SUB, LT_S, IFV,
            LGET, 15, I32C, 1, ADD, LSET, 58, CL32, 39, 58, LSET, 26,
            CL32, 36, 58, CL32, 38, 58, SUB, LTEE, 40, I32C, 0, GT_S, IF, I32, LGET, 40, I32C, 1, ADD, I32C, 1, SHR_S, ELSE, I32C, 0, END, LSET, 40,
            Z0, 42, CL32, 40, 15, LSET, 27,
            BL, LGET, 27, LGET, 26, GT_S, BR_IF, 1, LGET, 42, L32, 12, 27, ADD, LSET, 42, INC, 27, BR, 0, EE,
            LGET, 39, LSET, 38,
            LGET, 40, I32C, 0, GT_S, IFV, LGET, 42, LGET, 39, LGET, 40, ADD, LT_S, IFV,
              LGET, 42, LGET, 39, MUL, LGET, 39, LGET, 40, ADD, DIV_S, LTEE, 58, LGET, 38, LT_S, IFV, LGET, 58, LSET, 38, END,
            END, END,
            Z0, 41, CL32, 40, 15, LSET, 27,
            BL,
              LGET, 27, LGET, 26, GT_S, BR_IF, 1, LGET, 41, LGET, 38, GE_S, BR_IF, 1,
              L32, 12, 27, LTEE, 42, I32C, 0, GT_S, IFV,
                LGET, 38, LGET, 41, SUB, LSET, 66, LGET, 42, LGET, 66, LT_S, IFV, LGET, 42, LSET, 66, END,
                A32, 12, 27, LGET, 42, LGET, 66, SUB, S32, A32, 61, 27, L32, 61, 27, LGET, 66, ADD, S32,
                LGET, 41, LGET, 66, ADD, LSET, 41,
              END, INC, 27, BR, 0,
            EE, CA32, 43, 15, LGET, 41, S32,
          END,
        END, INC, 15, BR, 0,
      EE,

      // Step 7: Pair wide non-LIS blocks using DSU nextFree
      LGET, 19, I32C, 0, GT_S, IFV,
        LGET, 13, I32C, 1, ADD, LSET, 41, CA32, 47, 41, LGET, 41, S32, LGET, 13, LSET, 27,
        BL, LGET, 27, I32C, 1, LT_S, BR_IF, 1, L32, 12, 27, I32C, 0, GT_S, IFV, LGET, 27, LSET, 41, END, CA32, 47, 27, LGET, 41, S32, DEC, 27, BR, 0, EE,
        Z0, 15,
        BL,
          LGET, 15, LGET, 19, GE_S, BR_IF, 1,
          CL32, 44, 15, LSET, 18, CL32, 45, 15, LSET, 25, CL32, 46, 15, LSET, 26,
          CL32, 10, 18, LSET, 29, CL32, 12, 18, LSET, 67, CL32, 13, 18, LSET, 65,
          Z0, 38, LGET, 25, LGET, 26, ADD, I32C, 1, SHR_U, LSET, 24, Z0, 22,
          BL,
            LGET, 38, LGET, 65, GE_S, BR_IF, 1,
            LGET, 22, EQZ, IFV, LGET, 24, LSET, 27, ELSE, LGET, 25, LSET, 27, END,
            BL, LGET, 27, LGET, 13, GT_S, BR_IF, 1, L32, 12, 27, I32C, 0, GT_S, BR_IF, 1, CL32, 47, 27, LSET, 27, BR, 0, EE,
            LGET, 22, EQZ, IFV, LGET, 24, LSET, 58, ELSE, LGET, 25, LSET, 58, END,
            BL, LGET, 58, LGET, 27, GE_S, BR_IF, 1, CL32, 47, 58, LSET, 41, CA32, 47, 58, LGET, 27, S32, LGET, 41, LSET, 58, BR, 0, EE,
            LGET, 27, LGET, 26, GT_S, IFV, LGET, 22, I32C, 1, EQ, BR_IF, 2, I32C, 1, LSET, 22, BR, 1, END,
            L32, 12, 27, LSET, 42, LGET, 65, LGET, 38, SUB, LSET, 66, LGET, 42, LGET, 66, LT_S, IFV, LGET, 42, LSET, 66, END,
            A32, 12, 27, LGET, 42, LGET, 66, SUB, LTEE, 42, S32, A32, 62, 27, L32, 62, 27, LGET, 66, ADD, S32,
            LGET, 38, LGET, 66, ADD, LSET, 38,
            LGET, 42, EQZ, IFV, CA32, 47, 27, LGET, 27, I32C, 1, ADD, S32, END, BR, 0,
          EE,
          Z0, 16, Z0, 41,
          BL,
            LGET, 41, LGET, 38, GE_S, BR_IF, 1, LGET, 16, LGET, 67, GE_S, BR_IF, 1,
            LGET, 29, LGET, 16, ADD, LSET, 58, L16, 1, 58, LTEE, 17, LGET, 7, LE_S, IFV,
              L8, 9, 17, LTEE, 42, I32C, 1, AND, IFV, LGET, 9, LGET, 17, ADD, LGET, 42, I32C, 4, OR, S8, INC, 41, END,
            END, INC, 16, BR, 0,
          EE, INC, 15, BR, 0,
        EE,
      END,

      // Step 8: Exact gW[t], globalSlack & Level-1 splits
      Z0, 44, Z0, 15,
      BL,
        LGET, 15, LGET, 28, GE_S, BR_IF, 1,
        CL32, 37, 15, LSET, 34,
        CL32, 38, 15, LGET, 34, GT_S, IFV,
          CL32, 32, 15, LSET, 16, CL32, 34, 15, LSET, 31,
          BL, LGET, 16, LGET, 31, GE_S, BR_IF, 1, L16, 1, 16, LSET, 17, L8, 9, 17, I32C, 4, AND, IFV, INC, 34, END, INC, 16, BR, 0, EE,
          CL32, 33, 15, LSET, 16, CL32, 35, 15, LSET, 32,
          BL, LGET, 16, LGET, 32, GE_S, BR_IF, 1, L16, 3, 16, LTEE, 17, LGET, 7, LE_S, IFV, L8, 9, 17, I32C, 4, AND, IFV, INC, 34, END, END, INC, 16, BR, 0, EE,
        END,
        LGET, 34, CL32, 38, 15, LT_S, IFV,
          CL32, 36, 15, LGET, 34, SUB, LTEE, 39, I32C, 0, GT_S, IF, I32, LGET, 39, I32C, 1, ADD, I32C, 1, SHR_S, ELSE, I32C, 0, END, LSET, 39,
          LGET, 15, I32C, 0, GT_S, IFV,
            CL32, 42, 15, LTEE, 41, LGET, 39, LT_S, IFV,
              LGET, 15, I32C, 1, SUB, LSET, 58, CL32, 40, 58, LSET, 25, CL32, 39, 15, LSET, 27,
              BL,
                LGET, 27, LGET, 25, LT_S, BR_IF, 1, LGET, 41, LGET, 39, GE_S, BR_IF, 1,
                L32, 12, 27, LTEE, 42, I32C, 0, GT_S, IFV,
                  LGET, 39, LGET, 41, SUB, LSET, 66, LGET, 42, LGET, 66, LT_S, IFV, LGET, 42, LSET, 66, END,
                  A32, 12, 27, LGET, 42, LGET, 66, SUB, S32, A32, 60, 27, L32, 60, 27, LGET, 66, ADD, S32,
                  LGET, 41, LGET, 66, ADD, LSET, 41,
                END, DEC, 27, BR, 0,
              EE, CA32, 42, 15, LGET, 41, S32,
            END,
          END,
          LGET, 15, LGET, 28, I32C, 1, SUB, LT_S, IFV,
            CL32, 43, 15, LTEE, 41, LGET, 39, LT_S, IFV,
              LGET, 15, I32C, 1, ADD, LSET, 58, CL32, 39, 58, LSET, 26, CL32, 40, 15, LSET, 27,
              BL,
                LGET, 27, LGET, 26, GT_S, BR_IF, 1, LGET, 41, LGET, 39, GE_S, BR_IF, 1,
                L32, 12, 27, LTEE, 42, I32C, 0, GT_S, IFV,
                  LGET, 39, LGET, 41, SUB, LSET, 66, LGET, 42, LGET, 66, LT_S, IFV, LGET, 42, LSET, 66, END,
                  A32, 12, 27, LGET, 42, LGET, 66, SUB, S32, A32, 61, 27, L32, 61, 27, LGET, 66, ADD, S32,
                  LGET, 41, LGET, 66, ADD, LSET, 41,
                END, INC, 27, BR, 0,
              EE, CA32, 43, 15, LGET, 41, S32,
            END,
          END,
        END,
        CL32, 36, 15, LSET, 33,
        LGET, 15, EQZ, IF, I32, LGET, 33, ELSE, LGET, 34, CL32, 42, 15, I32C, 1, SHL, ADD, END, LSET, 39,
        LGET, 15, LGET, 28, I32C, 1, SUB, EQ, IF, I32, LGET, 33, ELSE, LGET, 34, CL32, 43, 15, I32C, 1, SHL, ADD, END, LSET, 40,
        LGET, 33, LSET, 35,
        LGET, 39, LGET, 35, LT_S, IFV, LGET, 39, LSET, 35, END,
        LGET, 40, LGET, 35, LT_S, IFV, LGET, 40, LSET, 35, END,
        CA32, 41, 15, LGET, 35, S32, LGET, 44, LGET, 35, ADD, LSET, 44, INC, 15, BR, 0,
      EE,

      LGET, 43, LGET, 44, SUB, I32C, 1, SHR_S, I32C, 1, SHL, I32C, 1, ADD, LSET, 45, Z0, 46,
      LGET, 45, LGET, 63, LE_S, IFV,
        Z0, 15,
        BL,
          LGET, 15, LGET, 28, I32C, 1, SUB, GE_S, BR_IF, 1,
          CL32, 40, 15, LSET, 25, LGET, 15, I32C, 1, ADD, LSET, 58, CL32, 39, 58, LSET, 26,
          Z0, 41, LGET, 25, LSET, 27,
          BL, LGET, 27, LGET, 26, GT_S, BR_IF, 1, LGET, 41, L32, 12, 27, ADD, LSET, 41, INC, 27, BR, 0, EE,
          LGET, 41, LGET, 45, GE_S, IFV,
            LGET, 41, I32C, 1, SHR_S, LSET, 42, Z0, 38, LGET, 25, LSET, 27,
            BL,
              LGET, 27, LGET, 26, GT_S, BR_IF, 1,
              L32, 12, 27, LTEE, 66, I32C, 0, GT_S, IFV,
                LGET, 38, LGET, 66, ADD, LGET, 42, GT_S, IFV,
                  L32, 61, 27, L32, 62, 27, ADD, LGET, 42, LGET, 38, SUB, ADD, LSET, 58,
                  LGET, 1, LGET, 9, LGET, 7, L32, 10, 27, L32, 59, 27, LGET, 58, CALL, 11, LSET, 58,
                  CA32, 48, 46, L32, 10, 27, LGET, 58, ADD, S32,
                  CA32, 49, 46, L32, 11, 27, LGET, 58, ADD, S32,
                  CA32, 50, 46, LGET, 15, S32, INC, 46, BR, 3,
                END, LGET, 38, LGET, 66, ADD, LSET, 38,
              END, INC, 27, BR, 0,
            EE,
          END, INC, 15, BR, 0,
        EE,
      END,

      // Step 9: Solve each Level-1 chunk (with Level-2 certified sub-splitting)
      LGET, 0, LGET, 43, CST, 51,
      LGET, 46, EQZ, IFV, LGET, 2, LGET, 4, ADD, IC, 950, GT_S, IFV, IC, -3, RET, END, END,
      Z0, 47, Z0, 48, Z0, 49, Z0, 50,
      BL,
        LGET, 50, LGET, 46, GT_S, BR_IF, 1,
        LGET, 50, LGET, 46, LT_S, IFV,
          CL32, 48, 50, LSET, 51, CL32, 49, 50, LSET, 52, CL32, 50, 50, I32C, 1, ADD, LSET, 53,
        ELSE, LGET, 2, LSET, 51, LGET, 4, LSET, 52, LGET, 28, LSET, 53, END,
        LGET, 53, LGET, 49, SUB, I32C, 2, GE_S, LGET, 51, LGET, 47, SUB, LGET, 52, LGET, 48, SUB, ADD, I32C, 12, GT_S, AND, IFV,
          Z0, 54, LGET, 49, LSET, 15,
          BL, LGET, 15, LGET, 53, GE_S, BR_IF, 1, LGET, 54, CL32, 36, 15, CL32, 41, 15, SUB, ADD, LSET, 54, INC, 15, BR, 0, EE,
          LGET, 54, I32C, 1, SHR_S, I32C, 1, SHL, I32C, 1, ADD, LSET, 55,
          LGET, 47, LSET, 56, LGET, 48, LSET, 57, LGET, 49, LSET, 15,
          BL,
            LGET, 15, LGET, 53, I32C, 1, SUB, GE_S, BR_IF, 1,
            CL32, 40, 15, LSET, 25, LGET, 15, I32C, 1, ADD, LSET, 58, CL32, 39, 58, LSET, 26,
            Z0, 41, LGET, 25, LSET, 27,
            BL, LGET, 27, LGET, 26, GT_S, BR_IF, 1, LGET, 41, L32, 12, 27, ADD, LSET, 41, INC, 27, BR, 0, EE,
            LGET, 41, LGET, 55, GE_S, IFV,
              LGET, 41, I32C, 1, SHR_S, LSET, 42, Z0, 38, LGET, 25, LSET, 27,
              BL,
                LGET, 27, LGET, 26, GT_S, BR_IF, 1,
                L32, 12, 27, LTEE, 66, I32C, 0, GT_S, IFV,
                  LGET, 38, LGET, 66, ADD, LGET, 42, GT_S, IFV,
                    L32, 61, 27, L32, 62, 27, ADD, LGET, 42, LGET, 38, SUB, ADD, LSET, 58,
                    LGET, 1, LGET, 9, LGET, 7, L32, 10, 27, L32, 59, 27, LGET, 58, CALL, 11, LSET, 58,
                    L32, 10, 27, LGET, 58, ADD, LSET, 29, L32, 11, 27, LGET, 58, ADD, LSET, 30,
                    LGET, 0, LGET, 56, LGET, 29, LGET, 56, SUB, LGET, 57, LGET, 30, LGET, 57, SUB, CALL, 10,
                    I32C, 0, LT_S, IFV, IC, -4, RET, END,
                    LGET, 29, I32C, 1, ADD, LSET, 56, LGET, 30, I32C, 1, ADD, LSET, 57, BR, 3,
                  END, LGET, 38, LGET, 66, ADD, LSET, 38,
                END, INC, 27, BR, 0,
              EE,
            END, INC, 15, BR, 0,
          EE,
          LGET, 0, LGET, 56, LGET, 51, LGET, 56, SUB, LGET, 57, LGET, 52, LGET, 57, SUB, CALL, 10, I32C, 0, LT_S, IFV, IC, -4, RET, END,
        ELSE,
          LGET, 0, LGET, 47, LGET, 51, LGET, 47, SUB, LGET, 48, LGET, 52, LGET, 48, SUB, CALL, 10, I32C, 0, LT_S, IFV, IC, -4, RET, END,
        END,
        LGET, 50, LGET, 46, LT_S, IFV, LGET, 51, I32C, 1, ADD, LSET, 47, LGET, 52, I32C, 1, ADD, LSET, 48, LGET, 53, LSET, 49, END,
        INC, 50, BR, 0,
      EE, CLD, 31,
    ]],
  ];

  const TYPES = [
    [[I32, I32, I32], [I32]],
    [[I32, I32, I32], [I32]],
    [[I32, I32, I32, I32, I32], [I32]],
    [[I32, I32, I32, I32, I32, I32, I32], [I32]],
    [[I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32], [I32]],
    [[I32, I32, I32, I32, I32, I32, I32], [I32]],
    [[I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32], [I32]],
    [[I32, I32], [I32]],
    [[I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32, I32], [I32]],
    [[I32, I32, I32, I32, I32], []],
    [[I32, I32, I32, I32, I32], [I32]],
    [[I32, I32, I32, I32, I32, I32], [I32]],
    [[I32], [I32]],
  ];
  const EXPORTS = [
    ['eqBytes', 0], ['scanLines', 1], ['scanJsonRawSimd', 2],
    ['trimPreSuf', 3], ['internMiddle', 4], ['formatPatch', 8], ['solveCertifiedWasm', 12],
  ];

  const out = new Uint8Array(24576);
  const sec = new Uint8Array(22528);
  const fn = new Uint8Array(10240);
  let p = 8;
  out[0] = 0; out[1] = 0x61; out[2] = 0x73; out[3] = 0x6d; out[4] = 1;
  const pushSec = (id, len) => { out[p++] = id; p = writeUleb(out, p, len); out.set(sec.subarray(0, len), p); p += len; };
  const writeStr = (u, pos, s) => { pos = writeUleb(u, pos, s.length); for (let i = 0; i < s.length; i++) u[pos++] = s.charCodeAt(i); return pos; };

  let sp = writeUleb(sec, 0, TYPES.length);
  for (let i = 0; i < TYPES.length; i++) {
    const [ps, rs] = TYPES[i];
    sec[sp++] = 0x60; sp = writeUleb(sec, sp, ps.length);
    for (let j = 0; j < ps.length; j++) sec[sp++] = ps[j];
    sp = writeUleb(sec, sp, rs.length);
    for (let j = 0; j < rs.length; j++) sec[sp++] = rs[j];
  }
  pushSec(1, sp);

  sp = 0; sec[sp++] = 1; sp = writeStr(sec, sp, 'env'); sp = writeStr(sec, sp, 'mem');
  sec[sp++] = 2; sec[sp++] = 1; sp = writeUleb(sec, sp, 320); sp = writeUleb(sec, sp, 8192);
  pushSec(2, sp);

  sp = writeUleb(sec, 0, FUNCS.length);
  for (let i = 0; i < FUNCS.length; i++) sec[sp++] = i;
  pushSec(3, sp);

  sp = writeUleb(sec, 0, EXPORTS.length);
  for (let i = 0; i < EXPORTS.length; i++) { sp = writeStr(sec, sp, EXPORTS[i][0]); sec[sp++] = 0; sec[sp++] = EXPORTS[i][1]; }
  pushSec(7, sp);

  sp = writeUleb(sec, 0, FUNCS.length);
  for (let i = 0; i < FUNCS.length; i++) {
    const [locals, ops] = FUNCS[i];
    let fp = writeUleb(fn, 0, locals.length);
    for (let j = 0; j < locals.length; j++) { fp = writeUleb(fn, fp, locals[j][0]); fn[fp++] = locals[j][1]; }
    fp = decodeOps(ops, fn, fp);
    fn[fp++] = END;
    sp = writeUleb(sec, sp, fp); sec.set(fn.subarray(0, fp), sp); sp += fp;
  }
  pushSec(10, sp);
  return out.subarray(0, p);
}

let wasmCore = null;
export function getWasmCore() {
  if (wasmCore !== null) return wasmCore;
  const memory = new WebAssembly.Memory({ initial: 320, maximum: 8192 });
  const mod = new WebAssembly.Module(buildWasmBinary());
  const inst = new WebAssembly.Instance(mod, { env: { mem: memory } });
  wasmCore = { memory, exports: inst.exports };
  return wasmCore;
}

// ============================================================================
// Cached WASM memory views & JS scratch buffers
// ============================================================================

let scratchStartsA = new Int32Array(4096);
let scratchEndsA = new Int32Array(4096);
let scratchStartsB = new Int32Array(4096);
let scratchEndsB = new Int32Array(4096);
let scratchOpKind = new Uint8Array(512);
let scratchOpX = new Int32Array(512);
let scratchOpY = new Int32Array(512);

let cachedBuf = null;
let cachedNodeBuf = null;
let cachedI32 = null;
let cachedU16 = null;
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
    cachedU16 = new Uint16Array(cachedBuf);
    cachedU8 = new Uint8Array(cachedBuf);
  }
  return wasmCore.exports;
}

function align8(x) { return (x + 7) & ~7; }
function ensureI32(arr, need) { if (arr.length >= need) return arr; let cap = arr.length || 64; while (cap < need) cap <<= 1; return new Int32Array(cap); }
function ensureU8(arr, need) { if (arr.length >= need) return arr; let cap = arr.length || 64; while (cap < need) cap <<= 1; return new Uint8Array(cap); }

function u16AToSignedI32(u16, start, len, cntBBase) {
  const out = new Int32Array(len);
  for (let i = 0; i < len; i++) {
    const v = u16[start + i];
    out[i] = u16[cntBBase + v] === 0 ? -1 : v;
  }
  return out;
}

function u16BToSignedI32(u16, start, len) {
  const out = new Int32Array(len);
  for (let i = 0; i < len; i++) {
    const v = u16[start + i];
    out[i] = v >= 65534 ? -2 : v;
  }
  return out;
}

// ============================================================================
// Core WASM solver + formatter (L2-resident 4096-slot fast path + auto retry)
// ============================================================================

function runCertifiedSlotPass(wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntA, pCntB, maxId, prefix, scratchBase, pChO, pChP, pChDels, pChIns, maxSlots) {
  const rSlots = maxSlots + 4;
  const pPosB = scratchBase;
  const pFlags = align8(pPosB + (maxId + 4) * 2);
  const pUA = align8(pFlags + maxId + 16);
  const pUB = align8(pUA + rSlots * 4);
  const pUSpan = align8(pUB + rSlots * 4);
  const pUW = align8(pUSpan + rSlots * 4);
  const pUPrev = align8(pUW + rSlots * 4);
  const pUInLis = align8(pUPrev + rSlots * 4);
  const pFrontB = align8(pUInLis + rSlots + 16);
  const pFrontW = align8(pFrontB + rSlots * 4);
  const pFrontRun = align8(pFrontW + rSlots * 4);
  const pRunA = align8(pFrontRun + rSlots * 4);
  const pRunB = align8(pRunA + rSlots * 4);
  const pRunSpan = align8(pRunB + rSlots * 4);
  const pRunW = align8(pRunSpan + rSlots * 4);
  const pRunFree = align8(pRunW + rSlots * 4);
  const pRunLG = align8(pRunFree + rSlots * 4);
  const pRunRG = align8(pRunLG + rSlots * 4);
  const pRunPair = align8(pRunRG + rSlots * 4);
  const pSmallV = align8(pRunPair + rSlots * 4);
  const pChunkVP = align8(pSmallV + 8192);
  const pChunkVC = align8(pChunkVP + 8192);
  const pChunkOff = align8(pChunkVC + 8192);
  const pOpKind = align8(pChunkOff + 4096);
  const pOpX = align8(pOpKind + 2048);
  const pOpY = align8(pOpX + 4096);
  const pGX0 = align8(pOpY + 4096);
  const pGY0 = align8(pGX0 + rSlots * 4);
  const pGX1 = align8(pGY0 + rSlots * 4);
  const pGY1 = align8(pGX1 + rSlots * 4);
  const pGC = align8(pGY1 + rSlots * 4);
  const pGU = align8(pGC + rSlots * 4);
  const pGPot = align8(pGU + rSlots * 4);
  const pGLAnc = align8(pGPot + rSlots * 4);
  const pGRAnc = align8(pGLAnc + rSlots * 4);
  const pGW = align8(pGRAnc + rSlots * 4);
  const pTakeL = align8(pGW + rSlots * 4);
  const pTakeR = align8(pTakeL + rSlots * 4);
  const pWideRun = align8(pTakeR + rSlots * 4);
  const pWideLo = align8(pWideRun + rSlots * 4);
  const pWideHi = align8(pWideLo + rSlots * 4);
  const pNextFree = align8(pWideHi + rSlots * 4);
  const pSplitA = align8(pNextFree + rSlots * 4);
  const pSplitB = align8(pSplitA + rSlots * 4);
  const pSplitG = align8(pSplitB + rSlots * 4);
  const pChunkTr = align8(pSplitG + rSlots * 4);
  ensureWasmMem(align8(pChunkTr + 2048 * 1024));

  const i32 = cachedI32;
  const cb = pCtx >> 2;
  i32[cb + 0] = pAIdsMid; i32[cb + 1] = midN;      i32[cb + 2] = pBIdsMid;  i32[cb + 3] = midM;
  i32[cb + 4] = pCntA;    i32[cb + 5] = pCntB;     i32[cb + 6] = maxId;     i32[cb + 7] = prefix;
  i32[cb + 8] = pPosB;    i32[cb + 9] = pFlags;    i32[cb + 10] = pUA;      i32[cb + 11] = pUB;
  i32[cb + 12] = pUSpan;  i32[cb + 13] = pUW;      i32[cb + 14] = pUPrev;   i32[cb + 15] = pUInLis;
  i32[cb + 16] = pFrontB; i32[cb + 17] = pFrontW;  i32[cb + 18] = pFrontRun; i32[cb + 19] = pSmallV;
  i32[cb + 20] = pChunkVP; i32[cb + 21] = pChunkVC; i32[cb + 22] = pChunkOff; i32[cb + 23] = pOpKind;
  i32[cb + 24] = pOpX;    i32[cb + 25] = pOpY;     i32[cb + 26] = pChunkTr; i32[cb + 27] = pChO;
  i32[cb + 28] = pChP;    i32[cb + 29] = pChDels;  i32[cb + 30] = pChIns;   i32[cb + 31] = 0;
  i32[cb + 32] = pGX0;    i32[cb + 33] = pGY0;     i32[cb + 34] = pGX1;     i32[cb + 35] = pGY1;
  i32[cb + 36] = pGC;     i32[cb + 37] = pGU;      i32[cb + 38] = pGPot;    i32[cb + 39] = pGLAnc;
  i32[cb + 40] = pGRAnc;  i32[cb + 41] = pGW;      i32[cb + 42] = pTakeL;   i32[cb + 43] = pTakeR;
  i32[cb + 44] = pWideRun; i32[cb + 45] = pWideLo; i32[cb + 46] = pWideHi;  i32[cb + 47] = pNextFree;
  i32[cb + 48] = pSplitA; i32[cb + 49] = pSplitB;  i32[cb + 50] = pSplitG;
  i32[cb + 53] = pRunA;   i32[cb + 54] = pRunB;    i32[cb + 55] = pRunSpan; i32[cb + 56] = pRunW;
  i32[cb + 57] = pRunFree; i32[cb + 58] = pRunLG;  i32[cb + 59] = pRunRG;   i32[cb + 60] = pRunPair;
  i32[cb + 61] = maxSlots;

  return wasm.solveCertifiedWasm(pCtx);
}

function solveInternedAndFormatWasm(
  wasm, pCtx,
  ptrA, pStartsA, n, ptrB, pStartsB, m,
  prefix, midN, midM, maxId,
  pAIdsMid, pBIdsMid, pCntA, pCntB,
  workBase, jsonMode, oldBareIdx, newBareIdx, directOutPtr, directOutCap,
) {
  const saBase = pStartsA >> 2;
  const sbBase = pStartsB >> 2;
  const minMid = midN < midM ? midN : midM;

  const maxCh = midN + midM + 4;
  const pChO = workBase;
  const pChP = align8(pChO + maxCh * 4);
  const pChDels = align8(pChP + maxCh * 4);
  const pChIns = align8(pChDels + maxCh * 4);
  const scratchBase = align8(pChIns + maxCh * 4);

  let numCh = 0;
  if (midN === 0 && midM === 0) {
    numCh = 0;
  } else if (midN === 0) {
    ensureWasmMem(scratchBase);
    cachedI32[pChO >> 2] = prefix; cachedI32[pChP >> 2] = prefix;
    cachedI32[pChDels >> 2] = 0; cachedI32[pChIns >> 2] = midM;
    numCh = 1;
  } else if (midM === 0) {
    ensureWasmMem(scratchBase);
    cachedI32[pChO >> 2] = prefix; cachedI32[pChP >> 2] = prefix;
    cachedI32[pChDels >> 2] = midN; cachedI32[pChIns >> 2] = 0;
    numCh = 1;
  } else {
    const fastSlots = minMid < 4096 ? minMid + 4 : 4096;
    numCh = runCertifiedSlotPass(wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntA, pCntB, maxId, prefix, scratchBase, pChO, pChP, pChDels, pChIns, fastSlots);
    if (numCh === -5) {
      numCh = runCertifiedSlotPass(wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntA, pCntB, maxId, prefix, scratchBase, pChO, pChP, pChDels, pChIns, minMid + 4);
    }
    const i32 = cachedI32;
    const cb = pCtx >> 2;
    if (numCh < 0) {
      const upperBound = i32[cb + 51] > 0 ? i32[cb + 51] : midN + midM;
      const subA = u16AToSignedI32(cachedU16, pAIdsMid >> 1, midN, pCntB >> 1);
      const subB = u16BToSignedI32(cachedU16, pBIdsMid >> 1, midM);
      const tmpChanges = myersExactPrunedJs(subA, midN, subB, midM, upperBound);
      const chOB = pChO >> 2, chPB = pChP >> 2, chDB = pChDels >> 2, chIB = pChIns >> 2;
      numCh = tmpChanges.length;
      for (let k = 0; k < numCh; k++) {
        const tc = tmpChanges[k];
        i32[chOB + k] = prefix + tc.o; i32[chPB + k] = prefix + tc.p;
        i32[chDB + k] = tc.dels; i32[chIB + k] = tc.ins;
      }
    } else if (i32[cb + 52] !== 0) {
      const aBase = pAIdsMid >> 1, bBase = pBIdsMid >> 1, cntBBase = pCntB >> 1;
      const chOB = pChO >> 2, chPB = pChP >> 2, chDB = pChDels >> 2, chIB = pChIns >> 2;
      const mergedO = [], mergedP = [], mergedD = [], mergedI = [];
      const pushMerged = (o, p, dels, ins) => {
        const len = mergedO.length;
        if (len > 0 && mergedO[len - 1] + mergedD[len - 1] === o && mergedP[len - 1] + mergedI[len - 1] === p) {
          mergedD[len - 1] += dels; mergedI[len - 1] += ins;
        } else {
          mergedO.push(o); mergedP.push(p); mergedD.push(dels); mergedI.push(ins);
        }
      };
      for (let k = 0; k < numCh; k++) {
        const d = i32[chDB + k], ins = i32[chIB + k];
        if (d < 0 || ins < 0) {
          const baseA = i32[chOB + k], baseB = i32[chPB + k], cn = -d, cm = -ins;
          const subA = u16AToSignedI32(cachedU16, aBase + baseA, cn, cntBBase);
          const subB = u16BToSignedI32(cachedU16, bBase + baseB, cm);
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
        i32[chOB + k] = mergedO[k]; i32[chPB + k] = mergedP[k];
        i32[chDB + k] = mergedD[k]; i32[chIB + k] = mergedI[k];
      }
    }
  }

  const i32 = cachedI32;
  const pHunkBounds = scratchBase;
  const totalCaseBytes = (i32[saBase + n] - i32[saBase]) + (i32[sbBase + m] - i32[sbBase]) + (n + m) * 8 + numCh * 80 + 4096;
  let useDirect = directOutPtr > 0 && directOutCap >= totalCaseBytes;
  let maxOutBytes = totalCaseBytes;
  if (!useDirect) {
    let hunkRawBytes = 0, hunkLines = 0;
    const chOB = pChO >> 2, chPB = pChP >> 2, chDB = pChDels >> 2, chIB = pChIns >> 2;
    for (let k = 0; k < numCh; k++) {
      const o = i32[chOB + k], p = i32[chPB + k], d = i32[chDB + k], ins = i32[chIB + k];
      const o0 = o > CONTEXT ? o - CONTEXT : 0;
      const o1 = o + d + CONTEXT < n ? o + d + CONTEXT : n;
      hunkRawBytes += (i32[saBase + o1] - i32[saBase + o0]) + (i32[sbBase + p + ins] - i32[sbBase + p]);
      hunkLines += (o1 - o0) + ins;
    }
    maxOutBytes = hunkRawBytes + hunkLines * 8 + numCh * 80 + 4096;
    useDirect = directOutPtr > 0 && directOutCap >= maxOutBytes;
  }
  const pOut = useDirect ? directOutPtr : align8(pHunkBounds + (maxCh * 2 + 4) * 4);
  ensureWasmMem(useDirect ? align8(pHunkBounds + (maxCh * 2 + 4) * 4) : align8(pOut + maxOutBytes));

  const outLen = wasm.formatPatch(
    ptrA, pStartsA, n, ptrB, pStartsB, m,
    pChO, pChP, pChDels, pChIns, numCh,
    pOut, pHunkBounds, jsonMode ? 1 : 0, oldBareIdx, newBareIdx,
  );
  return { pOut, outLen, usedDirect: useDirect };
}

// ============================================================================
// WASM-accelerated fast path for run({ old, new })
// ============================================================================

function runWasmAscii(oldText, newText) {
  const lenA = oldText.length, lenB = newText.length;
  const pCtx = 64, pMeta = 320, ptrA = 384;
  const ptrB = align8(ptrA + lenA + 16);
  const pStartsA = align8(ptrB + lenB + 16);
  const wasm = ensureWasmMem(Math.max(pStartsA + (lenA + lenB + 64) * 4, 20 * 1024 * 1024));

  if (cachedNodeBuf.write(oldText, ptrA, lenA + 4, 'utf8') !== lenA ||
      cachedNodeBuf.write(newText, ptrB, lenB + 4, 'utf8') !== lenB) return null;

  const n = wasm.scanLines(ptrA, lenA, pStartsA);
  const pStartsB = align8(pStartsA + (n + 2) * 4);
  const m = wasm.scanLines(ptrB, lenB, pStartsB);
  const prefix = wasm.trimPreSuf(ptrA, pStartsA, n, ptrB, pStartsB, m, pMeta);
  const suffix = cachedI32[pMeta >> 2];

  const midN = n - prefix - suffix, midM = m - prefix - suffix;
  if (midN >= 65530 || midM >= 65530) return null;

  let htSize = 64;
  const minHt = midN + (midN >> 2) + 16;
  while (htSize < minHt) htSize <<= 1;

  const pAIds = align8(pStartsB + (m + 2) * 4);
  const pBIds = align8(pAIds + (midN + 4) * 2);
  const pCntA = align8(pBIds + (midM + 4) * 2);
  const pCntB = align8(pCntA + (midN + 4) * 2);
  const workBase = align8(pCntB + (midN + 4) * 2);
  const pHt = workBase;
  const pFirstPosA = align8(pHt + htSize * 4);
  ensureWasmMem(align8(pFirstPosA + (midN + 4) * 2));

  let maxId = 0;
  if (midN > 0 && midM > 0) {
    maxId = wasm.internMiddle(ptrA, pStartsA, ptrB, pStartsB, prefix, midN, midM, htSize, pHt, pAIds, pBIds, pCntA, pCntB, pFirstPosA);
  }
  const oldBare = n > 0 && cachedU8[ptrA + lenA - 1] !== 10 ? n - 1 : -1;
  const newBare = m > 0 && cachedU8[ptrB + lenB - 1] !== 10 ? m - 1 : -1;

  const res = solveInternedAndFormatWasm(
    wasm, pCtx, ptrA, pStartsA, n, ptrB, pStartsB, m,
    prefix, midN, midM, maxId, pAIds, pBIds, pCntA, pCntB,
    workBase, false, oldBare, newBare, 0, 0,
  );
  if (res === null) return null;
  return cachedNodeBuf.toString('latin1', res.pOut, res.pOut + res.outLen);
}

// ============================================================================
// Zero-JSON.parse / Zero-JSON.stringify WASM fast path for cases.json buffers
// ============================================================================

function skipWs(buf, pos, end) {
  while (pos < end) { const b = buf[pos]; if (b === 32 || b === 10 || b === 13 || b === 9) pos++; else break; }
  return pos;
}

function skipJsonString(buf, pos, end) {
  if (pos >= end || buf[pos] !== 34) return -1;
  pos++;
  while (pos < end) {
    const b = buf[pos++];
    if (b === 34) return pos;
    if (b === 92) { if (pos >= end) return -1; pos++; }
    else if (b < 32) return -1;
  }
  return -1;
}

function skipJsonValue(buf, pos, end) {
  pos = skipWs(buf, pos, end);
  if (pos >= end) return -1;
  const b = buf[pos];
  if (b === 34) return skipJsonString(buf, pos, end);
  if (b === 123) {
    pos = skipWs(buf, pos + 1, end);
    if (pos < end && buf[pos] === 125) return pos + 1;
    while (pos < end) {
      pos = skipJsonString(buf, pos, end); if (pos < 0) return -1;
      pos = skipWs(buf, pos, end); if (pos >= end || buf[pos] !== 58) return -1;
      pos = skipJsonValue(buf, pos + 1, end); if (pos < 0) return -1;
      pos = skipWs(buf, pos, end); if (pos >= end) return -1;
      if (buf[pos] === 44) { pos = skipWs(buf, pos + 1, end); continue; }
      if (buf[pos] === 125) return pos + 1;
      return -1;
    }
    return -1;
  }
  if (b === 91) {
    pos = skipWs(buf, pos + 1, end);
    if (pos < end && buf[pos] === 93) return pos + 1;
    while (pos < end) {
      pos = skipJsonValue(buf, pos, end); if (pos < 0) return -1;
      pos = skipWs(buf, pos, end); if (pos >= end) return -1;
      if (buf[pos] === 44) { pos = skipWs(buf, pos + 1, end); continue; }
      if (buf[pos] === 93) return pos + 1;
      return -1;
    }
    return -1;
  }
  while (pos < end) {
    const c = buf[pos];
    if (c === 44 || c === 125 || c === 93 || c === 32 || c === 10 || c === 13 || c === 9) break;
    pos++;
  }
  return pos;
}

function matchKey(buf, pos, end, key) {
  const klen = key.length;
  if (pos + klen + 2 > end || buf[pos] !== 34 || buf[pos + klen + 1] !== 34) return -1;
  for (let i = 0; i < klen; i++) if (buf[pos + 1 + i] !== key.charCodeAt(i)) return -1;
  return pos + klen + 2;
}

function runCasesJsonInWasm(wasm, pRaw, rawLen) {
  const pCtx = 64, pMeta = 320;
  const pOutArr = align8(pRaw + rawLen + 64);
  const outArrCap = Math.max(Math.min(rawLen, 4 * 1024 * 1024) + 1048576, 2 * 1024 * 1024);
  const slotMax = 65530;
  const pStarts0 = align8(pOutArr + outArrCap);
  const pStarts1 = align8(pStarts0 + (slotMax + 6) * 4);
  const pAIds = align8(pStarts1 + (slotMax + 6) * 4);
  const pBIds = align8(pAIds + (slotMax + 6) * 2);
  const pCntA = align8(pBIds + (slotMax + 6) * 2);
  const pCntB = align8(pCntA + (slotMax + 6) * 2);
  const workBase0 = align8(pCntB + (slotMax + 6) * 2);

  ensureWasmMem(Math.max(workBase0 + 2 * 1024 * 1024, 20 * 1024 * 1024));
  let rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);

  let pos = skipWs(rawBuf, 0, rawLen);
  if (pos >= rawLen || rawBuf[pos] !== 91) return null;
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

  writeByte(91);
  let caseIdx = 0;
  const metaBase = pMeta >> 2;

  while (pos < rawLen) {
    if (rawBuf[pos] !== 123) return null;
    pos = skipWs(rawBuf, pos + 1, rawLen);

    let gotOld = false, gotNew = false, pStartsA = 0, pStartsB = 0;
    let n = 0, bareA = 0, m = 0, bareB = 0, nextSlot = 0;

    while (pos < rawLen && rawBuf[pos] !== 125) {
      const kAfterInput = matchKey(rawBuf, pos, rawLen, 'input');
      if (kAfterInput >= 0) {
        pos = skipWs(rawBuf, kAfterInput, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
        pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 123) return null;
        pos = skipWs(rawBuf, pos + 1, rawLen);

        while (pos < rawLen && rawBuf[pos] !== 125) {
          const kOld = matchKey(rawBuf, pos, rawLen, 'old');
          const kNew = kOld < 0 ? matchKey(rawBuf, pos, rawLen, 'new') : -1;
          if (kOld >= 0 || kNew >= 0) {
            pos = skipWs(rawBuf, kOld >= 0 ? kOld : kNew, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 34) return null;
            const slotPtr = nextSlot === 0 ? pStarts0 : pStarts1;
            nextSlot ^= 1;
            cachedI32[metaBase] = slotMax;
            const count = wasm.scanJsonRawSimd(pRaw, pos, rawLen, slotPtr, pMeta);
            if (count < 0) return null;
            pos = cachedI32[metaBase];
            const bare = cachedI32[metaBase + 1];
            if (kOld >= 0) { pStartsA = slotPtr; n = count; bareA = bare; gotOld = true; }
            else { pStartsB = slotPtr; m = count; bareB = bare; gotNew = true; }
          } else {
            const kEnd = skipJsonString(rawBuf, pos, rawLen); if (kEnd < 0) return null;
            for (let q = pos + 1; q < kEnd - 1; q++) if (rawBuf[q] === 92) return null;
            pos = skipWs(rawBuf, kEnd, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipJsonValue(rawBuf, pos + 1, rawLen); if (pos < 0) return null;
          }
          pos = skipWs(rawBuf, pos, rawLen);
          if (pos < rawLen && rawBuf[pos] === 44) { pos = skipWs(rawBuf, pos + 1, rawLen); continue; }
          if (pos < rawLen && rawBuf[pos] === 125) break;
          return null;
        }
        if (pos >= rawLen || rawBuf[pos] !== 125) return null;
        pos++;
      } else {
        const kEnd = skipJsonString(rawBuf, pos, rawLen); if (kEnd < 0) return null;
        for (let q = pos + 1; q < kEnd - 1; q++) if (rawBuf[q] === 92) return null;
        pos = skipWs(rawBuf, kEnd, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
        pos = skipJsonValue(rawBuf, pos + 1, rawLen); if (pos < 0) return null;
      }

      pos = skipWs(rawBuf, pos, rawLen);
      if (pos < rawLen && rawBuf[pos] === 44) { pos = skipWs(rawBuf, pos + 1, rawLen); continue; }
      if (pos < rawLen && rawBuf[pos] === 125) break;
      return null;
    }

    if (pos >= rawLen || rawBuf[pos] !== 125 || !gotOld || !gotNew) return null;
    pos++;

    if (caseIdx > 0) writeByte(44);

    const prefix = wasm.trimPreSuf(pRaw, pStartsA, n, pRaw, pStartsB, m, pMeta);
    const suffix = cachedI32[metaBase];
    if (prefix === n && prefix === m) {
      writeAscii(`"${FORMAT} old=${n} new=${n} hunks=0 deleted=0 inserted=0\\n"`);
    } else {
      const midN = n - prefix - suffix, midM = m - prefix - suffix;
      if (midN >= 65530 || midM >= 65530) return null;

      let htSize = 64;
      const minHt = midN + (midN >> 2) + 16;
      while (htSize < minHt) htSize <<= 1;

      const pHt = workBase0;
      const pFirstPosA = align8(pHt + htSize * 4);
      ensureWasmMem(align8(pFirstPosA + (midN + 4) * 2));

      let maxId = 0;
      if (midN > 0 && midM > 0) {
        maxId = wasm.internMiddle(pRaw, pStartsA, pRaw, pStartsB, prefix, midN, midM, htSize, pHt, pAIds, pBIds, pCntA, pCntB, pFirstPosA);
      }

      const res = solveInternedAndFormatWasm(
        wasm, pCtx, pRaw, pStartsA, n, pRaw, pStartsB, m,
        prefix, midN, midM, maxId, pAIds, pBIds, pCntA, pCntB,
        workBase0, true, bareA ? n - 1 : -1, bareB ? m - 1 : -1,
        pOutArr + outCursor, outArrCap - outCursor,
      );
      if (res === null) return null;
      rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);
      if (res.usedDirect) {
        outCursor += res.outLen;
      } else {
        if (flushedChunks === null) flushedChunks = [];
        if (outCursor > 0) { flushedChunks.push(cachedU8.slice(pOutArr, pOutArr + outCursor)); outCursor = 0; }
        flushedChunks.push(cachedU8.slice(res.pOut, res.pOut + res.outLen));
      }
    }

    caseIdx++;
    pos = skipWs(rawBuf, pos, rawLen);
    if (pos < rawLen && rawBuf[pos] === 44) { pos = skipWs(rawBuf, pos + 1, rawLen); continue; }
    if (pos < rawLen && rawBuf[pos] === 93) { pos = skipWs(rawBuf, pos + 1, rawLen); if (pos !== rawLen) return null; break; }
    return null;
  }

  writeByte(93);
  if (flushedChunks === null) return cachedU8.subarray(pOutArr, pOutArr + outCursor);
  if (outCursor > 0) flushedChunks.push(cachedU8.slice(pOutArr, pOutArr + outCursor));
  return Buffer.concat(flushedChunks);
}

export function runCasesJsonBuffer(rawBuf) {
  const rawLen = rawBuf.length, pRaw = 384;
  const wasm = ensureWasmMem(Math.max(pRaw + rawLen + 64, 20 * 1024 * 1024));
  cachedU8.set(rawBuf, pRaw);
  return runCasesJsonInWasm(wasm, pRaw, rawLen);
}

export function runCasesJsonFile(filePath) {
  const fd = openSync(filePath, 'r');
  let rawLen = 0, wasm;
  const pRaw = 384;
  try {
    rawLen = fstatSync(fd).size;
    wasm = ensureWasmMem(Math.max(pRaw + rawLen + 64, 20 * 1024 * 1024));
    let got = 0;
    while (got < rawLen) {
      const n = readSync(fd, cachedU8, pRaw + got, rawLen - got, got);
      if (n <= 0) break;
      got += n;
    }
    if (got !== rawLen) return null;
  } finally { closeSync(fd); }
  return runCasesJsonInWasm(wasm, pRaw, rawLen);
}

// ============================================================================
// Pure-JS exact pruned Myers & UTF-16 fallback
// ============================================================================

function myersExactPrunedJs(aIds, n, bIds, m, upperBound) {
  if (n === 0 && m === 0) return [];
  if (n === 0) return [{ o: 0, p: 0, dels: 0, ins: m }];
  if (m === 0) return [{ o: 0, p: 0, dels: n, ins: 0 }];

  const unmA = new Int32Array(n + 1);
  for (let i = n - 1, acc = 0; i >= 0; i--) { if (aIds[i] < 0) acc++; unmA[i] = acc; }
  const unmB = new Int32Array(m + 1);
  for (let j = m - 1, acc = 0; j >= 0; j--) { if (bIds[j] < 0) acc++; unmB[j] = acc; }

  const maxEdit = Math.min(n + m, upperBound);
  const offset = maxEdit + 1, size = 2 * maxEdit + 3;
  let VPrev = new Int32Array(size), VCurr = new Int32Array(size);
  VPrev.fill(-1); VCurr.fill(-1);

  const traceKLo = new Int32Array(maxEdit + 1), traceOff = new Int32Array(maxEdit + 1);
  let traceCap = Math.max(65536, maxEdit * 64), traceBuf = new Int32Array(traceCap), traceLen = 0;

  let x0 = 0;
  while (x0 < n && x0 < m && aIds[x0] === bIds[x0]) x0++;
  if (x0 >= n && x0 >= m) return [];

  VPrev[offset] = x0; traceKLo[0] = 0; traceOff[0] = 0; traceBuf[0] = x0; traceLen = 1;
  let prevKLo = 0, prevKHi = 0, finalD = -1;
  const delta = n - m;

  for (let d = 1; d <= maxEdit; d++) {
    const remBudget = upperBound - d;
    let kLo = Math.max(prevKLo - 1, delta - remBudget);
    let kHi = Math.min(prevKHi + 1, delta + remBudget);
    if (((kLo ^ d) & 1) !== 0) kLo++;
    if (((kHi ^ d) & 1) !== 0) kHi--;
    if (kLo > kHi) break;

    let nextLo = 1e9, nextHi = -1e9;
    for (let k = kLo; k <= kHi; k += 2) {
      const idx = offset + k;
      const remX = k - 1 >= prevKLo && k - 1 <= prevKHi ? VPrev[idx - 1] : -1;
      const addX = k + 1 >= prevKLo && k + 1 <= prevKHi ? VPrev[idx + 1] : -1;
      const canRemove = remX >= 0 && remX < n;
      const canAdd = addX >= 0 && addX - k - 1 < m;
      if (!canRemove && !canAdd) { VCurr[idx] = -1; continue; }

      const byDel = canRemove ? remX + 1 : -1, byIns = canAdd ? addX : -1;
      let x = byDel >= byIns ? byDel : byIns, y = x - k;
      while (x < n && y < m && aIds[x] === bIds[y]) { x++; y++; }
      if (x >= n && y >= m) {
        VCurr[idx] = x; if (k < nextLo) nextLo = k; if (k > nextHi) nextHi = k; finalD = d; break;
      }
      const uA = unmA[x], uB = unmB[y], diff = (n - x - uA) - (m - y - uB);
      if (d + uA + uB + (diff >= 0 ? diff : -diff) > upperBound) { VCurr[idx] = -1; continue; }
      VCurr[idx] = x; if (k < nextLo) nextLo = k; if (k > nextHi) nextHi = k;
    }
    if (nextLo > nextHi) break;
    const span = ((nextHi - nextLo) >> 1) + 1;
    if (traceLen + span > traceCap) {
      let newCap = traceCap << 1; while (newCap < traceLen + span) newCap <<= 1;
      const nb = new Int32Array(newCap); nb.set(traceBuf.subarray(0, traceLen)); traceBuf = nb; traceCap = newCap;
    }
    traceKLo[d] = nextLo; traceOff[d] = traceLen;
    for (let k = nextLo; k <= nextHi; k += 2) { traceBuf[traceLen++] = VCurr[offset + k]; if (k < prevKLo || k > prevKHi) VPrev[offset + k] = -1; }
    for (let k = prevKLo; k <= prevKHi; k += 2) if (k < nextLo || k > nextHi) VCurr[offset + k] = -1;
    const tmp = VPrev; VPrev = VCurr; VCurr = tmp; prevKLo = nextLo; prevKHi = nextHi;
    if (finalD >= 0) break;
  }

  if (finalD < 0) return upperBound < n + m ? myersExactPrunedJs(aIds, n, bIds, m, n + m) : [{ o: 0, p: 0, dels: n, ins: m }];

  scratchOpKind = ensureU8(scratchOpKind, finalD);
  scratchOpX = ensureI32(scratchOpX, finalD);
  scratchOpY = ensureI32(scratchOpY, finalD);
  let k = delta;
  for (let d = finalD; d > 0; d--) {
    const prevD = d - 1, pLo = traceKLo[prevD], pOff = traceOff[prevD];
    const pHi = pLo + (((prevD === 0 ? 1 : traceOff[d] - pOff) - 1) << 1);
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

function scanLinesJs(text, isA) {
  const len = text.length;
  if (len === 0) return 0;
  let starts = isA ? scratchStartsA : scratchStartsB, ends = isA ? scratchEndsA : scratchEndsB;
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
  const len = ae - as;
  if (len !== be - bs) return false;
  for (let i = 0; i < len; i++) if (a.charCodeAt(as + i) !== b.charCodeAt(bs + i)) return false;
  return true;
}

function formatLineJs(text, s, e, ch) {
  const raw = text.slice(s, e);
  return raw.length > 0 && raw.charCodeAt(raw.length - 1) === 10 ? ch + raw : ch + raw + '\n%\n';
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
    const map = new Map(), aIds = new Int32Array(midN), bIds = new Int32Array(midM), cntB = new Int32Array(midN + 2);
    let nextId = 1;
    for (let i = 0; i < midN; i++) {
      const idx = prefix + i, line = oldText.slice(sA[idx], eA[idx]);
      let id = map.get(line); if (id === undefined) { id = nextId++; map.set(line, id); }
      aIds[i] = id;
    }
    for (let j = 0; j < midM; j++) {
      const idx = prefix + j, id = map.get(newText.slice(sB[idx], eB[idx]));
      if (id === undefined) bIds[j] = -2; else { bIds[j] = id; cntB[id]++; }
    }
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
    const tail = Math.min(CONTEXT, n - (last.o + last.dels));
    const oEnd = last.o + last.dels + tail, pEnd = last.p + last.ins + tail;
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

export function run(input) {
  const oldText = input.old, newText = input.new;
  if (oldText === newText) {
    let lines = 0;
    if (oldText.length > 0) {
      let i = 0;
      for (;;) { const nl = oldText.indexOf('\n', i); lines++; if (nl === -1 || nl + 1 >= oldText.length) break; i = nl + 1; }
    }
    return `${FORMAT} old=${lines} new=${lines} hunks=0 deleted=0 inserted=0\n`;
  }
  const wasmOut = runWasmAscii(oldText, newText);
  return wasmOut !== null ? wasmOut : runJs(oldText, newText);
}
