// High-speed exact drop-in implementation of makefun-diff 1.0.0 (V15).
// Single-module inline-assembled WebAssembly SIMD128 engine:
// - Compact zero-GC symbolic mnemonic WASM assembler (~2 ms import+build)
// - Fused single-pass inlined SIMD128 raw-JSON scanner + u16 hash interner (old)
// - 2x-unrolled 32B/iter SIMD128 Block-Sync direct-JSON scanner + interner (new)
// - Lockstep-block collapsing + Pareto-frontier weighted LIS in L2-resident 576 KiB scratch
// - Two-level certified slack decomposition + unique-anchor suffix trimming + exact forward Myers
// - Unified pure memory.copy raw/JSON patch formatter, with exact pure-JS fallback.

import { openSync, fstatSync, readSync, closeSync } from 'node:fs';

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

// ============================================================================
// Compact Zero-GC Symbolic Mnemonic WebAssembly SIMD128 Assembler
// ============================================================================

const I32 = 0x7f, I64 = 0x7e, V128 = 0x7b, VOID = 0x40;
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
  u[p++] = 0x41;
  return v >= -64 && v <= 63 ? (u[p++] = v & 0x7f, p) : writeSleb(u, p, v);
}

function writeMem(u, p, op, off) {
  u[p++] = op; u[p++] = 0;
  return off < 128 ? (u[p++] = off, p) : writeUleb(u, p, off);
}

function emitEqIn(u, p, p1, p2, len, tmp, res) {
  const E = (a) => { for (let i = 0; i < a.length; i++) u[p++] = a[i]; };
  E([
    0x41, 1, 0x21, res, 0x02, 0x40,
    0x20, len, 0x41, 16, 0x4e, 0x04, 0x40,
      0x41, 0, 0x21, tmp, 0x02, 0x40, 0x03, 0x40,
        0x20, tmp, 0x41, 16, 0x6a, 0x20, len, 0x4e, 0x0d, 1,
        0x20, p1, 0x20, tmp, 0x6a, 0xfd, 0, 0, 0, 0x20, p2, 0x20, tmp, 0x6a, 0xfd, 0, 0, 0,
        0xfd, 0x51, 0xfd, 0x53, 0x04, 0x40, 0x41, 0, 0x21, res, 0x0c, 4, 0x0b,
        0x20, tmp, 0x41, 16, 0x6a, 0x21, tmp, 0x0c, 0,
      0x0b, 0x0b,
      0x20, len, 0x41, 16, 0x6b, 0x21, tmp,
      0x20, p1, 0x20, tmp, 0x6a, 0xfd, 0, 0, 0, 0x20, p2, 0x20, tmp, 0x6a, 0xfd, 0, 0, 0,
      0xfd, 0x51, 0xfd, 0x53, 0x04, 0x40, 0x41, 0, 0x21, res, 0x0b, 0x0c, 1,
    0x0b,
    0x20, len, 0x41, 8, 0x4e, 0x04, 0x40,
      0x20, p1, 0x29, 0, 0, 0x20, p2, 0x29, 0, 0, 0x52, 0x04, 0x40, 0x41, 0, 0x21, res, 0x0c, 2, 0x0b,
      0x20, len, 0x41, 8, 0x6b, 0x21, tmp,
      0x20, p1, 0x20, tmp, 0x6a, 0x29, 0, 0, 0x20, p2, 0x20, tmp, 0x6a, 0x29, 0, 0, 0x52,
      0x04, 0x40, 0x41, 0, 0x21, res, 0x0b, 0x0c, 1,
    0x0b,
    0x20, len, 0x41, 4, 0x4e, 0x04, 0x40,
      0x20, p1, 0x28, 0, 0, 0x20, p2, 0x28, 0, 0, 0x47, 0x04, 0x40, 0x41, 0, 0x21, res, 0x0c, 2, 0x0b,
      0x20, len, 0x41, 4, 0x6b, 0x21, tmp,
      0x20, p1, 0x20, tmp, 0x6a, 0x28, 0, 0, 0x20, p2, 0x20, tmp, 0x6a, 0x28, 0, 0, 0x47,
      0x04, 0x40, 0x41, 0, 0x21, res, 0x0b, 0x0c, 1,
    0x0b,
    0x20, len, 0x04, 0x40,
      0x20, p1, 0x2d, 0, 0, 0x20, p2, 0x2d, 0, 0, 0x47, 0x04, 0x40, 0x41, 0, 0x21, res, 0x0c, 2, 0x0b,
      0x20, len, 0x41, 1, 0x4a, 0x04, 0x40,
        0x20, len, 0x41, 1, 0x6b, 0x21, tmp,
        0x20, p1, 0x20, tmp, 0x6a, 0x2d, 0, 0, 0x20, p2, 0x20, tmp, 0x6a, 0x2d, 0, 0, 0x47,
        0x04, 0x40, 0x41, 0, 0x21, res, 0x0c, 3, 0x0b,
        0x20, len, 0x41, 3, 0x46, 0x04, 0x40,
          0x20, p1, 0x2d, 0, 1, 0x20, p2, 0x2d, 0, 1, 0x47, 0x04, 0x40, 0x41, 0, 0x21, res, 0x0b,
        0x0b,
      0x0b,
    0x0b, 0x0b,
  ]);
  return p;
}

function emitHashIn(u, p, ptrL, startL, lenL, hL, tmpL, i64L) {
  const E = (a) => { for (let i = 0; i < a.length; i++) u[p++] = a[i]; };
  E([0x20, ptrL, 0x20, startL, 0x6a, 0x21, tmpL, 0x20, lenL, 0x41, 8, 0x4e, 0x04, 0x40]);
    E([0x20, tmpL, 0x29, 0, 0, 0x20, tmpL, 0x20, lenL, 0x6a, 0x41, 8, 0x6b, 0x29, 0, 0,
       0x85, 0x22, i64L, 0xa7, 0x20, i64L, 0x42, 32, 0x88, 0xa7, 0x73, 0x20, lenL, 0x73, 0x21, hL,
       0x20, lenL, 0x41, 16, 0x4e, 0x04, 0x40, 0x20, hL]);
    p = writeI32C(u, p, -2048144789);
    E([0x6c, 0x20, tmpL, 0x20, lenL, 0x41, 1, 0x76, 0x6a, 0x41, 2, 0x6b, 0x28, 0, 0, 0x73, 0x21, hL, 0x0b]);
  E([0x05, 0x20, lenL, 0x41, 4, 0x4e, 0x04, 0x40, 0x20, lenL, 0x20, tmpL, 0x28, 0, 0, 0x73]);
    p = writeI32C(u, p, -2048144789);
    E([0x6c, 0x20, tmpL, 0x20, lenL, 0x6a, 0x41, 4, 0x6b, 0x28, 0, 0, 0x73, 0x21, hL]);
  E([0x05]); p = writeI32C(u, p, -2128831035);
    E([0x20, lenL, 0x73, 0x21, hL, 0x20, lenL, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 0, 0x73]);
    p = writeI32C(u, p, 16777619); E([0x6c, 0x21, hL, 0x20, lenL, 0x41, 1, 0x4a, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 1, 0x73]);
    p = writeI32C(u, p, 16777619); E([0x6c, 0x21, hL, 0x20, lenL, 0x41, 2, 0x4a, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 2, 0x73]);
    p = writeI32C(u, p, 16777619); E([0x6c, 0x21, hL, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b]);
  E([0x20, hL, 0x20, hL, 0x41, 16, 0x76, 0x73]);
  p = writeI32C(u, p, -2048144789);
  E([0x6c, 0x22, hL, 0x20, hL, 0x41, 13, 0x76, 0x73, 0x21, hL]);
  return p;
}

// Single-pass mnemonic decoder (0 allocations, 0 GC)
function decodeAsm(src, u, p) {
  const n = src.length;
  let i = 0;
  const rd = () => {
    let neg = 0, v = 0;
    if (i < n && src.charCodeAt(i) === 45) { neg = 1; i++; }
    while (i < n) { const d = src.charCodeAt(i); if (d >= 48 && d <= 57) { v = v * 10 + (d - 48); i++; } else break; }
    return neg ? -v : v;
  };
  while (i < n) {
    const ch = src.charCodeAt(i++);
    if (ch <= 32) continue;
    switch (ch) {
      case 103: u[p++] = 0x20; u[p++] = rd(); break; // gN local.get
      case 115: u[p++] = 0x21; u[p++] = rd(); break; // sN local.set
      case 116: u[p++] = 0x22; u[p++] = rd(); break; // tN local.tee
      case 122: u[p++] = 0x41; u[p++] = 0; u[p++] = 0x21; u[p++] = rd(); break; // zN = 0
      case 117: { const l = rd(); u[p++]=0x20; u[p++]=l; u[p++]=0x41; u[p++]=1; u[p++]=0x6a; u[p++]=0x21; u[p++]=l; break; } // uN ++
      case 100: { const l = rd(); u[p++]=0x20; u[p++]=l; u[p++]=0x41; u[p++]=1; u[p++]=0x6b; u[p++]=0x21; u[p++]=l; break; } // dN --
      case 99: p = writeI32C(u, p, rd()); break; // cN i32.const
      case 123: u[p++]=0x02; u[p++]=0x40; u[p++]=0x03; u[p++]=0x40; break; // { blk lp
      case 125: u[p++]=0x0b; u[p++]=0x0b; break; // } end end
      case 66: u[p++]=0x02; u[p++]=0x40; break; // B blk void
      case 63: u[p++]=0x04; u[p++]=0x40; break; // ? if void
      case 73: u[p++]=0x04; u[p++]=0x7f; break; // I if i32
      case 58: u[p++]=0x05; break; // : else
      case 59: u[p++]=0x0b; break; // ; end
      case 98: u[p++]=0x0c; u[p++]=rd(); break; // bN br
      case 102: u[p++]=0x0d; u[p++]=rd(); break; // fN br_if
      case 82: u[p++]=0x0f; break; // R return
      case 107: u[p++]=0x10; u[p++]=rd(); break; // kN call
      case 43: u[p++]=0x6a; break; // +
      case 45: u[p++]=0x6b; break; // -
      case 42: u[p++]=0x6c; break; // *
      case 47: u[p++]=0x6d; break; // / div_s
      case 68: u[p++]=0x6e; break; // D div_u
      case 37: u[p++]=0x70; break; // % rem_u
      case 38: u[p++]=0x71; break; // &
      case 124: u[p++]=0x72; break; // |
      case 94: u[p++]=0x73; break; // ^
      case 60: u[p++]=0x48; break; // < lt_s
      case 62: u[p++]=0x4a; break; // > gt_s
      case 61: u[p++]=0x46; break; // = eq
      case 33: u[p++]=0x47; break; // ! ne
      case 90: u[p++]=0x45; break; // Z eqz
      case 76: u[p++]=0x4c; break; // L le_s
      case 71: u[p++]=0x4e; break; // G ge_s
      case 40: u[p++]=0x74; break; // ( shl
      case 41: u[p++]=0x75; break; // ) shr_s
      case 85: u[p++]=0x76; break; // U shr_u
      case 84: u[p++]=0x68; break; // T ctz
      case 109: p = writeMem(u, p, 0x28, rd()); break; // mN load32
      case 119: p = writeMem(u, p, 0x36, rd()); break; // wN store32
      case 121: p = writeMem(u, p, 0x2d, rd()); break; // yN load8u
      case 112: p = writeMem(u, p, 0x3a, rd()); break; // pN store8
      case 104: p = writeMem(u, p, 0x2f, rd()); break; // hN load16u
      case 113: p = writeMem(u, p, 0x3b, rd()); break; // qN store16
      case 97: { const b = rd(); i++; const x = rd(); u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; break; }
      case 114: { const b = rd(); i++; const x = rd(); u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; u[p++]=0x28; u[p++]=0; u[p++]=0; break; }
      case 101: { const b = rd(); i++; const x = rd(); u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=1; u[p++]=0x74; u[p++]=0x6a; break; }
      case 120: { const b = rd(); i++; const x = rd(); u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=1; u[p++]=0x74; u[p++]=0x6a; u[p++]=0x2f; u[p++]=0; u[p++]=0; break; }
      case 111: { const b = rd(); i++; const x = rd(); u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=x; u[p++]=0x6a; u[p++]=0x2d; u[p++]=0; u[p++]=0; break; }
      case 67: u[p++]=0x20; u[p++]=0; p = writeMem(u, p, 0x28, rd() << 2); break;
      case 65: { const s = rd(); i++; const x = rd(); u[p++]=0x20; u[p++]=0; p = writeMem(u, p, 0x28, s << 2); u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; break; }
      case 88: { const s = rd(); i++; const x = rd(); u[p++]=0x20; u[p++]=0; p = writeMem(u, p, 0x28, s << 2); u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; u[p++]=0x28; u[p++]=0; u[p++]=0; break; }
      case 87: p = writeMem(u, p, 0x36, rd() << 2); break;
      case 86: u[p++]=0xfd; u[p++]=0; u[p++]=0; u[p++]=rd(); break;
      case 118: { const v = rd(); u[p++]=0xfd; u[p++]=0x0c; for (let k=0;k<16;k++) u[p++]=v; break; }
      case 83: u[p++]=0xfd; u[p++]=rd(); break;
      case 77: u[p++]=0xfc; u[p++]=0x0a; u[p++]=0; u[p++]=0; break;
      case 70: u[p++]=0xfc; u[p++]=0x0b; u[p++]=0; break;
      case 80: { const a=rd(); i++; const b=rd(); i++; const l=rd(); i++; const t=rd(); i++; const r=rd(); p=emitEqIn(u,p,a,b,l,t,r); break; }
      case 72: { const a=rd(); i++; const s=rd(); i++; const l=rd(); i++; const h=rd(); i++; const t=rd(); i++; const q=rd(); p=emitHashIn(u,p,a,s,l,h,t,q); break; }
      case 69: {
        const dst = rd(); i++; const s = ASCII_TBL[rd()];
        for (let k=0;k<s.length;k++) { u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,s.charCodeAt(k)); u[p++]=0x3a; u[p++]=0; u[p++]=k; }
        u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,s.length); u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        break;
      }
      case 78: {
        const dst = rd(); i++; const jm = rd();
        u[p++]=0x20; u[p++]=jm; u[p++]=0x04; u[p++]=0x40;
          u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,92); u[p++]=0x3a; u[p++]=0; u[p++]=0;
          u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,110); u[p++]=0x3a; u[p++]=0; u[p++]=1;
          u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=2; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        u[p++]=0x05;
          u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=10; u[p++]=0x3a; u[p++]=0; u[p++]=0;
          u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=1; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        u[p++]=0x0b;
        break;
      }
      case 75: { // KD,C,P,S,I,B,J,E,L copy line
        const dst=rd(); i++; const ch2=rd(); i++; const ptr=rd(); i++; const ps=rd(); i++;
        const li=rd(); i++; const bare=rd(); i++; const jm=rd(); i++; const sL=rd(); i++; const lenL=rd();
        u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,ch2); u[p++]=0x3a; u[p++]=0; u[p++]=0;
        u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=1; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        u[p++]=0x20; u[p++]=ps; u[p++]=0x20; u[p++]=li; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; u[p++]=0x22; u[p++]=sL;
        u[p++]=0x28; u[p++]=0; u[p++]=4; u[p++]=0x20; u[p++]=sL; u[p++]=0x28; u[p++]=0; u[p++]=0; u[p++]=0x22; u[p++]=sL; u[p++]=0x6b; u[p++]=0x21; u[p++]=lenL;
        u[p++]=0x20; u[p++]=dst; u[p++]=0x20; u[p++]=ptr; u[p++]=0x20; u[p++]=sL; u[p++]=0x6a; u[p++]=0x20; u[p++]=lenL;
        u[p++]=0xfc; u[p++]=0x0a; u[p++]=0; u[p++]=0;
        u[p++]=0x20; u[p++]=dst; u[p++]=0x20; u[p++]=lenL; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        u[p++]=0x20; u[p++]=li; u[p++]=0x20; u[p++]=bare; u[p++]=0x46; u[p++]=0x04; u[p++]=0x40;
          u[p++]=0x20; u[p++]=jm; u[p++]=0x04; u[p++]=0x40;
            u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,92); u[p++]=0x3a; u[p++]=0; u[p++]=0;
            u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,110); u[p++]=0x3a; u[p++]=0; u[p++]=1;
            u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,37); u[p++]=0x3a; u[p++]=0; u[p++]=2;
            u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,92); u[p++]=0x3a; u[p++]=0; u[p++]=3;
            u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,110); u[p++]=0x3a; u[p++]=0; u[p++]=4;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=5; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
          u[p++]=0x05;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=10; u[p++]=0x3a; u[p++]=0; u[p++]=0;
            u[p++]=0x20; u[p++]=dst; p=writeI32C(u,p,37); u[p++]=0x3a; u[p++]=0; u[p++]=1;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=10; u[p++]=0x3a; u[p++]=0; u[p++]=2;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=3; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
          u[p++]=0x0b;
        u[p++]=0x0b;
        break;
      }
      case 74: { // J -> inline internOldLine inside scanAndInternOld (self-contained in BLK)
        p = decodeAsm(INTERN_OLD_BODY, u, p);
        break;
      }
    }
  }
  return p;
}

// Inline old-line interner macro body (uses scanAndInternOld locals: 0=pRaw,3=pStartsA,5=pHt,6=pAIds,7=pCntA,8=pFirstPosA,20=s,21=e,22=len,23=h,24=slot,25=hTag,26=entry,27=cand,28=tmp,29=s0,30=p1,31=p2,32=eq,33=nextId,34=lineIdx,35=i64)
const INTERN_OLD_BODY = `
g21 g20 - s22 H0,20,22,23,28,35 g23 c65535 & s24 g23 c-65536 & s25 g0 g20 + s30
{ r5,24 t26 Z ?
    a5,24 g25 g33 | w0 e7,33 c1 q0 e8,33 g34 q0 e6,34 g33 q0 u33 b2 ;
  g26 c-65536 & g25 = ?
    g26 c65535 & s27 x8,27 c2 ( g3 + t28 m0 s29 g28 m4 g29 - g22 = ?
      g0 g29 + s31 P30,31,22,28,32 g32 ?
        e7,27 x7,27 c1 + q0 e6,34 g27 q0 b4 ; ; ;
  g24 c1 + c65535 & s24 b0 }
u34 g21 s20
`;

// Compact symbolic WASM function bodies (indices 0..12)
const WASM_FUNCS = [
  // 0: scanLines(ptr, len, pStarts) -> n (used only by run() API)
  [[[5, I32], [1, V128]], `
g1 Z ? g2 c0 w0 c0 R ; g2 c0 w0 z3 z4 g1 c16 - s5 v10 s8
{ g3 g5 > f1 g0 g3 + V0 g8 S35 S100 t6 Z ? g3 c16 + s3 b1 ;
  { g6 Z f1 g6 T s7 g4 c1 + t4 c2 ( g2 + g3 g7 + c1 + w0 g6 g6 c1 - & s6 b0 }
  g3 c16 + s3 b0 }
{ g3 g1 G f1 g0 g3 + y0 c10 = ? g4 c1 + t4 c2 ( g2 + g3 c1 + w0 ; u3 b0 }
r2,4 g1 < ? g4 c1 + t4 c2 ( g2 + g1 w0 ; g4`],

  // 1: trimPreSuf(ptrA, pStartsA, n, ptrB, pStartsB, m, pMeta) -> prefix (used only by run() API)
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

  // 2: internMiddle(ptrA,pStartsA,ptrB,pStartsB,prefix,midN,midM,htSize,pHt,pAIds,pBIds,pCntA,pCntB,pFirstPosA) -> maxId (used by run() API)
  [[[25, I32], [1, I64]], `
g7 c1 - s14 g8 c0 g7 c2 ( F c1 s15 z16 g1 g4 c2 ( + t38 m0 s18
{ g16 g5 G f1 g18 s17 g38 c4 + t38 m0 t18 g17 - s19 H0,17,19,20,25,39
  g20 g14 & s21 g20 c-65536 & s29 g0 g17 + s30
  { r8,21 t23 Z ? g15 s22 u15 a8,21 g29 g22 | w0 e11,22 c1 q0 e13,22 g16 q0 e9,16 g22 q0 b2 ;
    g23 c-65536 & g29 = ? g23 c65535 & s24 g4 x13,24 + c2 ( g1 + t25 m0 s27 g25 m4 g27 - g19 = ?
      g0 g27 + s31 P30,31,19,25,32 g32 ? e11,24 x11,24 c1 + q0 e9,16 g24 q0 b4 ; ; ;
    g21 c1 + g14 & s21 b0 } u16 b0 }
g12 c0 g15 c2 + c1 ( F g18 s33 g4 g6 + c2 ( g3 + m0 s34 z26 z16
{ g16 g6 G f1 g4 g16 + c2 ( g3 + t25 m0 s17 g25 m4 s18 g18 g17 - s19 g2 g17 + s30
  B g26 g5 G f0 g4 g26 + c2 ( g1 + t25 m0 s27 g25 m4 s28 g28 g27 - g19 = ?
    g0 g27 + s31 P30,31,19,25,32 g32 ?
      x9,26 s22 e10,16 g22 q0 e12,22 x12,22 c1 + q0 u26 u16
      g26 g5 < g16 g6 < & ?
        g4 g26 + c2 ( g1 + t38 m0 s27 g4 g16 + c2 ( g3 + t25 m0 s17
        g33 g27 - s35 g34 g17 - t24 g35 < ? g24 s35 ; z36
        { g36 c16 + g35 > f1 g0 g27 + g36 + V0 g2 g17 + g36 + V0 S81 S83 f1 g36 c16 + s36 b0 }
        g36 ? g27 g36 + s37
          { g26 g5 G f1 g16 g6 G f1 g38 m4 t28 g37 > f1 g28 g27 - g25 m4 t18 g17 - ! f1
            x9,26 s22 e10,16 g22 q0 e12,22 x12,22 c1 + q0 g28 s27 g18 s17 g38 c4 + s38 g25 c4 + s25 u26 u16 b0 } ; ;
      b3 ; ;
    g26 c1 + t24 g5 < ? g4 g24 + c2 ( g1 + t25 m0 s27 g25 m4 g27 - g19 = ?
      g0 g27 + s31 P30,31,19,25,32 g32 ? x9,24 s22 e10,16 g22 q0 e12,22 x12,22 c1 + q0 g26 c2 + s26 u16 b4 ; ; ; ;
  H2,17,19,20,25,39 g20 g14 & s21 g20 c-65536 & s29 c65535 s22
  { r8,21 t23 Z f1 g23 c-65536 & g29 = ? g23 c65535 & s24 g4 x13,24 + c2 ( g1 + t25 m0 s27 g25 m4 g27 - g19 = ?
      g0 g27 + s31 P30,31,19,25,32 g32 ? g24 s22 b4 ; ; ; g21 c1 + g14 & s21 b0 }
  e10,16 g22 q0 g22 c65534 < ? e12,22 x12,22 c1 + q0 x11,22 c1 = ? x13,22 c1 + s26 : u26 ; ; u16 b0 }
g15 c1 -`],

  // 3: scanAndInternOld(pRaw, pos, rawEnd, pStartsA, pMeta, pHt, pAIds, pCntA, pFirstPosA) -> n
  // 100% inlined SIMD128 raw-JSON scanner + u16 hash interner (ZERO calls!)
  [[[26, I32], [1, I64], [5, V128]], `
g5 c0 c262144 F c1 s33 z34
g3 g4 m0 c2 ( + s9
g1 g2 G ? c-1 R ;
g0 g1 + t18 y0 c34 ! ? c-1 R ;
g18 c1 + t18 s17 g17 g0 - s20
g3 t10 g20 w0
g0 g2 + t19 c20 - s11
v32 s37 v96 s38 v34 s39 v92 s40
{ g18 g11 > f1
  g18 V0 t36 g37 S113 g38 S44 g36 g39 S35 S80 g36 g40 S35 S80 S100 t12 Z ? g18 c16 + s18 b1 ;
  { g12 Z f1 g12 T s13 g18 g13 + t14 y0 s15
    g15 c92 = ?
      g14 y1 s16
      g16 c110 = ?
        g10 c4 + t10 g9 G ? c-2 R ;
        g10 g14 g0 - c2 + t21 w0 J
      : g16 c114 = ?
        g14 h2 c28252 = ?
          g10 c4 + t10 g9 G ? c-2 R ;
          g10 g14 g0 - c4 + t21 w0 J
          g13 c4 + t13 c16 < ? g12 c-1 g13 ( & s12 b5 : g14 c4 + s18 b7 ; ;
      : g16 c34 ! g16 c92 ! & g16 c116 ! & g16 c98 ! & g16 c102 ! & ? c-1 R ; ; ;
      g13 c2 + t13 c16 < ? g12 c-1 g13 ( & s12 b2 : g14 c2 + s18 b4 ; ;
    g15 c34 = ?
      z16 g14 g0 - s21
      g20 g21 < ? c1 s16 g10 c4 + t10 g9 G ? c-2 R ; g10 g21 w0 J ;
      g4 g21 c1 + w0 g4 g16 w4 g4 g14 g17 - w8 g4 g33 c1 - w12 g34 R ;
    c-1 R }
  g18 c16 + s18 b0 }
{ g18 g19 G ? c-1 R ; g18 y0 s15
  g15 c34 = ?
    z16 g18 g0 - s21
    g20 g21 < ? c1 s16 g10 c4 + t10 g9 G ? c-2 R ; g10 g21 w0 J ;
    g4 g21 c1 + w0 g4 g16 w4 g4 g18 g17 - w8 g4 g33 c1 - w12 g34 R ;
  g15 c92 = ?
    g18 c1 + g19 G ? c-1 R ; g18 y1 s16
    g16 c110 = ? g10 c4 + t10 g9 G ? c-2 R ; g10 g18 g0 - c2 + t21 w0 J
    : g16 c114 ! g16 c34 ! & g16 c92 ! & g16 c116 ! & g16 c98 ! & g16 c102 ! & ? c-1 R ; ;
    g18 c2 + s18 b1 ;
  g15 c32 < g15 c128 G | ? c-1 R ; u18 b0 }
c-1`],

  // 4: scanAndInternNew(pRaw, pos, rawEnd, pStartsB, pMeta, pStartsA, n, bareA, pHt, pAIds, pBIds, pCntA, pCntB, pFirstPosA) -> m
  // 2x-unrolled 32B/iter SIMD128 Block-Sync + SIMD128 single-line fallback (ZERO calls!)
  // locals: 14=maxLines,15=j,16=hint,17=nLim,18=endA,19=ptr,20=ptrEnd,21=ptrEndSafe,22=start0Ptr,23=outPtrB,
  //         24=baseA,25=maxB,26=d,27=limA,28=delta,29=saPtr,30=nextA,31=id,32=lineStart,33=lineEnd,34=len,
  //         35=b,36=esc,37=mask,38=k,39=curPtr,40=h,41=slot,42=hTag,43=entry,44=cand,45=tmp,46=s0,47=p1,48=p2,49=eq,50=isEof
  //         51=i64Tmp(I64), 52=v,53=v32,54=v96,55=v34,56=v92(V128)
  [[[37, I32], [1, I64], [5, V128]], `
g4 m0 s14 g12 c0 g4 m12 c2 + c1 ( F
g1 g2 G ? c-1 R ; g0 g1 + t19 y0 c34 ! ? c-1 R ;
g19 c1 + t19 s22 g3 t23 g22 g0 - w0
g0 g2 + t20 c20 - s21
z15 z16 g6 g7 - s17 r5,17 s18
v32 s53 v96 s54 v34 s55 v92 s56
{
  g16 g17 < ?
    r5,16 s24 g18 g24 - s25 g20 g19 - t45 g25 < ? g45 s25 ; z26
    { g26 c32 + g25 > f1
      g0 g24 + g26 + t45 V0 g19 g26 + t46 V0 S81
      g45 V16 g46 V16 S81 S80 S83 f1
      g26 c32 + s26 b0 }
    g26 c16 + g25 L ? g0 g24 + g26 + V0 g19 g26 + V0 S81 S83 Z ? g26 c16 + s26 ; ;
    g26 ?
      g24 g26 + s27 g19 g0 - g24 - s28 a5,16 s29
      { g16 g17 G f1 g29 m4 t30 g27 > f1
        g15 c1 + g14 G ? c-2 R ;
        g23 c4 + t23 g30 g28 + w0
        x9,16 s31 e10,15 g31 q0 e12,31 x12,31 c1 + q0
        u15 u16 g29 c4 + s29 b0 }
      g0 g23 m0 + s19 ; ;

  g19 g0 - s32 z50
  B
    { g19 g21 > f1
      g19 V0 t52 g53 S113 g54 S44 g52 g55 S35 S80 g52 g56 S35 S80 S100 t37 Z ? g19 c16 + s19 b1 ;
      { g37 Z f1 g37 T s38 g19 g38 + t39 y0 s35
        g35 c92 = ?
          g39 y1 s36
          g36 c110 = ? g39 c2 + t19 g0 - s33 b6 ;
          g36 c114 = ? g39 h2 c28252 = ? g39 c4 + t19 g0 - s33 b7 ;
          : g36 c34 ! g36 c92 ! & g36 c116 ! & g36 c98 ! & g36 c102 ! & ? c-1 R ; ;
          g38 c2 + t38 c16 < ? g37 c-1 g38 ( & s37 b2 : g39 c2 + s19 b4 ; ;
        g35 c34 = ? c1 s50 g39 g0 - s33 g39 c1 + s19 b5 ;
        c-1 R }
      g19 c16 + s19 b0 }
    { g19 g20 G ? c-1 R ; g19 y0 s35
      g35 c34 = ? c1 s50 g19 g0 - s33 u19 b3 ;
      g35 c92 = ?
        g19 c1 + g20 G ? c-1 R ; g19 y1 s36
        g36 c110 = ? g19 c2 + t19 g0 - s33 b4 ;
        g36 c114 ! g36 c34 ! & g36 c92 ! & g36 c116 ! & g36 c98 ! & g36 c102 ! & ? c-1 R ;
        g19 c2 + s19 b1 ;
      g35 c32 < g35 c128 G | ? c-1 R ; u19 b0 }
  ;

  g50 g32 g33 = & ? g4 g19 g0 - w0 g4 c0 w4 g4 g33 g22 g0 - - w8 g15 R ;
  g15 c1 + g14 G ? c-2 R ;
  g23 c4 + t23 g33 w0
  g33 g32 - s34 g0 g32 + s47
  B
    g16 g6 < ?
      a5,16 t45 m0 s46 g45 m4 g46 - g34 = ?
        g0 g46 + s48 P47,48,34,45,49 g49 ?
          x9,16 s31 e10,15 g31 q0 e12,31 x12,31 c1 + q0 u16 b3 ; ;
      g16 c1 + t44 g6 < ?
        a5,44 t45 m0 s46 g45 m4 g46 - g34 = ?
          g0 g46 + s48 P47,48,34,45,49 g49 ?
            x9,44 s31 e10,15 g31 q0 e12,31 x12,31 c1 + q0 g16 c2 + s16 b4 ; ; ; ;
    H0,32,34,40,45,51 g40 c65535 & s41 g40 c-65536 & s42 c65535 s31
    { r8,41 t43 Z f1 g43 c-65536 & g42 = ?
        g43 c65535 & s44 x13,44 c2 ( g5 + t45 m0 s46 g45 m4 g46 - g34 = ?
          g0 g46 + s48 P47,48,34,45,49 g49 ? g44 s31 b4 ; ; ;
      g41 c1 + c65535 & s41 b0 }
    e10,15 g31 q0
    g31 c65534 < ? e12,31 x12,31 c1 + q0 x11,31 c1 = ? x13,31 c1 + s16 : u16 ; ;
  ;
  u15
  g50 ? g4 g19 g0 - w0 g4 c1 w4 g4 g33 g22 g0 - - w8 g15 R ;
  b0 }
c-1`],

  // 5: smallEditDist(pA, pB, x0, x1, y0, y1, pV) -> d
  [[[10, I32]], `
{ g2 g3 G f1 g4 g5 G f1 x0,2 x1,4 ! f1 u2 u4 b0 }
{ g3 g2 L f1 g5 g4 L f1 g3 c1 - s13 g5 c1 - s14 x0,13 x1,14 ! f1 g13 s3 g14 s5 b0 }
g3 g2 - s7 g5 g4 - s8 g7 Z ? g8 R ; g8 Z ? g7 R ;
g7 c1 = ? x0,2 s16 g4 s14 { g14 g5 G f1 x1,14 g16 = ? g8 c1 - R ; u14 b0 } g8 c1 + R ;
g8 c1 = ? x1,4 t16 c65534 < ? g2 s13 { g13 g3 G f1 x0,13 g16 = ? g7 c1 - R ; u13 b0 } ; g7 c1 + R ;
g7 g8 + s9 g9 c1 + s10 a6,10 c0 w0 c1 s11
{ g11 g9 > f1 c0 g11 - s12
  { g12 g11 > f1 g10 g12 + s15
    g12 c0 g11 - = ? g15 c1 + s16 r6,16 s13
    : g12 g11 ! ? g15 c1 - s16 r6,16 g15 c1 + s16 r6,16 < ? r6,16 s13 : g15 c1 - s16 r6,16 c1 + s13 ;
    : g15 c1 - s16 r6,16 c1 + s13 ; ;
    g13 g12 - s14
    { g13 g7 G f1 g14 g8 G f1 g2 g13 + s16 x0,16 g4 g14 + s16 x1,16 ! f1 u13 u14 b0 }
    a6,15 g13 w0 g13 g7 G ? g14 g8 G ? g11 R ; ; g12 c2 + s12 b0 }
  u11 b0 } g9`],

  // 6: myersChunk(pA, pB, baseA, n, baseB, m, pVP, pVC, pTrace, pOff, pOpKind, pOpX, pOpY) -> d
  [[[17, I32]], `
g3 g5 + s13 g13 c1 + s14 a6,14 c0 w0 g9 c0 w0 g8 c0 w0 c1 s15 c-1 s25 c1 s16
{ g16 g13 > f1 a9,16 g15 w0 c0 g16 - s17
  { g17 g16 > f1 g14 g17 + s18
    g17 c0 g16 - > I g18 c1 - s26 r6,26 : c-1 ; s19
    g17 g16 < I g18 c1 + s26 r6,26 : c-1 ; s20
    g19 c0 G I g19 g3 < I g19 c1 + : c-1 ; : c-1 ; s21
    g20 c0 G I g20 g17 - c1 - g5 < I g20 : c-1 ; : c-1 ; s22
    g21 c0 < ? g22 c0 < ? a7,18 c-1 w0 a8,15 c-1 w0 u15 g17 c2 + s17 b2 ; ;
    g21 g22 G I g21 : g22 ; s23 g23 g17 - s24
    { g23 g3 G f1 g24 g5 G f1 g2 g23 + s26 x0,26 g4 g24 + s26 x1,26 ! f1 u23 u24 b0 }
    a7,18 g23 w0 a8,15 g23 w0 u15 g23 g3 G ? g24 g5 G ? g16 s25 b5 ; ; g17 c2 + s17 b0 }
  g6 s26 g7 s6 g26 s7 u16 b0 }
g3 g5 - s17 g25 s16
{ g16 c1 < f1 g16 c1 - s26 r9,26 s27 g17 c1 - s28 g17 c1 + s29
  g28 c0 g26 - G I g28 g26 L I g27 g28 g26 + c1 ) + s18 r8,18 : c-1 ; : c-1 ; s19
  g29 c0 g26 - G I g29 g26 L I g27 g29 g26 + c1 ) + s18 r8,18 : c-1 ; : c-1 ; s20
  g19 c0 G I g19 g3 < I g19 c1 + : c-1 ; : c-1 ; s21
  g20 c0 G I g20 g17 - c1 - g5 < I g20 : c-1 ; : c-1 ; s22
  g21 g22 G ? g10 g26 + c0 p0 a11,26 g2 g19 + w0 a12,26 g4 g19 + g28 - w0 g28 s17
  : g10 g26 + c1 p0 a11,26 g2 g20 + w0 a12,26 g4 g20 + g29 - w0 g29 s17 ;
  g26 s16 b0 } g25`],

  // 7: writeUint(dst, val) -> newDst
  [[[3, I32]], `
g1 Z ? g0 c48 p0 g0 c1 + R ; g0 s2 g0 s3
{ g1 Z f1 g3 g1 c10 % c48 + p0 g1 c10 D s1 u3 b0 }
g3 s0 d3 { g2 g3 G f1 g2 y0 s4 g2 g3 y0 p0 g3 g4 p0 u2 d3 b0 } g0`],

  // 8: formatPatch
  [[[24, I32]], `
g11 s16 z17 z18 z19 g13 ? g16 c34 p0 u16 ; z20
{ g20 g10 G f1 g17 r8,20 + s17 g18 r9,20 + s18 r6,20 s21
  g20 Z ? g12 c0 w0 c1 s19
  : g20 c1 - s37 r6,37 r8,37 + s22 g21 g22 - c6 > ?
      g19 c1 ( c1 - s37 a12,37 g20 w0 g19 c1 ( s37 a12,37 g20 w0 u19 ; ; u20 b0 }
g10 c0 > ? g19 c1 ( c1 - s37 a12,37 g10 w0 ;
E16,0 g16 g2 k7 s16 E16,1 g16 g5 k7 s16 E16,2 g16 g19 k7 s16 E16,3 g16 g17 k7 s16 E16,4 g16 g18 k7 s16 N16,13 z23
{ g23 g19 G f1 g23 c1 ( s37 r12,37 s24 u37 r12,37 s25
  r6,24 s32 r7,24 s33 g32 c3 > I g32 c3 - : c0 ; s26 g33 g32 g26 - - s27
  g25 c1 - s37 r6,37 r8,37 + s34 r7,37 r9,37 + s35
  g2 g34 - t36 c3 > ? c3 s36 ; g34 g36 + s28 g35 g36 + s29
  g16 c64 p0 g16 c32 p1 g16 c2 + s16 g16 g26 c1 + k7 s16 g16 c32 p0 u16
  g16 g28 g26 - k7 s16 g16 c32 p0 u16 g16 g27 c1 + k7 s16 g16 c32 p0 u16 g16 g29 g27 - k7 s16 N16,13
  g26 s30 g24 s31
  { g31 g25 G f1 r6,31 s32 r7,31 s33 r8,31 s34 r9,31 s35
    { g30 g32 G f1 g30 s37 K16,61,0,1,37,14,13,38,39 u30 b0 }
    z36 { g36 g34 G f1 g32 g36 + s37 K16,45,0,1,37,14,13,38,39 u36 b0 }
    z36 { g36 g35 G f1 g33 g36 + s37 K16,43,3,4,37,15,13,38,39 u36 b0 }
    g32 g34 + s30 u31 b0 }
  { g30 g28 G f1 g30 s37 K16,61,0,1,37,14,13,38,39 u30 b0 } u23 b0 }
g13 ? g16 c34 p0 u16 ; g16 g11 -`],

  // 9: pushChangeWasm(ctx, o, p, dels, ins)
  [[[2, I32]], `
g3 c0 G ? g4 c0 G ? C31 t5 c0 > ? g5 c1 - s6
  X29,6 c0 G ? X30,6 c0 G ? X27,6 X29,6 + g1 = ? X28,6 X30,6 + g2 = ?
    A29,6 X29,6 g3 + w0 A30,6 X30,6 g4 + w0 R ; ; ; ; ; ; ;
C31 s5 A27,5 g1 w0 A28,5 g2 w0 A29,5 g3 w0 A30,5 g4 w0 g0 g5 c1 + W31`],

  // 10: solveLeafWasm(ctx, baseA, cn, baseB, cm) -> i32 (with exact unique-anchor suffix trim!)
  [[[13, I32]], `
C0 s5 C2 s6 C7 s7
{ g2 Z f1 g4 Z f1 x5,1 x6,3 ! f1 u1 u3 d2 d4 b0 }
g2 c1 > g4 c1 > & ?
  C9 s15 C6 s16 z8 z17
  { g8 g2 G f1 g8 g4 G f1 g1 g2 + c1 - g8 - s10 x5,10 s9 g3 g4 + c1 - g8 - s10 x6,10 g9 ! f1
    u8 g9 g16 L ? o15,9 c1 & ? g8 s17 ; ; b0 }
  g17 ? g2 g17 - s2 g4 g17 - s4 ; ;
g2 Z ? g4 c0 > ? g0 g7 g1 + g7 g3 + c0 g4 k9 ; c0 R ;
g4 Z ? g0 g7 g1 + g7 g3 + g2 c0 k9 c0 R ;
g2 c1 = ?
  g4 c1 = ? g0 g7 g1 + g7 g3 + c1 c1 k9 c0 R ;
  C5 s15 x5,1 s9 x15,9 ? c1 s8
    { g8 g4 G f1 g3 g8 + s10 x6,10 g9 = ?
        g0 g7 g1 + g7 g3 + c0 g8 k9
        g8 c1 + g4 < ? g0 g7 g1 + c1 + g7 g3 + g8 + c1 + c0 g4 g8 - c1 - k9 ; c0 R ; u8 b0 } ;
  g0 g7 g1 + g7 g3 + c1 g4 k9 c0 R ;
g4 c1 = ?
  x6,3 t9 c65534 < ? c1 s8
    { g8 g2 G f1 g1 g8 + s10 x5,10 g9 = ?
        g0 g7 g1 + g7 g3 + g8 c0 k9
        g8 c1 + g2 < ? g0 g7 g1 + g8 + c1 + g7 g3 + c1 + g2 g8 - c1 - c0 k9 ; c0 R ; u8 b0 } ;
  g0 g7 g1 + g7 g3 + g2 c1 k9 c0 R ;
g2 g4 + c950 > ? g0 c1 W52 g0 g1 g3 c0 g2 - c0 g4 - k9 c0 R ;
C23 s11 C24 s12 C25 s13 g5 g6 g1 g2 g3 g4 C20 C21 C26 C22 g11 g12 g13 k6 s10 z8
{ g8 g10 G f1 o11,8 s14 g0 g7 r12,8 + g7 r13,8 + g14 Z g14 c1 = k9 u8 b0 } c0`],

  // 11: findUniqOff(pA, pFlags, maxId, a0, span, rank) -> offset t
  [[[3, I32]], `
g5 Z ? c0 R ; z6 z7
{ g6 g4 G f1 g3 g6 + s8 x0,8 t8 g2 L ? o1,8 c1 & ? g7 g5 = ? g6 R ; u7 ; ; u6 b0 } c0`],

  // 12: solveCertifiedWasm(ctx) -> numCh (-5 if R >= maxSlots, <0 fallback)
  [[[76, I32]], `
C0 s1 C1 s2 C2 s3 C3 s4 C4 s5 C5 s6 C6 s7 C8 s8 C9 s9
C53 s10 C54 s11 C57 s12 C55 s59 C58 s60 C59 s61 C60 s62 C16 s70 C17 s71 C18 s72 C61 s76
g0 c0 W31 g0 g2 g4 + W51 g0 c0 W52 g9 c0 g7 c2 + F
g2 g4 + c128 L ? g0 c0 g2 c0 g4 k10 c0 < ? c-1 R ; C31 R ;
z16 { g16 g4 G f1 x3,16 t17 g7 L ? x5,17 c1 = ? x6,17 c1 = ? e8,17 g16 q0 g9 g17 + c1 p0 ; ; ; u16 b0 }
z14 z69 z15
{ g15 g2 G f1 x1,15 t17 g7 L ? o9,17 c1 & ?
    g14 g76 G ? c-5 R ; x8,17 s16 c1 s67 c1 s65 c1 s68
    { g15 g67 + t58 g2 G f1 g16 g67 + t27 g4 G f1 x1,58 t17 x3,27 ! f1 u67
      g17 g7 L ? o9,17 c1 & ? u65 g67 s68 ; ; b0 }
    A10,14 g15 w0 A11,14 g16 w0 A12,14 g68 w0 A13,14 g65 w0 C15 g14 + c0 p0 g16 g68 + c1 - s73
    g69 Z ? A14,14 c-1 w0 g70 g73 w0 g71 g65 w0 g72 g14 w0 c1 s69
    : g69 c1 - s58 g16 r70,58 > ?
        A14,14 r72,58 w0 a70,69 g73 w0 a71,69 r71,58 g65 + w0 a72,69 g14 w0 u69
      : z22 g69 s23 { g22 g23 G f1 g22 g23 + c1 U s24 r70,24 g16 < ? g24 c1 + s22 : g24 s23 ; b0 }
        g22 c1 - t27 c0 G ? r71,27 g65 + s41 A14,14 r72,27 w0 : g65 s41 A14,14 c-1 w0 ;
        z22 g69 s23 { g22 g23 G f1 g22 g23 + c1 U s24 r70,24 g73 L ? g24 c1 + s22 : g24 s23 ; b0 }
        g22 c1 - s27
        B g27 c0 G ? r71,27 g41 G f1 ;
          g27 c0 G I r70,27 g73 = I g27 : g27 c1 + ; : c0 ; s74 g27 c1 + s75
          { g75 g69 G f1 r71,75 g41 > f1 u75 b0 }
          g69 g75 - t42 c0 > ? g74 c1 + t58 g75 ! ?
            a70,58 a70,75 g42 c2 ( M a71,58 a71,75 g42 c2 ( M a72,58 a72,75 g42 c2 ( M ; ;
          a70,74 g73 w0 a71,74 g41 w0 a72,74 g14 w0 g74 c1 + g42 + s69 ; ; ;
    u14 g15 g67 + s15 b2 ; ; u15 b0 }
g69 Z ? c-1 R ; g69 c1 - s58 r71,58 t63 c4 < ? c-1 R ; r72,58 s64
z13 g64 s18 { g18 c0 < f1 u13 X14,18 s18 b0 }
g13 s15 g64 s18
{ g15 c1 < f1 C15 g18 + c1 p0 a10,15 X10,18 w0 a11,15 X11,18 w0 a59,15 X12,18 w0
  X13,18 s65 A56,15 g65 w0 a12,15 g65 w0 a60,15 c0 w0 a61,15 c0 w0 a62,15 c0 w0 X14,18 s18 d15 b0 }
z19 z20 z15
{ g15 g14 G f1 C15 g15 + y0 Z ?
    X10,15 s29 X11,15 s30 X12,15 s67 X13,15 s65
    { g20 g13 G f1 g20 c1 + s58 r10,58 g29 G f1 u20 b0 }
    z22 g13 s23 { g22 g23 G f1 g22 g23 + c1 + c1 U s24 r11,24 g30 < ? g24 s22 : g24 c1 - s23 ; b0 }
    g22 s21 g20 g21 < ? g20 c1 + s25 g21 s26 : g21 c1 + s25 g20 s26 ;
    g25 g26 L ? g26 g25 - c2 L ?
      z41 g25 s27 { g27 g26 > f1 g41 g65 G f1 r12,27 t42 c0 > ? g65 g41 - s66 g42 g66 < ? g42 s66 ;
        a12,27 g42 g66 - w0 a62,27 r62,27 g66 + w0 g41 g66 + s41 ; u27 b0 }
      z16 z38 { g38 g41 G f1 g16 g67 G f1 g29 g16 + s58 x1,58 t17 g7 L ? o9,17 t42 c1 & ? g9 g17 + g42 c4 | p0 u38 ; ; u16 b0 }
    : A44,19 g15 w0 A45,19 g25 w0 A46,19 g26 w0 u19 z16
      { g16 g67 G f1 g29 g16 + s58 x1,58 t17 g7 L ? o9,17 t42 c1 & ? g9 g17 + g42 c8 | p0 ; ; u16 b0 } ; ; ; u15 b0 }
z28 z15
{ g15 g13 > f1
  g15 Z ? z29 z30 : r10,15 r59,15 + s29 r11,15 r59,15 + s30 ;
  g15 g13 = ? g2 s31 g4 s32 : g15 c1 + s58 r10,58 s31 r11,58 s32 ;
  g29 g31 ! g30 g32 ! | ?
    { g29 g31 G f1 g30 g32 G f1 x1,29 x3,30 ! f1 u29 u30 b0 }
    { g31 g29 L f1 g32 g30 L f1 g31 c1 - s22 g32 c1 - s23 x1,22 x3,23 ! f1 g22 s31 g23 s32 b0 }
    g31 g29 - s22 g32 g30 - s23 g22 g23 | ?
      g22 g23 + c900 > ? c-2 R ;
      g22 Z ? g23 s33 : g23 Z ? g22 s33 : g22 c1 = g23 c1 = & ? c2 s33 : g1 g3 g29 g31 g30 g32 C19 k5 s33 ; ; ;
      z34 z35 g29 s16 { g16 g31 G f1 x1,16 s17 x6,17 Z ? u34 u35 : o9,17 c12 & ? u35 ; ; u16 b0 }
      g30 s16 { g16 g32 G f1 x3,16 t17 c65534 G ? u34 u35 : o9,17 c12 & ? u35 ; ; u16 b0 }
      A32,28 g29 w0 A33,28 g30 w0 A34,28 g31 w0 A35,28 g32 w0 A36,28 g33 w0 A37,28 g34 w0 A38,28 g35 w0
      A39,28 g15 w0 A40,28 g15 c1 + w0 u28 ; ; u15 b0 }
g28 Z ? c0 R ;
c1 s36
{ g36 Z f1 z36 z37 z15
  { g15 g28 G f1 B g37 Z f0 g37 c1 - s38
    X36,38 X38,38 - t39 c0 > I g39 c1 + c1 ) : c0 ; s39
    X36,15 X38,15 - t40 c0 > I g40 c1 + c1 ) : c0 ; s40
    g39 g40 + Z f0 X36,38 X36,15 + c80 > f0 X34,15 X32,38 - X35,15 X33,38 - + c240 > f0
    z41 z42 X40,38 s25 X39,15 s26 g25 s27
    { g27 g26 > f1 r62,27 c0 > ? c1 s42 b2 ; g41 r12,27 + s41 u27 b0 }
    g42 f0 g41 g39 g40 + G f0
    X32,38 s29 X33,38 s30 X34,15 s31 X35,15 s32 g1 g3 g29 g31 g30 g32 C19 k5 s33
    g25 s27 { g27 g26 > f1 a12,27 c0 w0 u27 b0 }
    A34,38 g31 w0 A35,38 g32 w0 A40,38 X40,15 w0 A36,38 g33 w0
    z34 z35 g29 s16 { g16 g31 G f1 x1,16 s17 x6,17 Z ? u34 u35 : o9,17 c12 & ? u35 ; ; u16 b0 }
    g30 s16 { g16 g32 G f1 x3,16 t17 c65534 G ? u34 u35 : o9,17 c12 & ? u35 ; ; u16 b0 }
    A37,38 g34 w0 A38,38 g35 w0 c1 s36 u15 b1 ;
    g37 g15 ! ? A32,37 X32,15 w0 A33,37 X33,15 w0 A34,37 X34,15 w0 A35,37 X35,15 w0 A36,37 X36,15 w0
      A37,37 X37,15 w0 A38,37 X38,15 w0 A39,37 X39,15 w0 A40,37 X40,15 w0 ; u37 u15 b0 } g37 s28 b0 }
C42 c0 g28 c2 ( F C43 c0 g28 c2 ( F z43 z15 { g15 g28 G f1 g43 X36,15 + s43 u15 b0 }
z15
{ g15 g28 G f1 X36,15 X38,15 - t39 c0 > ? g39 c1 + c1 ) s39
    g15 c0 > ? g15 c1 - s58 X40,58 s25 z41 X39,15 s27
      { g27 g25 < f1 g41 g39 G f1 r12,27 t42 c0 > ? g39 g41 - s66 g42 g66 < ? g42 s66 ;
        a12,27 g42 g66 - w0 a60,27 r60,27 g66 + w0 g41 g66 + s41 ; d27 b0 } A42,15 g41 w0 ;
    g15 g28 c1 - < ? g15 c1 + s58 X39,58 s26 X36,58 X38,58 - t40 c0 > I g40 c1 + c1 ) : c0 ; s40
      z42 X40,15 s27 { g27 g26 > f1 g42 r12,27 + s42 u27 b0 } g39 s38
      g40 c0 > ? g42 g39 g40 + < ? g42 g39 * g39 g40 + / t58 g38 < ? g58 s38 ; ; ;
      z41 X40,15 s27
      { g27 g26 > f1 g41 g38 G f1 r12,27 t42 c0 > ? g38 g41 - s66 g42 g66 < ? g42 s66 ;
        a12,27 g42 g66 - w0 a61,27 r61,27 g66 + w0 g41 g66 + s41 ; u27 b0 } A43,15 g41 w0 ; ; u15 b0 }
g19 c0 > ?
  g13 c1 + s41 A47,41 g41 w0 g13 s27 { g27 c1 < f1 r12,27 c0 > ? g27 s41 ; A47,27 g41 w0 d27 b0 } z15
  { g15 g19 G f1 X44,15 s18 X45,15 s25 X46,15 s26 X10,18 s29 X12,18 s67 X13,18 s65 z38 g25 g26 + c1 U s24 z22
    { g38 g65 G f1 g22 Z ? g24 s27 : g25 s27 ;
      { g27 g13 > f1 r12,27 c0 > f1 X47,27 s27 b0 }
      g22 Z ? g24 s58 : g25 s58 ; { g58 g27 G f1 X47,58 s41 A47,58 g27 w0 g41 s58 b0 }
      g27 g26 > ? g22 c1 = f2 c1 s22 b1 ;
      r12,27 s42 g65 g38 - s66 g42 g66 < ? g42 s66 ; a12,27 g42 g66 - t42 w0 a62,27 r62,27 g66 + w0
      g38 g66 + s38 g42 Z ? A47,27 g27 c1 + w0 ; b0 }
    z16 z41 { g41 g38 G f1 g16 g67 G f1 g29 g16 + s58 x1,58 t17 g7 L ? o9,17 t42 c1 & ? g9 g17 + g42 c4 | p0 u41 ; ; u16 b0 } u15 b0 } ;
z44 z15
{ g15 g28 G f1 X37,15 s34
  X38,15 g34 > ? X32,15 s16 X34,15 s31 { g16 g31 G f1 x1,16 s17 o9,17 c4 & ? u34 ; u16 b0 }
    X33,15 s16 X35,15 s32 { g16 g32 G f1 x3,16 t17 g7 L ? o9,17 c4 & ? u34 ; ; u16 b0 } ;
  g34 X38,15 < ? X36,15 g34 - t39 c0 > I g39 c1 + c1 ) : c0 ; s39
    g15 c0 > ? X42,15 t41 g39 < ? g15 c1 - s58 X40,58 s25 X39,15 s27
      { g27 g25 < f1 g41 g39 G f1 r12,27 t42 c0 > ? g39 g41 - s66 g42 g66 < ? g42 s66 ;
        a12,27 g42 g66 - w0 a60,27 r60,27 g66 + w0 g41 g66 + s41 ; d27 b0 } A42,15 g41 w0 ; ;
    g15 g28 c1 - < ? X43,15 t41 g39 < ? g15 c1 + s58 X39,58 s26 X40,15 s27
      { g27 g26 > f1 g41 g39 G f1 r12,27 t42 c0 > ? g39 g41 - s66 g42 g66 < ? g42 s66 ;
        a12,27 g42 g66 - w0 a61,27 r61,27 g66 + w0 g41 g66 + s41 ; u27 b0 } A43,15 g41 w0 ; ; ;
  X36,15 s33 g15 Z I g33 : g34 X42,15 c1 ( + ; s39 g15 g28 c1 - = I g33 : g34 X43,15 c1 ( + ; s40
  g33 s35 g39 g35 < ? g39 s35 ; g40 g35 < ? g40 s35 ; A41,15 g35 w0 g44 g35 + s44 u15 b0 }
g43 g44 - c1 ) c1 ( c1 + s45 z46
g45 g63 L ? z15
  { g15 g28 c1 - G f1 X40,15 s25 g15 c1 + s58 X39,58 s26 z41 g25 s27 { g27 g26 > f1 g41 r12,27 + s41 u27 b0 }
    g41 g45 G ? g41 c1 ) s42 z38 g25 s27
      { g27 g26 > f1 r12,27 t66 c0 > ? g38 g66 + g42 > ?
          r61,27 r62,27 + g42 g38 - + s58 g1 g9 g7 r10,27 r59,27 g58 k11 s58
          A48,46 r10,27 g58 + w0 A49,46 r11,27 g58 + w0 A50,46 g15 w0 u46 b3 ; g38 g66 + s38 ; u27 b0 } ; u15 b0 } ;
g0 g43 W51 g46 Z ? g2 g4 + c950 > ? c-3 R ; ; z47 z48 z49 z50
{ g50 g46 > f1
  g50 g46 < ? X48,50 s51 X49,50 s52 X50,50 c1 + s53 : g2 s51 g4 s52 g28 s53 ;
  g53 g49 - c2 G g51 g47 - g52 g48 - + c12 > & ?
    z54 g49 s15 { g15 g53 G f1 g54 X36,15 X41,15 - + s54 u15 b0 } g54 c1 ) c1 ( c1 + s55
    g47 s56 g48 s57 g49 s15
    { g15 g53 c1 - G f1 X40,15 s25 g15 c1 + s58 X39,58 s26 z41 g25 s27 { g27 g26 > f1 g41 r12,27 + s41 u27 b0 }
      g41 g55 G ? g41 c1 ) s42 z38 g25 s27
        { g27 g26 > f1 r12,27 t66 c0 > ? g38 g66 + g42 > ?
            r61,27 r62,27 + g42 g38 - + s58 g1 g9 g7 r10,27 r59,27 g58 k11 s58
            r10,27 g58 + s29 r11,27 g58 + s30
            g0 g56 g29 g56 - g57 g30 g57 - k10 c0 < ? c-4 R ;
            g29 c1 + s56 g30 c1 + s57 b3 ; g38 g66 + s38 ; u27 b0 } ; u15 b0 }
    g0 g56 g51 g56 - g57 g52 g57 - k10 c0 < ? c-4 R ;
  : g0 g47 g51 g47 - g48 g52 g48 - k10 c0 < ? c-4 R ; ;
  g50 g46 < ? g51 c1 + s47 g52 c1 + s48 g53 s49 ; u50 b0 } C31`],
];

const WASM_TYPES = [
  [3, 1], [7, 1], [14, 1], [9, 1], [14, 1], [7, 1], [13, 1], [2, 1], [16, 1], [5, 0], [5, 1], [6, 1], [1, 1],
];
const WASM_EXPORTS = [
  ['scanLines', 0], ['trimPreSuf', 1], ['internMiddle', 2],
  ['scanAndInternOld', 3], ['scanAndInternNew', 4],
  ['formatPatch', 8], ['solveCertifiedWasm', 12],
];

function buildWasmBinary() {
  const out = new Uint8Array(32768), sec = new Uint8Array(30720), fn = new Uint8Array(12288);
  let p = 8;
  out[0] = 0; out[1] = 0x61; out[2] = 0x73; out[3] = 0x6d; out[4] = 1;
  const pushSec = (id, len) => { out[p++] = id; p = writeUleb(out, p, len); out.set(sec.subarray(0, len), p); p += len; };
  const wStr = (u, pos, s) => { pos = writeUleb(u, pos, s.length); for (let i = 0; i < s.length; i++) u[pos++] = s.charCodeAt(i); return pos; };

  let sp = writeUleb(sec, 0, WASM_TYPES.length);
  for (let i = 0; i < WASM_TYPES.length; i++) {
    const [np, nr] = WASM_TYPES[i];
    sec[sp++] = 0x60; sp = writeUleb(sec, sp, np);
    for (let j = 0; j < np; j++) sec[sp++] = I32;
    sp = writeUleb(sec, sp, nr);
    for (let j = 0; j < nr; j++) sec[sp++] = I32;
  }
  pushSec(1, sp);

  sp = 0; sec[sp++] = 1; sp = wStr(sec, sp, 'env'); sp = wStr(sec, sp, 'mem');
  sec[sp++] = 2; sec[sp++] = 1; sp = writeUleb(sec, sp, 320); sp = writeUleb(sec, sp, 8192);
  pushSec(2, sp);

  sp = writeUleb(sec, 0, WASM_FUNCS.length);
  for (let i = 0; i < WASM_FUNCS.length; i++) sec[sp++] = i;
  pushSec(3, sp);

  sp = writeUleb(sec, 0, WASM_EXPORTS.length);
  for (let i = 0; i < WASM_EXPORTS.length; i++) { sp = wStr(sec, sp, WASM_EXPORTS[i][0]); sec[sp++] = 0; sec[sp++] = WASM_EXPORTS[i][1]; }
  pushSec(7, sp);

  sp = writeUleb(sec, 0, WASM_FUNCS.length);
  for (let i = 0; i < WASM_FUNCS.length; i++) {
    const [locals, src] = WASM_FUNCS[i];
    let fp = writeUleb(fn, 0, locals.length);
    for (let j = 0; j < locals.length; j++) { fp = writeUleb(fn, fp, locals[j][0]); fn[fp++] = locals[j][1]; }
    fp = decodeAsm(src, fn, fp);
    fn[fp++] = 0x0b;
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

let scratchStartsA = new Int32Array(4096), scratchEndsA = new Int32Array(4096);
let scratchStartsB = new Int32Array(4096), scratchEndsB = new Int32Array(4096);
let scratchOpKind = new Uint8Array(512), scratchOpX = new Int32Array(512), scratchOpY = new Int32Array(512);
let cachedBuf = null, cachedNodeBuf = null, cachedI32 = null, cachedU16 = null, cachedU8 = null;

function ensureWasmMem(needBytes) {
  if (wasmCore === null) wasmCore = getWasmCore();
  const mem = wasmCore.memory;
  if (mem.buffer.byteLength < needBytes) mem.grow(((needBytes - mem.buffer.byteLength + 65535) >>> 16) + 32);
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
  for (let i = 0; i < len; i++) { const v = u16[start + i]; out[i] = u16[cntBBase + v] === 0 ? -1 : v; }
  return out;
}
function u16BToSignedI32(u16, start, len) {
  const out = new Int32Array(len);
  for (let i = 0; i < len; i++) { const v = u16[start + i]; out[i] = v >= 65534 ? -2 : v; }
  return out;
}

// ============================================================================
// Core WASM solver + formatter (L2-resident 4096-slot fast path + auto retry)
// ============================================================================

function runCertifiedSlotPass(wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntA, pCntB, maxId, prefix, scratchBase, pChO, pChP, pChDels, pChIns, maxSlots) {
  const rSlots = maxSlots + 4;
  const pPosB = scratchBase;
  const pFlags = align8(pPosB + (maxId + 4) * 2);
  const pUA = align8(pFlags + maxId + 16), pUB = align8(pUA + rSlots * 4), pUSpan = align8(pUB + rSlots * 4);
  const pUW = align8(pUSpan + rSlots * 4), pUPrev = align8(pUW + rSlots * 4), pUInLis = align8(pUPrev + rSlots * 4);
  const pFrontB = align8(pUInLis + rSlots + 16), pFrontW = align8(pFrontB + rSlots * 4), pFrontRun = align8(pFrontW + rSlots * 4);
  const pRunA = align8(pFrontRun + rSlots * 4), pRunB = align8(pRunA + rSlots * 4), pRunSpan = align8(pRunB + rSlots * 4);
  const pRunW = align8(pRunSpan + rSlots * 4), pRunFree = align8(pRunW + rSlots * 4), pRunLG = align8(pRunFree + rSlots * 4);
  const pRunRG = align8(pRunLG + rSlots * 4), pRunPair = align8(pRunRG + rSlots * 4);
  const pSmallV = align8(pRunPair + rSlots * 4), pChunkVP = align8(pSmallV + 8192), pChunkVC = align8(pChunkVP + 8192);
  const pChunkOff = align8(pChunkVC + 8192), pOpKind = align8(pChunkOff + 4096), pOpX = align8(pOpKind + 2048), pOpY = align8(pOpX + 4096);
  const pGX0 = align8(pOpY + 4096), pGY0 = align8(pGX0 + rSlots * 4), pGX1 = align8(pGY0 + rSlots * 4), pGY1 = align8(pGX1 + rSlots * 4);
  const pGC = align8(pGY1 + rSlots * 4), pGU = align8(pGC + rSlots * 4), pGPot = align8(pGU + rSlots * 4);
  const pGLAnc = align8(pGPot + rSlots * 4), pGRAnc = align8(pGLAnc + rSlots * 4), pGW = align8(pGRAnc + rSlots * 4);
  const pTakeL = align8(pGW + rSlots * 4), pTakeR = align8(pTakeL + rSlots * 4);
  const pWideRun = align8(pTakeR + rSlots * 4), pWideLo = align8(pWideRun + rSlots * 4), pWideHi = align8(pWideLo + rSlots * 4);
  const pNextFree = align8(pWideHi + rSlots * 4), pSplitA = align8(pNextFree + rSlots * 4), pSplitB = align8(pSplitA + rSlots * 4), pSplitG = align8(pSplitB + rSlots * 4);
  const pChunkTr = align8(pSplitG + rSlots * 4);
  ensureWasmMem(align8(pChunkTr + 2048 * 1024));

  const i32 = cachedI32, cb = pCtx >> 2;
  i32[cb+0]=pAIdsMid; i32[cb+1]=midN; i32[cb+2]=pBIdsMid; i32[cb+3]=midM; i32[cb+4]=pCntA; i32[cb+5]=pCntB;
  i32[cb+6]=maxId; i32[cb+7]=prefix; i32[cb+8]=pPosB; i32[cb+9]=pFlags; i32[cb+10]=pUA; i32[cb+11]=pUB;
  i32[cb+12]=pUSpan; i32[cb+13]=pUW; i32[cb+14]=pUPrev; i32[cb+15]=pUInLis; i32[cb+16]=pFrontB; i32[cb+17]=pFrontW;
  i32[cb+18]=pFrontRun; i32[cb+19]=pSmallV; i32[cb+20]=pChunkVP; i32[cb+21]=pChunkVC; i32[cb+22]=pChunkOff; i32[cb+23]=pOpKind;
  i32[cb+24]=pOpX; i32[cb+25]=pOpY; i32[cb+26]=pChunkTr; i32[cb+27]=pChO; i32[cb+28]=pChP; i32[cb+29]=pChDels;
  i32[cb+30]=pChIns; i32[cb+31]=0; i32[cb+32]=pGX0; i32[cb+33]=pGY0; i32[cb+34]=pGX1; i32[cb+35]=pGY1;
  i32[cb+36]=pGC; i32[cb+37]=pGU; i32[cb+38]=pGPot; i32[cb+39]=pGLAnc; i32[cb+40]=pGRAnc; i32[cb+41]=pGW;
  i32[cb+42]=pTakeL; i32[cb+43]=pTakeR; i32[cb+44]=pWideRun; i32[cb+45]=pWideLo; i32[cb+46]=pWideHi; i32[cb+47]=pNextFree;
  i32[cb+48]=pSplitA; i32[cb+49]=pSplitB; i32[cb+50]=pSplitG; i32[cb+53]=pRunA; i32[cb+54]=pRunB; i32[cb+55]=pRunSpan;
  i32[cb+56]=pRunW; i32[cb+57]=pRunFree; i32[cb+58]=pRunLG; i32[cb+59]=pRunRG; i32[cb+60]=pRunPair; i32[cb+61]=maxSlots;
  return wasm.solveCertifiedWasm(pCtx);
}

function solveInternedAndFormatWasm(
  wasm, pCtx, ptrA, pStartsA, n, ptrB, pStartsB, m,
  prefix, midN, midM, maxId, pAIdsMid, pBIdsMid, pCntA, pCntB,
  workBase, jsonMode, oldBareIdx, newBareIdx, directOutPtr, directOutCap,
) {
  const saBase = pStartsA >> 2, sbBase = pStartsB >> 2, minMid = midN < midM ? midN : midM;
  const maxCh = midN + midM + 4;
  const pChO = workBase, pChP = align8(pChO + maxCh * 4), pChDels = align8(pChP + maxCh * 4), pChIns = align8(pChDels + maxCh * 4);
  const scratchBase = align8(pChIns + maxCh * 4);

  let numCh = 0;
  if (midN === 0 && midM === 0) numCh = 0;
  else if (midN === 0) { ensureWasmMem(scratchBase); cachedI32[pChO>>2]=prefix; cachedI32[pChP>>2]=prefix; cachedI32[pChDels>>2]=0; cachedI32[pChIns>>2]=midM; numCh=1; }
  else if (midM === 0) { ensureWasmMem(scratchBase); cachedI32[pChO>>2]=prefix; cachedI32[pChP>>2]=prefix; cachedI32[pChDels>>2]=midN; cachedI32[pChIns>>2]=0; numCh=1; }
  else {
    const fastSlots = minMid < 4096 ? minMid + 4 : 4096;
    numCh = runCertifiedSlotPass(wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntA, pCntB, maxId, prefix, scratchBase, pChO, pChP, pChDels, pChIns, fastSlots);
    if (numCh === -5) {
      numCh = runCertifiedSlotPass(wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntA, pCntB, maxId, prefix, scratchBase, pChO, pChP, pChDels, pChIns, minMid + 4);
    }
    const i32 = cachedI32, cb = pCtx >> 2;
    if (numCh < 0) {
      const upperBound = i32[cb + 51] > 0 ? i32[cb + 51] : midN + midM;
      const subA = u16AToSignedI32(cachedU16, pAIdsMid >> 1, midN, pCntB >> 1);
      const subB = u16BToSignedI32(cachedU16, pBIdsMid >> 1, midM);
      const tmpChanges = myersExactPrunedJs(subA, midN, subB, midM, upperBound);
      const chOB = pChO>>2, chPB = pChP>>2, chDB = pChDels>>2, chIB = pChIns>>2;
      numCh = tmpChanges.length;
      for (let k = 0; k < numCh; k++) { const tc = tmpChanges[k]; i32[chOB+k]=prefix+tc.o; i32[chPB+k]=prefix+tc.p; i32[chDB+k]=tc.dels; i32[chIB+k]=tc.ins; }
    } else if (i32[cb + 52] !== 0) {
      const aBase = pAIdsMid>>1, bBase = pBIdsMid>>1, cntBBase = pCntB>>1;
      const chOB = pChO>>2, chPB = pChP>>2, chDB = pChDels>>2, chIB = pChIns>>2;
      const mergedO = [], mergedP = [], mergedD = [], mergedI = [];
      const pushM = (o, p, d, ins) => {
        const len = mergedO.length;
        if (len > 0 && mergedO[len-1] + mergedD[len-1] === o && mergedP[len-1] + mergedI[len-1] === p) { mergedD[len-1]+=d; mergedI[len-1]+=ins; }
        else { mergedO.push(o); mergedP.push(p); mergedD.push(d); mergedI.push(ins); }
      };
      for (let k = 0; k < numCh; k++) {
        const d = i32[chDB+k], ins = i32[chIB+k];
        if (d < 0 || ins < 0) {
          const baseA = i32[chOB+k], baseB = i32[chPB+k], cn = -d, cm = -ins;
          const tcList = myersExactPrunedJs(u16AToSignedI32(cachedU16, aBase+baseA, cn, cntBBase), cn, u16BToSignedI32(cachedU16, bBase+baseB, cm), cm, cn + cm);
          for (let j = 0; j < tcList.length; j++) { const tc = tcList[j]; pushM(prefix+baseA+tc.o, prefix+baseB+tc.p, tc.dels, tc.ins); }
        } else pushM(i32[chOB+k], i32[chPB+k], d, ins);
      }
      numCh = mergedO.length;
      for (let k = 0; k < numCh; k++) { i32[chOB+k]=mergedO[k]; i32[chPB+k]=mergedP[k]; i32[chDB+k]=mergedD[k]; i32[chIB+k]=mergedI[k]; }
    }
  }

  const i32 = cachedI32, pHunkBounds = scratchBase;
  const totalCaseBytes = (i32[saBase + n] - i32[saBase]) + (i32[sbBase + m] - i32[sbBase]) + (n + m) * 8 + numCh * 80 + 4096;
  let useDirect = directOutPtr > 0 && directOutCap >= totalCaseBytes, maxOutBytes = totalCaseBytes;
  if (!useDirect) {
    let hunkRawBytes = 0, hunkLines = 0;
    const chOB = pChO>>2, chPB = pChP>>2, chDB = pChDels>>2, chIB = pChIns>>2;
    for (let k = 0; k < numCh; k++) {
      const o = i32[chOB+k], p = i32[chPB+k], d = i32[chDB+k], ins = i32[chIB+k];
      const o0 = o > CONTEXT ? o - CONTEXT : 0, o1 = o + d + CONTEXT < n ? o + d + CONTEXT : n;
      hunkRawBytes += (i32[saBase+o1] - i32[saBase+o0]) + (i32[sbBase+p+ins] - i32[sbBase+p]);
      hunkLines += (o1 - o0) + ins;
    }
    maxOutBytes = hunkRawBytes + hunkLines * 8 + numCh * 80 + 4096;
    useDirect = directOutPtr > 0 && directOutCap >= maxOutBytes;
  }
  const pOut = useDirect ? directOutPtr : align8(pHunkBounds + (maxCh * 2 + 4) * 4);
  ensureWasmMem(useDirect ? align8(pHunkBounds + (maxCh * 2 + 4) * 4) : align8(pOut + maxOutBytes));
  const outLen = wasm.formatPatch(ptrA, pStartsA, n, ptrB, pStartsB, m, pChO, pChP, pChDels, pChIns, numCh, pOut, pHunkBounds, jsonMode ? 1 : 0, oldBareIdx, newBareIdx);
  return { pOut, outLen, usedDirect: useDirect };
}

// ============================================================================
// WASM-accelerated fast path for run({ old, new })
// ============================================================================

function runWasmAscii(oldText, newText) {
  const lenA = oldText.length, lenB = newText.length, pCtx = 64, pMeta = 320, ptrA = 384;
  const ptrB = align8(ptrA + lenA + 16), pStartsA = align8(ptrB + lenB + 16);
  const wasm = ensureWasmMem(Math.max(pStartsA + (lenA + lenB + 64) * 4, 20 * 1024 * 1024));
  if (cachedNodeBuf.write(oldText, ptrA, lenA + 4, 'utf8') !== lenA || cachedNodeBuf.write(newText, ptrB, lenB + 4, 'utf8') !== lenB) return null;

  const n = wasm.scanLines(ptrA, lenA, pStartsA), pStartsB = align8(pStartsA + (n + 2) * 4), m = wasm.scanLines(ptrB, lenB, pStartsB);
  const prefix = wasm.trimPreSuf(ptrA, pStartsA, n, ptrB, pStartsB, m, pMeta), suffix = cachedI32[pMeta >> 2];
  const midN = n - prefix - suffix, midM = m - prefix - suffix;
  if (midN >= 65530 || midM >= 65530) return null;

  let htSize = 64; const minHt = midN + (midN >> 2) + 16; while (htSize < minHt) htSize <<= 1;
  const pAIds = align8(pStartsB + (m + 2) * 4), pBIds = align8(pAIds + (midN + 4) * 2);
  const pCntA = align8(pBIds + (midM + 4) * 2), pCntB = align8(pCntA + (midN + 4) * 2);
  const workBase = align8(pCntB + (midN + 4) * 2), pHt = workBase, pFirstPosA = align8(pHt + htSize * 4);
  ensureWasmMem(align8(pFirstPosA + (midN + 4) * 2));

  let maxId = 0;
  if (midN > 0 && midM > 0) maxId = wasm.internMiddle(ptrA, pStartsA, ptrB, pStartsB, prefix, midN, midM, htSize, pHt, pAIds, pBIds, pCntA, pCntB, pFirstPosA);
  const res = solveInternedAndFormatWasm(
    wasm, pCtx, ptrA, pStartsA, n, ptrB, pStartsB, m, prefix, midN, midM, maxId, pAIds, pBIds, pCntA, pCntB,
    workBase, false, n > 0 && cachedU8[ptrA + lenA - 1] !== 10 ? n - 1 : -1, m > 0 && cachedU8[ptrB + lenB - 1] !== 10 ? m - 1 : -1, 0, 0,
  );
  return res === null ? null : cachedNodeBuf.toString('latin1', res.pOut, res.pOut + res.outLen);
}

// ============================================================================
// Zero-JSON.parse / Zero-JSON.stringify Fused SIMD128 Block-Sync fast path
// ============================================================================

function skipWs(buf, pos, end) {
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
  pos = skipWs(buf, pos, end); if (pos >= end) return -1;
  const b = buf[pos];
  if (b === 34) return skipJsonString(buf, pos, end);
  if (b === 123) {
    pos = skipWs(buf, pos + 1, end); if (pos < end && buf[pos] === 125) return pos + 1;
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
    pos = skipWs(buf, pos + 1, end); if (pos < end && buf[pos] === 93) return pos + 1;
    while (pos < end) {
      pos = skipJsonValue(buf, pos, end); if (pos < 0) return -1;
      pos = skipWs(buf, pos, end); if (pos >= end) return -1;
      if (buf[pos] === 44) { pos = skipWs(buf, pos + 1, end); continue; }
      if (buf[pos] === 93) return pos + 1;
      return -1;
    }
    return -1;
  }
  while (pos < end) { const c = buf[pos]; if (c === 44 || c === 125 || c === 93 || c === 32 || c === 10 || c === 13 || c === 9) break; pos++; }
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
  const pStartsA = align8(pOutArr + outArrCap);
  const pStartsB = align8(pStartsA + (slotMax + 6) * 4);
  const pAIds = align8(pStartsB + (slotMax + 6) * 4);
  const pBIds = align8(pAIds + (slotMax + 6) * 2);
  const pCntA = align8(pBIds + (slotMax + 6) * 2);
  const pCntB = align8(pCntA + (slotMax + 6) * 2);
  const pFirstPosA = align8(pCntB + (slotMax + 6) * 2);
  const workBase0 = align8(pFirstPosA + (slotMax + 6) * 2);
  const pHt = workBase0; // reused by solver after scanAndInternNew finishes!

  ensureWasmMem(Math.max(workBase0 + 2 * 1024 * 1024, 20 * 1024 * 1024));
  let rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);

  let pos = skipWs(rawBuf, 0, rawLen);
  if (pos >= rawLen || rawBuf[pos] !== 91) return null;
  pos = skipWs(rawBuf, pos + 1, rawLen);
  if (pos < rawLen && rawBuf[pos] === 93) { pos = skipWs(rawBuf, pos + 1, rawLen); return pos === rawLen ? new Uint8Array([91, 93]) : null; }

  let outCursor = 0, flushedChunks = null;
  const writeByte = (b) => {
    if (outCursor >= outArrCap) { if (flushedChunks === null) flushedChunks = []; flushedChunks.push(cachedU8.slice(pOutArr, pOutArr + outCursor)); outCursor = 0; }
    cachedU8[pOutArr + outCursor++] = b;
  };
  const writeAscii = (s) => {
    if (outCursor + s.length > outArrCap) { if (flushedChunks === null) flushedChunks = []; flushedChunks.push(cachedU8.slice(pOutArr, pOutArr + outCursor)); outCursor = 0; }
    for (let i = 0; i < s.length; i++) cachedU8[pOutArr + outCursor++] = s.charCodeAt(i);
  };

  writeByte(91);
  let caseIdx = 0;
  const metaBase = pMeta >> 2, aBase = pAIds >> 1, bBase = pBIds >> 1, cABase = pCntA >> 1, cBBase = pCntB >> 1;

  while (pos < rawLen) {
    if (rawBuf[pos] !== 123) return null;
    pos = skipWs(rawBuf, pos + 1, rawLen);

    let gotOld = false, gotNew = false, n = 0, bareA = 0, maxId = 0, m = 0, bareB = 0;

    while (pos < rawLen && rawBuf[pos] !== 125) {
      const kAfterInput = matchKey(rawBuf, pos, rawLen, 'input');
      if (kAfterInput >= 0) {
        pos = skipWs(rawBuf, kAfterInput, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
        pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 123) return null;
        pos = skipWs(rawBuf, pos + 1, rawLen);

        while (pos < rawLen && rawBuf[pos] !== 125) {
          const kOld = matchKey(rawBuf, pos, rawLen, 'old');
          const kNew = kOld < 0 ? matchKey(rawBuf, pos, rawLen, 'new') : -1;
          if (kOld >= 0) {
            pos = skipWs(rawBuf, kOld, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 34) return null;
            cachedI32[metaBase] = slotMax;
            n = wasm.scanAndInternOld(pRaw, pos, rawLen, pStartsA, pMeta, pHt, pAIds, pCntA, pFirstPosA);
            if (n < 0) return null;
            pos = cachedI32[metaBase]; bareA = cachedI32[metaBase + 1]; maxId = cachedI32[metaBase + 3]; gotOld = true;
          } else if (kNew >= 0) {
            if (!gotOld) return null;
            pos = skipWs(rawBuf, kNew, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 34) return null;
            cachedI32[metaBase] = slotMax;
            m = wasm.scanAndInternNew(pRaw, pos, rawLen, pStartsB, pMeta, pStartsA, n, bareA, pHt, pAIds, pBIds, pCntA, pCntB, pFirstPosA);
            if (m < 0) return null;
            pos = cachedI32[metaBase]; bareB = cachedI32[metaBase + 1]; gotNew = true;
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

    // O(1) integer LCP & LCS trimming directly on u16 interned IDs
    const u16 = cachedU16;
    let prefix = 0; const minNM = n < m ? n : m;
    while (prefix < minNM) {
      const id = u16[aBase + prefix];
      if (id !== u16[bBase + prefix]) break;
      u16[cABase + id]--; u16[cBBase + id]--;
      prefix++;
    }
    if (prefix === n && prefix === m) {
      writeAscii(`"${FORMAT} old=${n} new=${n} hunks=0 deleted=0 inserted=0\\n"`);
    } else {
      let suffix = 0; const maxSuf = minNM - prefix;
      while (suffix < maxSuf) {
        const id = u16[aBase + n - 1 - suffix];
        if (id !== u16[bBase + m - 1 - suffix]) break;
        u16[cABase + id]--; u16[cBBase + id]--;
        suffix++;
      }
      const midN = n - prefix - suffix, midM = m - prefix - suffix;
      const res = solveInternedAndFormatWasm(
        wasm, pCtx, pRaw, pStartsA, n, pRaw, pStartsB, m, prefix, midN, midM, maxId,
        pAIds + (prefix << 1), pBIds + (prefix << 1), pCntA, pCntB,
        workBase0, true, bareA ? n - 1 : -1, bareB ? m - 1 : -1,
        pOutArr + outCursor, outArrCap - outCursor,
      );
      if (res === null) return null;
      rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);
      if (res.usedDirect) outCursor += res.outLen;
      else {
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
    while (got < rawLen) { const n = readSync(fd, cachedU8, pRaw + got, rawLen - got, got); if (n <= 0) break; got += n; }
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

function scanLinesJs(text, isA) {
  const len = text.length; if (len === 0) return 0;
  let starts = isA ? scratchStartsA : scratchStartsB, ends = isA ? scratchEndsA : scratchEndsB, cap = starts.length, n = 0, i = 0;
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

export function run(input) {
  const oldText = input.old, newText = input.new;
  if (oldText === newText) {
    let lines = 0;
    if (oldText.length > 0) { let i = 0; for (;;) { const nl = oldText.indexOf('\n', i); lines++; if (nl === -1 || nl + 1 >= oldText.length) break; i = nl + 1; } }
    return `${FORMAT} old=${lines} new=${lines} hunks=0 deleted=0 inserted=0\n`;
  }
  const wasmOut = runWasmAscii(oldText, newText);
  return wasmOut !== null ? wasmOut : runJs(oldText, newText);
}
