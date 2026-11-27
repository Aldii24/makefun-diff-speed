'use strict';
// High-speed exact drop-in implementation of makefun-diff 1.0.0 (V16).
// - Zero-ESM CJS hot path with lazy split WASM modules (only 9 hot funcs built for cases.json)
// - 32B/iter Dual-SIMD128 raw-JSON scanner + packed (firstPosA<<16)|cntA interner (old)
// - 32B/iter Dual-SIMD128 Block-Sync scanner + packed (lastPosB<<16)|cntB interner (new) -> ZERO Step-1 pass
// - Theorem-L (O(G) Forward+Backward Kadane Exact Local Certified Splitting) + 3 KiB Bitset Pareto-LIS
// - O(1) direct single-gap emission & run-skipping (zero run-walking in solveLeafWasm)
// - Unified pure memory.copy raw/JSON patch formatter, with exact pure-JS fallback.

const { openSync, fstatSync, readSync, closeSync } = require('node:fs');

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

// ============================================================================
// Compact Zero-GC Symbolic Mnemonic WebAssembly SIMD128 Assembler
// ============================================================================

const I32 = 0x7f, I64 = 0x7e, V128 = 0x7b;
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

function emitEqIn(u, p, p1, p2, len, tmp, res) {
  const a = [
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
  ];
  for (let i = 0; i < a.length; i++) u[p++] = a[i];
  return p;
}

function emitHashIn(u, p, ptrL, startL, lenL, hL, tmpL, i64L) {
  const E = (a) => { for (let i = 0; i < a.length; i++) u[p++] = a[i]; };
  E([0x20, ptrL, 0x20, startL, 0x6a, 0x21, tmpL, 0x20, lenL, 0x41, 8, 0x4e, 0x04, 0x40]);
    E([0x20, tmpL, 0x29, 0, 0, 0x20, tmpL, 0x20, lenL, 0x6a, 0x41, 8, 0x6b, 0x29, 0, 0,
       0x85, 0x22, i64L, 0xa7, 0x20, i64L, 0x42, 32, 0x88, 0xa7, 0x73, 0x20, lenL, 0x73, 0x21, hL,
       0x20, lenL, 0x41, 16, 0x4e, 0x04, 0x40, 0x20, hL, 0x41]);
    p = writeSleb(u, p, -2048144789);
    E([0x6c, 0x20, tmpL, 0x20, lenL, 0x41, 1, 0x76, 0x6a, 0x41, 2, 0x6b, 0x28, 0, 0, 0x73, 0x21, hL, 0x0b]);
  E([0x05, 0x20, lenL, 0x41, 4, 0x4e, 0x04, 0x40, 0x20, lenL, 0x20, tmpL, 0x28, 0, 0, 0x73, 0x41]);
    p = writeSleb(u, p, -2048144789);
    E([0x6c, 0x20, tmpL, 0x20, lenL, 0x6a, 0x41, 4, 0x6b, 0x28, 0, 0, 0x73, 0x21, hL]);
  E([0x05, 0x41]); p = writeSleb(u, p, -2128831035);
    E([0x20, lenL, 0x73, 0x21, hL, 0x20, lenL, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 0, 0x73, 0x41]);
    p = writeSleb(u, p, 16777619); E([0x6c, 0x21, hL, 0x20, lenL, 0x41, 1, 0x4a, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 1, 0x73, 0x41]);
    p = writeSleb(u, p, 16777619); E([0x6c, 0x21, hL, 0x20, lenL, 0x41, 2, 0x4a, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 2, 0x73, 0x41]);
    p = writeSleb(u, p, 16777619); E([0x6c, 0x21, hL, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b]);
  E([0x20, hL, 0x20, hL, 0x41, 16, 0x76, 0x73, 0x41]);
  p = writeSleb(u, p, -2048144789);
  E([0x6c, 0x22, hL, 0x20, hL, 0x41, 13, 0x76, 0x73, 0x21, hL]);
  return p;
}

// Fast inline zero-allocation mnemonic decoder (optimized for Ignition/Sparkplug)
function decodeAsm(src, u, p) {
  const n = src.length;
  let i = 0;
  const rd = () => {
    let neg = 0, x = 0;
    if (i < n && src.charCodeAt(i) === 45) { neg = 1; i++; }
    while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { x = x * 10 + d; i++; } else break; }
    return neg ? -x : x;
  };
  while (i < n) {
    const ch = src.charCodeAt(i++);
    if (ch <= 32) continue;
    let v = 0;
    if (ch === 103) { // gN
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
      u[p++] = 0x20; u[p++] = v; continue;
    }
    if (ch === 115) { // sN
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
      u[p++] = 0x21; u[p++] = v; continue;
    }
    if (ch === 99) { // cN (signed)
      let neg = 0; if (i < n && src.charCodeAt(i) === 45) { neg = 1; i++; }
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
      if (neg) v = -v;
      u[p++] = 0x41;
      if (v >= -64 && v <= 63) u[p++] = v & 0x7f; else p = writeSleb(u, p, v);
      continue;
    }
    if (ch === 59) { u[p++] = 0x0b; continue; } // ;
    if (ch === 63) { u[p++] = 0x04; u[p++] = 0x40; continue; } // ?
    if (ch === 43) { u[p++] = 0x6a; continue; } // +
    if (ch === 45) { u[p++] = 0x6b; continue; } // -
    if (ch === 116) { // tN
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
      u[p++] = 0x22; u[p++] = v; continue;
    }
    if (ch === 119) { // wN
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
      u[p++] = 0x36; u[p++] = 0; if (v < 128) u[p++] = v; else p = writeUleb(u, p, v);
      continue;
    }
    if (ch === 114) { // rB,X
      let b = 0;
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { b = b * 10 + d; i++; } else break; }
      i++;
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
      u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=v; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; u[p++]=0x28; u[p++]=0; u[p++]=0;
      continue;
    }
    if (ch === 97) { // aB,X
      let b = 0;
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { b = b * 10 + d; i++; } else break; }
      i++;
      while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
      u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=v; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a;
      continue;
    }
    switch (ch) {
      case 122: u[p++]=0x41; u[p++]=0; u[p++]=0x21; u[p++]=rd(); break; // zN
      case 117: { const l=rd(); u[p++]=0x20; u[p++]=l; u[p++]=0x41; u[p++]=1; u[p++]=0x6a; u[p++]=0x21; u[p++]=l; break; } // uN
      case 100: { const l=rd(); u[p++]=0x20; u[p++]=l; u[p++]=0x41; u[p++]=1; u[p++]=0x6b; u[p++]=0x21; u[p++]=l; break; } // dN
      case 123: u[p++]=0x02; u[p++]=0x40; u[p++]=0x03; u[p++]=0x40; break; // {
      case 125: u[p++]=0x0b; u[p++]=0x0b; break; // }
      case 66: u[p++]=0x02; u[p++]=0x40; break; // B
      case 73: u[p++]=0x04; u[p++]=0x7f; break; // I
      case 58: u[p++]=0x05; break; // :
      case 98: u[p++]=0x0c; u[p++]=rd(); break; // bN
      case 102: u[p++]=0x0d; u[p++]=rd(); break; // fN
      case 82: u[p++]=0x0f; break; // R
      case 107: u[p++]=0x10; u[p++]=rd(); break; // kN
      case 42: u[p++]=0x6c; break; // *
      case 47: u[p++]=0x6d; break; // /
      case 68: u[p++]=0x6e; break; // D
      case 37: u[p++]=0x70; break; // %
      case 38: u[p++]=0x71; break; // &
      case 124: u[p++]=0x72; break; // |
      case 94: u[p++]=0x73; break; // ^
      case 60: u[p++]=0x48; break; // <
      case 62: u[p++]=0x4a; break; // >
      case 61: u[p++]=0x46; break; // =
      case 33: u[p++]=0x47; break; // !
      case 90: u[p++]=0x45; break; // Z
      case 76: u[p++]=0x4c; break; // L
      case 71: u[p++]=0x4e; break; // G
      case 40: u[p++]=0x74; break; // (
      case 41: u[p++]=0x75; break; // )
      case 85: u[p++]=0x76; break; // U
      case 84: u[p++]=0x68; break; // T
      case 109: { const o=rd(); u[p++]=0x28; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); break; }
      case 121: { const o=rd(); u[p++]=0x2d; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); break; }
      case 112: { const o=rd(); u[p++]=0x3a; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); break; }
      case 104: { const o=rd(); u[p++]=0x2f; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); break; }
      case 113: { const o=rd(); u[p++]=0x3b; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); break; }
      case 101: { const b=rd(); i++; const x=rd(); u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=1; u[p++]=0x74; u[p++]=0x6a; break; }
      case 120: { const b=rd(); i++; const x=rd(); u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=1; u[p++]=0x74; u[p++]=0x6a; u[p++]=0x2f; u[p++]=0; u[p++]=0; break; }
      case 111: { const b=rd(); i++; const x=rd(); u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=x; u[p++]=0x6a; u[p++]=0x2d; u[p++]=0; u[p++]=0; break; }
      case 67: { const o=rd()<<2; u[p++]=0x20; u[p++]=0; u[p++]=0x28; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); break; }
      case 65: { const o=rd()<<2; i++; const x=rd(); u[p++]=0x20; u[p++]=0; u[p++]=0x28; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; break; }
      case 88: { const o=rd()<<2; i++; const x=rd(); u[p++]=0x20; u[p++]=0; u[p++]=0x28; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); u[p++]=0x20; u[p++]=x; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; u[p++]=0x28; u[p++]=0; u[p++]=0; break; }
      case 87: { const o=rd()<<2; u[p++]=0x36; u[p++]=0; if (o<128) u[p++]=o; else p=writeUleb(u,p,o); break; }
      case 86: u[p++]=0xfd; u[p++]=0; u[p++]=0; u[p++]=rd(); break;
      case 118: { const k=rd(); u[p++]=0xfd; u[p++]=0x0c; for (let j=0;j<16;j++) u[p++]=k; break; }
      case 83: u[p++]=0xfd; u[p++]=rd(); break;
      case 77: u[p++]=0xfc; u[p++]=0x0a; u[p++]=0; u[p++]=0; break;
      case 70: u[p++]=0xfc; u[p++]=0x0b; u[p++]=0; break;
      case 80: { const a=rd(); i++; const b=rd(); i++; const l=rd(); i++; const t=rd(); i++; const r=rd(); p=emitEqIn(u,p,a,b,l,t,r); break; }
      case 72: { const a=rd(); i++; const s=rd(); i++; const l=rd(); i++; const h=rd(); i++; const t=rd(); i++; const q=rd(); p=emitHashIn(u,p,a,s,l,h,t,q); break; }
      case 69: {
        const dst=rd(); i++; const s=ASCII_TBL[rd()];
        for (let k=0;k<s.length;k++) { const cc=s.charCodeAt(k); u[p++]=0x20; u[p++]=dst; u[p++]=0x41; if (cc<=63) u[p++]=cc; else p=writeSleb(u,p,cc); u[p++]=0x3a; u[p++]=0; u[p++]=k; }
        u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=s.length; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        break;
      }
      case 78: {
        const dst=rd(); i++; const jm=rd();
        u[p++]=0x20; u[p++]=jm; u[p++]=0x04; u[p++]=0x40;
          u[p++]=0x20; u[p++]=dst; u[p++]=0x41; p=writeSleb(u,p,92); u[p++]=0x3a; u[p++]=0; u[p++]=0;
          u[p++]=0x20; u[p++]=dst; u[p++]=0x41; p=writeSleb(u,p,110); u[p++]=0x3a; u[p++]=0; u[p++]=1;
          u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=2; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        u[p++]=0x05;
          u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=10; u[p++]=0x3a; u[p++]=0; u[p++]=0;
          u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=1; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        u[p++]=0x0b;
        break;
      }
      case 75: {
        const dst=rd(); i++; const ch2=rd(); i++; const ptr=rd(); i++; const ps=rd(); i++;
        const li=rd(); i++; const bare=rd(); i++; const jm=rd(); i++; const sL=rd(); i++; const lenL=rd();
        u[p++]=0x20; u[p++]=dst; u[p++]=0x41; if (ch2<=63) u[p++]=ch2; else p=writeSleb(u,p,ch2); u[p++]=0x3a; u[p++]=0; u[p++]=0;
        u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=1; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        u[p++]=0x20; u[p++]=ps; u[p++]=0x20; u[p++]=li; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a; u[p++]=0x22; u[p++]=sL;
        u[p++]=0x28; u[p++]=0; u[p++]=4; u[p++]=0x20; u[p++]=sL; u[p++]=0x28; u[p++]=0; u[p++]=0; u[p++]=0x22; u[p++]=sL; u[p++]=0x6b; u[p++]=0x21; u[p++]=lenL;
        u[p++]=0x20; u[p++]=dst; u[p++]=0x20; u[p++]=ptr; u[p++]=0x20; u[p++]=sL; u[p++]=0x6a; u[p++]=0x20; u[p++]=lenL;
        u[p++]=0xfc; u[p++]=0x0a; u[p++]=0; u[p++]=0;
        u[p++]=0x20; u[p++]=dst; u[p++]=0x20; u[p++]=lenL; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
        u[p++]=0x20; u[p++]=li; u[p++]=0x20; u[p++]=bare; u[p++]=0x46; u[p++]=0x04; u[p++]=0x40;
          u[p++]=0x20; u[p++]=jm; u[p++]=0x04; u[p++]=0x40;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; p=writeSleb(u,p,92); u[p++]=0x3a; u[p++]=0; u[p++]=0;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; p=writeSleb(u,p,110); u[p++]=0x3a; u[p++]=0; u[p++]=1;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=37; u[p++]=0x3a; u[p++]=0; u[p++]=2;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; p=writeSleb(u,p,92); u[p++]=0x3a; u[p++]=0; u[p++]=3;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; p=writeSleb(u,p,110); u[p++]=0x3a; u[p++]=0; u[p++]=4;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=5; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
          u[p++]=0x05;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=10; u[p++]=0x3a; u[p++]=0; u[p++]=0;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=37; u[p++]=0x3a; u[p++]=0; u[p++]=1;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=10; u[p++]=0x3a; u[p++]=0; u[p++]=2;
            u[p++]=0x20; u[p++]=dst; u[p++]=0x41; u[p++]=3; u[p++]=0x6a; u[p++]=0x21; u[p++]=dst;
          u[p++]=0x0b;
        u[p++]=0x0b;
        break;
      }
      case 74: p = decodeAsm(INTERN_OLD_BODY, u, p); break;
    }
  }
  return p;
}

// Inline old-line interner (packed pCntFirstA[id] = (firstPosA << 16) | cntA)
const INTERN_OLD_BODY = `
g20 g19 - s21 H0,19,21,22,27,34 g22 c65535 & s23 g22 c-65536 & s24 g0 g19 + s29
{ r5,23 t25 Z ?
    a5,23 g24 g32 | w0 a7,32 g33 c16 ( c1 | w0 e6,33 g32 q0 u32 b2 ;
  g25 c-65536 & g24 = ?
    g25 c65535 & s26 r7,26 c16 U c2 ( g3 + t27 m0 s28 g27 m4 g28 - g21 = ?
      g0 g28 + s30 P29,30,21,27,31 g31 ?
        a7,26 r7,26 c1 + w0 e6,33 g26 q0 b4 ; ; ;
  g23 c1 + c65535 & s23 b0 }
u33 g20 s19
`;

// Hot JSON-path WASM module (ONLY 9 functions -> compact ~15 KB binary!)
const JSON_WASM_FUNCS = [
  // 0: scanAndInternOld(pRaw, pos, rawEnd, pStartsA, pMeta, pHt, pAIds, pCntFirstA) -> n
  // Zero-waste 2x-unrolled 32B/iter SIMD128 raw-JSON scanner + packed (firstPosA<<16)|cntA interner
  [[[26, I32], [1, I64], [5, V128]], `
g5 c0 c262144 F c1 s32 z33
g3 g4 m0 c2 ( + s8
g1 g2 G ? c-1 R ; g0 g1 + t17 y0 c34 ! ? c-1 R ;
g17 c1 + t17 s16 g16 g0 - s19 g3 t9 g19 w0
g0 g2 + t18 c36 - s10
v32 s36 v96 s37 v34 s38 v92 s39
{ g17 g10 > f1
  g17 V0 t35 g36 S113 g37 S44 g35 g38 S35 S80 g35 g39 S35 S80 S100 t11 Z ?
    g17 c16 + t17 V0 t35 g36 S113 g37 S44 g35 g38 S35 S80 g35 g39 S35 S80 S100 t11 Z ?
      g17 c16 + s17 b2 ; ;
  { g11 Z f1 g11 T s12 g17 g12 + t13 y0 s14
    g14 c92 = ?
      g13 y1 s15
      g15 c110 = ?
        g9 c4 + t9 g8 G ? c-2 R ;
        g9 g13 g0 - c2 + t20 w0 J
      : g15 c114 = ?
        g13 h2 c28252 = ?
          g9 c4 + t9 g8 G ? c-2 R ;
          g9 g13 g0 - c4 + t20 w0 J
          g12 c4 + t12 c16 < ? g11 c-1 g12 ( & s11 b5 : g13 c4 + s17 b7 ; ;
      : g15 c34 ! g15 c92 ! & g15 c116 ! & g15 c98 ! & g15 c102 ! & ? c-1 R ; ; ;
      g12 c2 + t12 c16 < ? g11 c-1 g12 ( & s11 b2 : g13 c2 + s17 b4 ; ;
    g14 c34 = ?
      z15 g13 g0 - s20
      g19 g20 < ? c1 s15 g9 c4 + t9 g8 G ? c-2 R ; g9 g20 w0 J ;
      g4 g20 c1 + w0 g4 g15 w4 g4 g13 g16 - w8 g4 g32 c1 - w12 g33 R ;
    c-1 R }
  g17 c16 + s17 b0 }
{ g17 g18 G ? c-1 R ; g17 y0 s14
  g14 c34 = ?
    z15 g17 g0 - s20
    g19 g20 < ? c1 s15 g9 c4 + t9 g8 G ? c-2 R ; g9 g20 w0 J ;
    g4 g20 c1 + w0 g4 g15 w4 g4 g17 g16 - w8 g4 g32 c1 - w12 g33 R ;
  g14 c92 = ?
    g17 c1 + g18 G ? c-1 R ; g17 y1 s15
    g15 c110 = ? g9 c4 + t9 g8 G ? c-2 R ; g9 g17 g0 - c2 + t20 w0 J
    : g15 c114 ! g15 c34 ! & g15 c92 ! & g15 c116 ! & g15 c98 ! & g15 c102 ! & ? c-1 R ; ;
    g17 c2 + s17 b1 ;
  g14 c32 < g14 c128 G | ? c-1 R ; u17 b0 }
c-1`],

  // 1: scanAndInternNew(pRaw, pos, rawEnd, pStartsB, pMeta, pStartsA, n, bareA, pHt, pAIds, pBIds, pCntFirstA, pCntLastB) -> m
  // 32B/iter Dual-SIMD128 Block-Sync + packed (lastPosB<<16)|cntB interner
  [[[37, I32], [1, I64], [5, V128]], `
g4 m0 s13 g12 c0 g4 m12 c2 + c2 ( F
g1 g2 G ? c-1 R ; g0 g1 + t18 y0 c34 ! ? c-1 R ;
g18 c1 + t18 s21 g3 t22 g21 g0 - w0
g0 g2 + t19 c20 - s20
z14 z15 g6 g7 - s16 r5,16 s17
v32 s52 v96 s53 v34 s54 v92 s55
{
  g15 g16 < ?
    r5,15 s23 g17 g23 - s24 g19 g18 - t44 g24 < ? g44 s24 ; z25
    { g25 c32 + g24 > f1
      g0 g23 + g25 + t44 V0 g18 g25 + t45 V0 S81
      g44 V16 g45 V16 S81 S80 S83 f1
      g25 c32 + s25 b0 }
    g25 c16 + g24 L ? g0 g23 + g25 + V0 g18 g25 + V0 S81 S83 Z ? g25 c16 + s25 ; ;
    g25 ?
      g23 g25 + s26 g18 g0 - g23 - s27 a5,15 s28
      { g15 g16 G f1 g28 m4 t29 g26 > f1
        g14 c1 + g13 G ? c-2 R ;
        g22 c4 + t22 g29 g27 + w0
        x9,15 s30 e10,14 g30 q0 a12,30 g14 c16 ( r12,30 c65535 & c1 + | w0
        u14 u15 g28 c4 + s28 b0 }
      g0 g22 m0 + s18 ; ;

  g18 g0 - s31 z49
  B
    { g18 g20 > f1
      g18 V0 t51 g52 S113 g53 S44 g51 g54 S35 S80 g51 g55 S35 S80 S100 t36 Z ? g18 c16 + s18 b1 ;
      { g36 Z f1 g36 T s37 g18 g37 + t38 y0 s34
        g34 c92 = ?
          g38 y1 s35
          g35 c110 = ? g38 c2 + t18 g0 - s32 b6 ;
          g35 c114 = ? g38 h2 c28252 = ? g38 c4 + t18 g0 - s32 b7 ;
          : g35 c34 ! g35 c92 ! & g35 c116 ! & g35 c98 ! & g35 c102 ! & ? c-1 R ; ;
          g37 c2 + t37 c16 < ? g36 c-1 g37 ( & s36 b2 : g38 c2 + s18 b4 ; ;
        g34 c34 = ? c1 s49 g38 g0 - s32 g38 c1 + s18 b5 ;
        c-1 R }
      g18 c16 + s18 b0 }
    { g18 g19 G ? c-1 R ; g18 y0 s34
      g34 c34 = ? c1 s49 g18 g0 - s32 u18 b3 ;
      g34 c92 = ?
        g18 c1 + g19 G ? c-1 R ; g18 y1 s35
        g35 c110 = ? g18 c2 + t18 g0 - s32 b4 ;
        g35 c114 ! g35 c34 ! & g35 c92 ! & g35 c116 ! & g35 c98 ! & g35 c102 ! & ? c-1 R ;
        g18 c2 + s18 b1 ;
      g34 c32 < g34 c128 G | ? c-1 R ; u18 b0 }
  ;

  g49 g31 g32 = & ? g4 g18 g0 - w0 g4 c0 w4 g4 g32 g21 g0 - - w8 g14 R ;
  g14 c1 + g13 G ? c-2 R ;
  g22 c4 + t22 g32 w0
  g32 g31 - s33 g0 g31 + s46
  B
    g15 g6 < ?
      a5,15 t44 m0 s45 g44 m4 g45 - g33 = ?
        g0 g45 + s47 P46,47,33,44,48 g48 ?
          x9,15 s30 e10,14 g30 q0 a12,30 g14 c16 ( r12,30 c65535 & c1 + | w0 u15 b3 ; ;
      g15 c1 + t43 g6 < ?
        a5,43 t44 m0 s45 g44 m4 g45 - g33 = ?
          g0 g45 + s47 P46,47,33,44,48 g48 ?
            x9,43 s30 e10,14 g30 q0 a12,30 g14 c16 ( r12,30 c65535 & c1 + | w0 g15 c2 + s15 b4 ; ; ; ;
    H0,31,33,39,44,50 g39 c65535 & s40 g39 c-65536 & s41 c65535 s30
    { r8,40 t42 Z f1 g42 c-65536 & g41 = ?
        g42 c65535 & s43 r11,43 c16 U c2 ( g5 + t44 m0 s45 g44 m4 g45 - g33 = ?
          g0 g45 + s47 P46,47,33,44,48 g48 ? g43 s30 b4 ; ; ;
      g40 c1 + c65535 & s40 b0 }
    e10,14 g30 q0
    g30 c65534 < ?
      a12,30 g14 c16 ( r12,30 c65535 & c1 + | w0
      r11,30 t44 c65535 & c1 = ? g44 c16 U c1 + s15 : u15 ; ;
  ;
  u14
  g49 ? g4 g18 g0 - w0 g4 c1 w4 g4 g32 g21 g0 - - w8 g14 R ;
  b0 }
c-1`],

  // 2: smallEditDist(pA, pB, x0, x1, y0, y1, pV) -> d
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

  // 3: myersChunk(pA, pB, baseA, n, baseB, m, pVP, pVC, pTrace, pOff, pOpKind, pOpX, pOpY) -> d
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

  // 4: writeUint(dst, val) -> newDst
  [[[3, I32]], `
g1 Z ? g0 c48 p0 g0 c1 + R ; g0 s2 g0 s3
{ g1 Z f1 g3 g1 c10 % c48 + p0 g1 c10 D s1 u3 b0 }
g3 s0 d3 { g2 g3 G f1 g2 y0 s4 g2 g3 y0 p0 g3 g4 p0 u2 d3 b0 } g0`],

  // 5: formatPatch
  [[[24, I32]], `
g11 s16 z17 z18 z19 g13 ? g16 c34 p0 u16 ; z20
{ g20 g10 G f1 g17 r8,20 + s17 g18 r9,20 + s18 r6,20 s21
  g20 Z ? g12 c0 w0 c1 s19
  : g20 c1 - s37 r6,37 r8,37 + s22 g21 g22 - c6 > ?
      g19 c1 ( c1 - s37 a12,37 g20 w0 g19 c1 ( s37 a12,37 g20 w0 u19 ; ; u20 b0 }
g10 c0 > ? g19 c1 ( c1 - s37 a12,37 g10 w0 ;
E16,0 g16 g2 k4 s16 E16,1 g16 g5 k4 s16 E16,2 g16 g19 k4 s16 E16,3 g16 g17 k4 s16 E16,4 g16 g18 k4 s16 N16,13 z23
{ g23 g19 G f1 g23 c1 ( s37 r12,37 s24 u37 r12,37 s25
  r6,24 s32 r7,24 s33 g32 c3 > I g32 c3 - : c0 ; s26 g33 g32 g26 - - s27
  g25 c1 - s37 r6,37 r8,37 + s34 r7,37 r9,37 + s35
  g2 g34 - t36 c3 > ? c3 s36 ; g34 g36 + s28 g35 g36 + s29
  g16 c64 p0 g16 c32 p1 g16 c2 + s16 g16 g26 c1 + k4 s16 g16 c32 p0 u16
  g16 g28 g26 - k4 s16 g16 c32 p0 u16 g16 g27 c1 + k4 s16 g16 c32 p0 u16 g16 g29 g27 - k4 s16 N16,13
  g26 s30 g24 s31
  { g31 g25 G f1 r6,31 s32 r7,31 s33 r8,31 s34 r9,31 s35
    { g30 g32 G f1 g30 s37 K16,61,0,1,37,14,13,38,39 u30 b0 }
    z36 { g36 g34 G f1 g32 g36 + s37 K16,45,0,1,37,14,13,38,39 u36 b0 }
    z36 { g36 g35 G f1 g33 g36 + s37 K16,43,3,4,37,15,13,38,39 u36 b0 }
    g32 g34 + s30 u31 b0 }
  { g30 g28 G f1 g30 s37 K16,61,0,1,37,14,13,38,39 u30 b0 } u23 b0 }
g13 ? g16 c34 p0 u16 ; g16 g11 -`],

  // 6: pushChangeWasm(ctx, o, p, dels, ins)
  [[[2, I32]], `
g3 c0 G ? g4 c0 G ? C31 t5 c0 > ? g5 c1 - s6
  X29,6 c0 G ? X30,6 c0 G ? X27,6 X29,6 + g1 = ? X28,6 X30,6 + g2 = ?
    A29,6 X29,6 g3 + w0 A30,6 X30,6 g4 + w0 R ; ; ; ; ; ; ;
C31 s5 A27,5 g1 w0 A28,5 g2 w0 A29,5 g3 w0 A30,5 g4 w0 g0 g5 c1 + W31`],

  // 7: solveLeafWasm(ctx, baseA, cn, baseB, cm) -> i32 (exact unique-anchor suffix trim!)
  [[[14, I32]], `
C0 s5 C2 s6 C7 s7
{ g2 Z f1 g4 Z f1 x5,1 x6,3 ! f1 u1 u3 d2 d4 b0 }
g2 c1 > g4 c1 > & ?
  C4 s15 C5 s18 C6 s16 z8 z17
  { g8 g2 G f1 g8 g4 G f1 g1 g2 + c1 - g8 - s10 x5,10 s9 g3 g4 + c1 - g8 - s10 x6,10 g9 ! f1
    u8 g9 g16 L ? r15,9 c65535 & c1 = ? r18,9 c65535 & c1 = ? g8 s17 ; ; ; b0 }
  g17 ? g2 g17 - s2 g4 g17 - s4 ; ;
g2 Z ? g4 c0 > ? g0 g7 g1 + g7 g3 + c0 g4 k6 ; c0 R ;
g4 Z ? g0 g7 g1 + g7 g3 + g2 c0 k6 c0 R ;
g2 c1 = ?
  g4 c1 = ? g0 g7 g1 + g7 g3 + c1 c1 k6 c0 R ;
  C5 s15 x5,1 s9 r15,9 c65535 & ? c1 s8
    { g8 g4 G f1 g3 g8 + s10 x6,10 g9 = ?
        g0 g7 g1 + g7 g3 + c0 g8 k6
        g8 c1 + g4 < ? g0 g7 g1 + c1 + g7 g3 + g8 + c1 + c0 g4 g8 - c1 - k6 ; c0 R ; u8 b0 } ;
  g0 g7 g1 + g7 g3 + c1 g4 k6 c0 R ;
g4 c1 = ?
  x6,3 t9 c65534 < ? c1 s8
    { g8 g2 G f1 g1 g8 + s10 x5,10 g9 = ?
        g0 g7 g1 + g7 g3 + g8 c0 k6
        g8 c1 + g2 < ? g0 g7 g1 + g8 + c1 + g7 g3 + c1 + g2 g8 - c1 - c0 k6 ; c0 R ; u8 b0 } ;
  g0 g7 g1 + g7 g3 + g2 c1 k6 c0 R ;
g2 g4 + c950 > ? g0 c1 W50 g0 g1 g3 c0 g2 - c0 g4 - k6 c0 R ;
C23 s11 C24 s12 C25 s13 g5 g6 g1 g2 g3 g4 C20 C21 C26 C22 g11 g12 g13 k3 s10 z8
{ g8 g10 G f1 o11,8 s14 g0 g7 r12,8 + g7 r13,8 + g14 Z g14 c1 = k6 u8 b0 } c0`],

  // 8: solveCertifiedWasm(ctx) -> numCh
  // Theorem-L (O(G) Forward+Backward Kadane Exact Local Certified Splitting) + 3 KiB Bitset Pareto-LIS
  // Zero Step-1 pass when suffix===0; Zero Steps 5/6/8/Level-2; O(1) direct single-gap emission!
  [[[60, I32]], `
C0 s1 C1 s2 C2 s3 C3 s4 C4 s5 C5 s6 C6 s7 C7 s8 C9 s9
C42 s10 C43 s11 C46 s12 C16 s45 C17 s46 C18 s47 C44 s48 C47 s49 C48 s50
g0 c0 W31 g0 g2 g4 + W49 g0 c0 W50
g9 c0 g7 c3 U c4 + F
g2 g4 + c128 L ? g0 c0 g2 c0 g4 k7 c0 < ? c-1 R ; C31 R ;
C8 ?
  z16 { g16 g4 G f1 x3,16 t17 g7 L ? r5,17 c65535 & c1 = ? r6,17 c65535 & c1 = ?
    a6,17 g16 g8 + c16 ( c1 | w0 ; ; ; u16 b0 } ;
z14 z40 z15
{ g15 g2 G f1 x1,15 t17 g7 L ? r5,17 c65535 & c1 = ? r6,17 t27 c65535 & c1 = ?
    g14 g50 G ? c-5 R ; g27 c16 U g8 - s16 c1 s25 c1 s24 c1 s26
    { g15 g25 + t27 g2 G f1 g16 g25 + t53 g4 G f1 x1,27 t17 x3,53 ! f1 u25
      g17 g7 L ? r5,17 c65535 & c1 = ? r6,17 c65535 & c1 = ? u24 g25 s26 ; ; ; b0 }
    A10,14 g15 w0 A11,14 g16 w0 A12,14 g26 w0 A13,14 g24 w0 C15 g14 + c0 p0 g16 g26 + c1 - s51
    g40 Z ? A14,14 c-1 w0 g45 g51 w0 g46 g24 w0 g47 g14 w0 c1 s40
    : g40 c1 - s27 g16 r45,27 > ?
        A14,14 r47,27 w0 a45,40 g51 w0 a46,40 r46,27 g24 + w0 a47,40 g14 w0 u40
      : z21 g40 s22 { g21 g22 G f1 g21 g22 + c1 U s23 r45,23 g16 < ? g23 c1 + s21 : g23 s22 ; b0 }
        g21 c1 - t27 c0 G ? r46,27 g24 + s41 A14,14 r47,27 w0 : g24 s41 A14,14 c-1 w0 ;
        z21 g40 s22 { g21 g22 G f1 g21 g22 + c1 U s23 r45,23 g51 L ? g23 c1 + s21 : g23 s22 ; b0 }
        g21 c1 - s27
        B g27 c0 G ? r46,27 g41 G f1 ;
          g27 c0 G I r45,27 g51 = I g27 : g27 c1 + ; : c0 ; s52 g27 c1 + s53
          { g53 g40 G f1 r46,53 g41 > f1 u53 b0 }
          g40 g53 - t54 c0 > ? g52 c1 + t27 g53 ! ?
            a45,27 a45,53 g54 c2 ( M a46,27 a46,53 g54 c2 ( M a47,27 a47,53 g54 c2 ( M ; ;
          a45,52 g51 w0 a46,52 g41 w0 a47,52 g14 w0 g52 c1 + g54 + s40 ; ; ;
    u14 g15 g25 + s15 b2 ; ; ; u15 b0 }
g40 Z ? c-1 R ; g40 c1 - s27 r46,27 c4 < ? c-1 R ; r47,27 s44
z13 g44 s18 { g18 c0 < f1 u13 X14,18 s18 b0 }
g13 s15 g44 s18
{ g15 c1 < f1 C15 g18 + c1 p0 a10,15 X10,18 w0 a11,15 X11,18 w0 a48,15 X12,18 w0
  X13,18 t24 A45,15 g24 w0 a12,15 g24 w0 a49,15 g15 w0 X14,18 s18 d15 b0 }
g13 c1 + s27 a49,27 g27 w0
z19 z15
{ g15 g14 G f1 C15 g15 + y0 Z ?
    X10,15 s29 X11,15 s30 X12,15 s25 X13,15 s24
    { g19 g13 G f1 g19 c1 + s27 r10,27 g29 G f1 u19 b0 }
    z21 g13 s22 { g21 g22 G f1 g21 g22 + c1 + c1 U s23 r11,23 g30 < ? g23 s21 : g23 c1 - s22 ; b0 }
    g21 s20 g19 g20 < ? g19 c1 + s21 g20 s22 : g20 c1 + s21 g19 s22 ;
    g21 g22 L ?
      z41 g21 s18
      { g41 g24 G f1 g18 s27
        { g27 g13 > f1 r12,27 c0 > f1 r49,27 s27 b0 }
        g18 s53 { g53 g27 G f1 r49,53 s54 a49,53 g27 w0 g54 s53 b0 }
        g27 g22 > f1
        r12,27 s42 g24 g41 - s43 g42 g43 < ? g42 s43 ;
        a12,27 g42 g43 - t42 w0 g41 g43 + s41
        g42 Z ? a49,27 g27 c1 + w0 g27 c1 + s18 : g27 s18 ; b0 }
      g41 c0 > ? z16 z38
        { g38 g41 G f1 g16 g25 G f1 g29 g16 + s27 x1,27 t17 g7 L ?
            r5,17 c65535 & c1 = ? r6,17 c65535 & c1 = ?
              g9 g17 c3 U + t27 g27 y0 c1 g17 c7 & ( | p0 u38 ; ; ; u16 b0 } ; ; ; u15 b0 }
z28 z39 z15
{ g15 g13 > f1
  g15 Z ? z29 z30 : r10,15 r48,15 + s29 r11,15 r48,15 + s30 ;
  g15 g13 = ? g2 s33 g4 s34 : g15 c1 + s27 r10,27 s33 r11,27 s34 ;
  g29 g33 ! g30 g34 ! | ?
    { g29 g33 G f1 g30 g34 G f1 x1,29 x3,30 ! f1 u29 u30 b0 }
    g33 s31 g34 s32
    { g31 g29 L f1 g32 g30 L f1 g31 c1 - s21 g32 c1 - s22 x1,21 x3,22 ! f1 g21 s31 g22 s32 b0 }
    g31 g29 - s35 g32 g30 - s36 g35 g36 | ?
      g35 g36 + c900 > ? c-2 R ;
      g35 Z ? g36 s37 : g36 Z ? g35 s37 : g35 c1 = g36 c1 = & ? c2 s37 : g1 g3 g29 g31 g30 g32 C19 k2 s37 ; ; ;
      z38 g29 s16
      { g16 g31 G f1 x1,16 s17 r6,17 c65535 & Z ? u38 : g9 g17 c3 U + y0 c1 g17 c7 & ( & ? u38 ; ; u16 b0 }
      g30 s16
      { g16 g32 G f1 x3,16 t17 c65534 G ? u38 : g9 g17 c3 U + y0 c1 g17 c7 & ( & ? u38 ; ; u16 b0 }
      A32,28 g29 w0 A33,28 g30 w0 A34,28 g33 w0 A35,28 g34 w0
      A36,28 g37 g38 - w0 A37,28 g15 w0 A38,28 g15 c1 + w0 g39 g37 + s39 u28 ; ; u15 b0 }
g0 g39 W49 g28 Z ? c0 R ;
z15
{ g15 g28 > f1
  g15 Z ? c1 s21 : g15 c1 - s27 X38,27 s21 ;
  g15 g28 = ? g13 s22 : X37,15 s22 ;
  z41 g21 s16 { g16 g22 > f1 g41 r12,16 + s41 u16 b0 }
  A39,15 g41 c1 ( w0 u15 b0 }
C40 c0 w0 c1 s15
{ g15 g28 > f1 g15 c1 - s27 X40,27 X39,27 - t41 c0 < ? z41 ; A40,15 g41 X36,27 + w0 u15 b0 }
A41,28 c0 w0 g28 c1 - s15
{ g15 c0 < f1 g15 c1 + s27 X41,27 X39,27 - t41 c0 < ? z41 ; A41,15 g41 X36,15 + w0 d15 b0 }
z43 X32,43 s29 X33,43 s30 c1 s15
{ g15 g28 > f1
  g15 g28 = I c1 : X39,15 X40,15 X41,15 + > ; ?
    g15 c1 - s27 g15 g28 = ? g2 s33 g4 s34 : X34,27 s33 X35,27 s34 ;
    g33 g29 - s35 g34 g30 - s36
    g43 Z g15 g28 = & g35 g36 + c950 > & ? c-3 R ;
    g35 Z ? g36 c0 > ? g0 g8 g29 + g8 g30 + c0 g36 k6 ;
    : g36 Z ? g0 g8 g29 + g8 g30 + g35 c0 k6
    : g35 c1 = g36 c1 = & ? g0 g8 g29 + g8 g30 + c1 c1 k6
    : g0 g29 g35 g30 g36 k7 c0 < ? c-4 R ; ; ; ;
    g15 g28 < ? g15 s43 X32,15 s29 X33,15 s30 ; ;
  u15 b0 }
C31`],
];

const JSON_WASM_TYPES = [
  [8, 1], [13, 1], [7, 1], [13, 1], [2, 1], [16, 1], [5, 0], [5, 1], [1, 1],
];
const JSON_WASM_EXPORTS = [
  ['scanAndInternOld', 0], ['scanAndInternNew', 1], ['formatPatch', 5], ['solveCertifiedWasm', 8],
];

// Secondary WASM module (built ONLY if run({old,new}) JS-string API is called)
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

  // 2: internMiddle(ptrA,pStartsA,ptrB,pStartsB,prefix,midN,midM,htSize,pHt,pAIds,pBIds,pCntFirstA,pCntLastB) -> maxId
  [[[25, I32], [1, I64]], `
g7 c1 - s13 g8 c0 g7 c2 ( F c1 s14 z15 g1 g4 c2 ( + t37 m0 s17
{ g15 g5 G f1 g17 s16 g37 c4 + t37 m0 t17 g16 - s18 H0,16,18,19,24,38
  g19 g13 & s20 g19 c-65536 & s28 g0 g16 + s29
  { r8,20 t22 Z ? g14 s21 u14 a8,20 g28 g21 | w0 a11,21 g15 c16 ( c1 | w0 e9,15 g21 q0 b2 ;
    g22 c-65536 & g28 = ? g22 c65535 & s23 g4 r11,23 c16 U + c2 ( g1 + t24 m0 s26 g24 m4 g26 - g18 = ?
      g0 g26 + s30 P29,30,18,24,31 g31 ? a11,23 r11,23 c1 + w0 e9,15 g23 q0 b4 ; ; ;
    g20 c1 + g13 & s20 b0 } u15 b0 }
g12 c0 g14 c2 + c2 ( F g17 s32 g4 g6 + c2 ( g3 + m0 s33 z25 z15
{ g15 g6 G f1 g4 g15 + c2 ( g3 + t24 m0 s16 g24 m4 s17 g17 g16 - s18 g2 g16 + s29
  B g25 g5 G f0 g4 g25 + c2 ( g1 + t24 m0 s26 g24 m4 s27 g27 g26 - g18 = ?
    g0 g26 + s30 P29,30,18,24,31 g31 ?
      x9,25 s21 e10,15 g21 q0 a12,21 g15 g4 + c16 ( r12,21 c65535 & c1 + | w0 u25 u15
      g25 g5 < g15 g6 < & ?
        g4 g25 + c2 ( g1 + t37 m0 s26 g4 g15 + c2 ( g3 + t24 m0 s16
        g32 g26 - s34 g33 g16 - t23 g34 < ? g23 s34 ; z35
        { g35 c16 + g34 > f1 g0 g26 + g35 + V0 g2 g16 + g35 + V0 S81 S83 f1 g35 c16 + s35 b0 }
        g35 ? g26 g35 + s36
          { g25 g5 G f1 g15 g6 G f1 g37 m4 t27 g36 > f1 g27 g26 - g24 m4 t17 g16 - ! f1
            x9,25 s21 e10,15 g21 q0 a12,21 g15 g4 + c16 ( r12,21 c65535 & c1 + | w0 g27 s26 g17 s16 g37 c4 + s37 g24 c4 + s24 u25 u15 b0 } ; ;
      b3 ; ;
    g25 c1 + t23 g5 < ? g4 g23 + c2 ( g1 + t24 m0 s26 g24 m4 g26 - g18 = ?
      g0 g26 + s30 P29,30,18,24,31 g31 ? x9,23 s21 e10,15 g21 q0 a12,21 g15 g4 + c16 ( r12,21 c65535 & c1 + | w0 g25 c2 + s25 u15 b4 ; ; ; ;
  H2,16,18,19,24,38 g19 g13 & s20 g19 c-65536 & s28 c65535 s21
  { r8,20 t22 Z f1 g22 c-65536 & g28 = ? g22 c65535 & s23 g4 r11,23 c16 U + c2 ( g1 + t24 m0 s26 g24 m4 g26 - g18 = ?
      g0 g26 + s30 P29,30,18,24,31 g31 ? g23 s21 b4 ; ; ; g20 c1 + g13 & s20 b0 }
  e10,15 g21 q0 g21 c65534 < ? a12,21 g15 g4 + c16 ( r12,21 c65535 & c1 + | w0 r11,21 t24 c65535 & c1 = ? g24 c16 U c1 + s25 : u25 ; ; u15 b0 }
g14 c1 -`],
];

const RUN_WASM_TYPES = [[3, 1], [7, 1], [13, 1]];
const RUN_WASM_EXPORTS = [['scanLines', 0], ['trimPreSuf', 1], ['internMiddle', 2]];

const INIT_PAGES = 272;

function buildWasmBinary(funcs, types, exportsList) {
  const out = new Uint8Array(24576), sec = new Uint8Array(22528), fn = new Uint8Array(10240);
  let p = 8;
  out[0] = 0; out[1] = 0x61; out[2] = 0x73; out[3] = 0x6d; out[4] = 1;
  const pushSec = (id, len) => { out[p++] = id; p = writeUleb(out, p, len); out.set(sec.subarray(0, len), p); p += len; };
  const wStr = (u, pos, s) => { pos = writeUleb(u, pos, s.length); for (let i = 0; i < s.length; i++) u[pos++] = s.charCodeAt(i); return pos; };

  let sp = writeUleb(sec, 0, types.length);
  for (let i = 0; i < types.length; i++) {
    const [np, nr] = types[i];
    sec[sp++] = 0x60; sp = writeUleb(sec, sp, np);
    for (let j = 0; j < np; j++) sec[sp++] = I32;
    sp = writeUleb(sec, sp, nr);
    for (let j = 0; j < nr; j++) sec[sp++] = I32;
  }
  pushSec(1, sp);

  sp = 0; sec[sp++] = 1; sp = wStr(sec, sp, 'env'); sp = wStr(sec, sp, 'mem');
  sec[sp++] = 2; sec[sp++] = 1; sp = writeUleb(sec, sp, INIT_PAGES); sp = writeUleb(sec, sp, 8192);
  pushSec(2, sp);

  sp = writeUleb(sec, 0, funcs.length);
  for (let i = 0; i < funcs.length; i++) sec[sp++] = i;
  pushSec(3, sp);

  sp = writeUleb(sec, 0, exportsList.length);
  for (let i = 0; i < exportsList.length; i++) { sp = wStr(sec, sp, exportsList[i][0]); sec[sp++] = 0; sec[sp++] = exportsList[i][1]; }
  pushSec(7, sp);

  sp = writeUleb(sec, 0, funcs.length);
  for (let i = 0; i < funcs.length; i++) {
    const [locals, src] = funcs[i];
    let fp = writeUleb(fn, 0, locals.length);
    for (let j = 0; j < locals.length; j++) { fp = writeUleb(fn, fp, locals[j][0]); fn[fp++] = locals[j][1]; }
    fp = decodeAsm(src, fn, fp);
    fn[fp++] = 0x0b;
    sp = writeUleb(sec, sp, fp); sec.set(fn.subarray(0, fp), sp); sp += fp;
  }
  pushSec(10, sp);
  return out.subarray(0, p);
}

let wasmCore = null, runHelperExports = null;
function getWasmCore() {
  if (wasmCore !== null) return wasmCore;
  const memory = new WebAssembly.Memory({ initial: INIT_PAGES, maximum: 8192 });
  const mod = new WebAssembly.Module(buildWasmBinary(JSON_WASM_FUNCS, JSON_WASM_TYPES, JSON_WASM_EXPORTS));
  const inst = new WebAssembly.Instance(mod, { env: { mem: memory } });
  wasmCore = { memory, exports: inst.exports };
  return wasmCore;
}
function getRunHelpers() {
  if (runHelperExports !== null) return runHelperExports;
  if (wasmCore === null) getWasmCore();
  const mod = new WebAssembly.Module(buildWasmBinary(RUN_WASM_FUNCS, RUN_WASM_TYPES, RUN_WASM_EXPORTS));
  runHelperExports = new WebAssembly.Instance(mod, { env: { mem: wasmCore.memory } }).exports;
  return runHelperExports;
}

// ============================================================================
// Cached WASM memory views & lazy JS scratch buffers (zero top-level allocs)
// ============================================================================

let scratchStartsA = null, scratchEndsA = null, scratchStartsB = null, scratchEndsB = null;
let scratchOpKind = null, scratchOpX = null, scratchOpY = null;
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
function ensureI32(arr, need) { if (arr !== null && arr.length >= need) return arr; let cap = arr ? arr.length : 512; while (cap < need) cap <<= 1; return new Int32Array(cap); }
function ensureU8(arr, need) { if (arr !== null && arr.length >= need) return arr; let cap = arr ? arr.length : 512; while (cap < need) cap <<= 1; return new Uint8Array(cap); }

function u16AToSignedI32(u16, start, len, cntLastBBase) {
  const out = new Int32Array(len), i32 = cachedI32;
  for (let i = 0; i < len; i++) { const v = u16[start + i]; out[i] = (i32[cntLastBBase + v] & 65535) === 0 ? -1 : v; }
  return out;
}
function u16BToSignedI32(u16, start, len) {
  const out = new Int32Array(len);
  for (let i = 0; i < len; i++) { const v = u16[start + i]; out[i] = v >= 65534 ? -2 : v; }
  return out;
}

// ============================================================================
// Core WASM solver + formatter (L2-resident Theorem-L 4096-slot fast path)
// ============================================================================

function runCertifiedSlotPass(
  wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntFirstA, pCntLastB,
  maxId, prefix, suffix, scratchBase, pChO, pChP, pChDels, pChIns, maxSlots,
) {
  const rSlots = maxSlots + 4;
  const pPaidBits = scratchBase;
  const pUA = align8(pPaidBits + (maxId >>> 3) + 16), pUB = align8(pUA + rSlots * 4), pUSpan = align8(pUB + rSlots * 4);
  const pUW = align8(pUSpan + rSlots * 4), pUPrev = align8(pUW + rSlots * 4), pUInLis = align8(pUPrev + rSlots * 4);
  const pFrontB = align8(pUInLis + rSlots + 16), pFrontW = align8(pFrontB + rSlots * 4), pFrontRun = align8(pFrontW + rSlots * 4);
  const pRunA = align8(pFrontRun + rSlots * 4), pRunB = align8(pRunA + rSlots * 4), pRunSpan = align8(pRunB + rSlots * 4);
  const pRunW = align8(pRunSpan + rSlots * 4), pRunFree = align8(pRunW + rSlots * 4), pNextFree = align8(pRunFree + rSlots * 4);
  const pSmallV = align8(pNextFree + rSlots * 4), pChunkVP = align8(pSmallV + 8192), pChunkVC = align8(pChunkVP + 8192);
  const pChunkOff = align8(pChunkVC + 8192), pOpKind = align8(pChunkOff + 4096), pOpX = align8(pOpKind + 2048), pOpY = align8(pOpX + 4096);
  const pGX0 = align8(pOpY + 4096), pGY0 = align8(pGX0 + rSlots * 4), pGRawX1 = align8(pGY0 + rSlots * 4), pGRawY1 = align8(pGRawX1 + rSlots * 4);
  const pGS = align8(pGRawY1 + rSlots * 4), pGLAnc = align8(pGS + rSlots * 4), pGRAnc = align8(pGLAnc + rSlots * 4);
  const pBlkA = align8(pGRAnc + rSlots * 4), pKadL = align8(pBlkA + rSlots * 4), pKadR = align8(pKadL + rSlots * 4);
  const pChunkTr = align8(pKadR + rSlots * 4);
  ensureWasmMem(align8(pChunkTr + 2048 * 1024));

  const i32 = cachedI32, cb = pCtx >> 2;
  i32[cb+0]=pAIdsMid; i32[cb+1]=midN; i32[cb+2]=pBIdsMid; i32[cb+3]=midM; i32[cb+4]=pCntFirstA; i32[cb+5]=pCntLastB;
  i32[cb+6]=maxId; i32[cb+7]=prefix; i32[cb+8]=suffix; i32[cb+9]=pPaidBits;
  i32[cb+10]=pUA; i32[cb+11]=pUB; i32[cb+12]=pUSpan; i32[cb+13]=pUW; i32[cb+14]=pUPrev; i32[cb+15]=pUInLis;
  i32[cb+16]=pFrontB; i32[cb+17]=pFrontW; i32[cb+18]=pFrontRun;
  i32[cb+19]=pSmallV; i32[cb+20]=pChunkVP; i32[cb+21]=pChunkVC; i32[cb+22]=pChunkOff; i32[cb+23]=pOpKind;
  i32[cb+24]=pOpX; i32[cb+25]=pOpY; i32[cb+26]=pChunkTr;
  i32[cb+27]=pChO; i32[cb+28]=pChP; i32[cb+29]=pChDels; i32[cb+30]=pChIns; i32[cb+31]=0;
  i32[cb+32]=pGX0; i32[cb+33]=pGY0; i32[cb+34]=pGRawX1; i32[cb+35]=pGRawY1; i32[cb+36]=pGS;
  i32[cb+37]=pGLAnc; i32[cb+38]=pGRAnc; i32[cb+39]=pBlkA; i32[cb+40]=pKadL; i32[cb+41]=pKadR;
  i32[cb+42]=pRunA; i32[cb+43]=pRunB; i32[cb+44]=pRunSpan; i32[cb+45]=pRunW; i32[cb+46]=pRunFree; i32[cb+47]=pNextFree;
  i32[cb+48]=maxSlots;
  return wasm.solveCertifiedWasm(pCtx);
}

function solveInternedAndFormatWasm(
  wasm, pCtx, ptrA, pStartsA, n, ptrB, pStartsB, m,
  prefix, suffix, midN, midM, maxId, pAIdsMid, pBIdsMid, pCntFirstA, pCntLastB,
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
    const fastSlots = minMid < 2048 ? minMid + 4 : 2048;
    numCh = runCertifiedSlotPass(wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntFirstA, pCntLastB, maxId, prefix, suffix, scratchBase, pChO, pChP, pChDels, pChIns, fastSlots);
    if (numCh === -5) {
      numCh = runCertifiedSlotPass(wasm, pCtx, pAIdsMid, midN, pBIdsMid, midM, pCntFirstA, pCntLastB, maxId, prefix, suffix, scratchBase, pChO, pChP, pChDels, pChIns, minMid + 4);
    }
    const i32 = cachedI32, cb = pCtx >> 2;
    if (numCh < 0) {
      const upperBound = i32[cb + 49] > 0 ? i32[cb + 49] : midN + midM;
      const subA = u16AToSignedI32(cachedU16, pAIdsMid >> 1, midN, pCntLastB >> 2);
      const subB = u16BToSignedI32(cachedU16, pBIdsMid >> 1, midM);
      const tmpChanges = myersExactPrunedJs(subA, midN, subB, midM, upperBound);
      const chOB = pChO>>2, chPB = pChP>>2, chDB = pChDels>>2, chIB = pChIns>>2;
      numCh = tmpChanges.length;
      for (let k = 0; k < numCh; k++) { const tc = tmpChanges[k]; i32[chOB+k]=prefix+tc.o; i32[chPB+k]=prefix+tc.p; i32[chDB+k]=tc.dels; i32[chIB+k]=tc.ins; }
    } else if (i32[cb + 50] !== 0) {
      const aBase = pAIdsMid>>1, bBase = pBIdsMid>>1, cntBBase = pCntLastB>>2;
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
  const wasm = ensureWasmMem(Math.max(pStartsA + (lenA + lenB + 64) * 4, INIT_PAGES * 65536));
  const rh = getRunHelpers();
  if (cachedNodeBuf.write(oldText, ptrA, lenA + 4, 'utf8') !== lenA || cachedNodeBuf.write(newText, ptrB, lenB + 4, 'utf8') !== lenB) return null;

  const n = rh.scanLines(ptrA, lenA, pStartsA), pStartsB = align8(pStartsA + (n + 2) * 4), m = rh.scanLines(ptrB, lenB, pStartsB);
  const prefix = rh.trimPreSuf(ptrA, pStartsA, n, ptrB, pStartsB, m, pMeta), suffix = cachedI32[pMeta >> 2];
  const midN = n - prefix - suffix, midM = m - prefix - suffix;
  if (midN >= 65530 || midM >= 65530) return null;

  let htSize = 64; const minHt = midN + (midN >> 2) + 16; while (htSize < minHt) htSize <<= 1;
  const pAIds = align8(pStartsB + (m + 2) * 4), pBIds = align8(pAIds + (midN + 4) * 2);
  const pCntFirstA = align8(pBIds + (midM + 4) * 2), pCntLastB = align8(pCntFirstA + (midN + 4) * 4);
  const workBase = align8(pCntLastB + (midN + 4) * 4), pHt = workBase;
  ensureWasmMem(align8(pHt + htSize * 4));

  let maxId = 0;
  if (midN > 0 && midM > 0) maxId = rh.internMiddle(ptrA, pStartsA, ptrB, pStartsB, prefix, midN, midM, htSize, pHt, pAIds, pBIds, pCntFirstA, pCntLastB);
  const res = solveInternedAndFormatWasm(
    wasm, pCtx, ptrA, pStartsA, n, ptrB, pStartsB, m, prefix, 0, midN, midM, maxId, pAIds, pBIds, pCntFirstA, pCntLastB,
    workBase, false, n > 0 && cachedU8[ptrA + lenA - 1] !== 10 ? n - 1 : -1, m > 0 && cachedU8[ptrB + lenB - 1] !== 10 ? m - 1 : -1, 0, 0,
  );
  return res === null ? null : cachedNodeBuf.toString('latin1', res.pOut, res.pOut + res.outLen);
}

// ============================================================================
// Zero-JSON.parse / Zero-JSON.stringify Fused Dual-SIMD128 Block-Sync fast path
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
  const outArrCap = Math.max(Math.min(rawLen, 3 * 1024 * 1024) + 524288, 2 * 1024 * 1024);
  const slotMax = 65530;
  const pStartsA = align8(pOutArr + outArrCap);
  const pStartsB = align8(pStartsA + (slotMax + 6) * 4);
  const pAIds = align8(pStartsB + (slotMax + 6) * 4);
  const pBIds = align8(pAIds + (slotMax + 6) * 2);
  const pCntFirstA = align8(pBIds + (slotMax + 6) * 2);
  const pCntLastB = align8(pCntFirstA + (slotMax + 6) * 4);
  const workBase0 = align8(pCntLastB + (slotMax + 6) * 4);
  const pHt = workBase0;

  ensureWasmMem(Math.max(workBase0 + 2 * 1024 * 1024, INIT_PAGES * 65536));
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
  const metaBase = pMeta >> 2, aBase = pAIds >> 1, bBase = pBIds >> 1, cABase = pCntFirstA >> 2, cBBase = pCntLastB >> 2;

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
            n = wasm.scanAndInternOld(pRaw, pos, rawLen, pStartsA, pMeta, pHt, pAIds, pCntFirstA);
            if (n < 0) return null;
            pos = cachedI32[metaBase]; bareA = cachedI32[metaBase + 1]; maxId = cachedI32[metaBase + 3]; gotOld = true;
          } else if (kNew >= 0) {
            if (!gotOld) return null;
            pos = skipWs(rawBuf, kNew, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return null;
            pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 34) return null;
            cachedI32[metaBase] = slotMax;
            m = wasm.scanAndInternNew(pRaw, pos, rawLen, pStartsB, pMeta, pStartsA, n, bareA, pHt, pAIds, pBIds, pCntFirstA, pCntLastB);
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
    const u16 = cachedU16, i32 = cachedI32;
    let prefix = 0; const minNM = n < m ? n : m;
    while (prefix < minNM) {
      const id = u16[aBase + prefix];
      if (id !== u16[bBase + prefix]) break;
      i32[cABase + id]--; i32[cBBase + id]--;
      prefix++;
    }
    if (prefix === n && prefix === m) {
      writeAscii(`"${FORMAT} old=${n} new=${n} hunks=0 deleted=0 inserted=0\\n"`);
    } else {
      let suffix = 0; const maxSuf = minNM - prefix;
      while (suffix < maxSuf) {
        const id = u16[aBase + n - 1 - suffix];
        if (id !== u16[bBase + m - 1 - suffix]) break;
        i32[cABase + id]--; i32[cBBase + id]--;
        suffix++;
      }
      const midN = n - prefix - suffix, midM = m - prefix - suffix;
      const res = solveInternedAndFormatWasm(
        wasm, pCtx, pRaw, pStartsA, n, pRaw, pStartsB, m, prefix, suffix, midN, midM, maxId,
        pAIds + (prefix << 1), pBIds + (prefix << 1), pCntFirstA, pCntLastB,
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

function runCasesJsonBuffer(rawBuf) {
  const rawLen = rawBuf.length, pRaw = 384;
  const wasm = ensureWasmMem(Math.max(pRaw + rawLen + 64, INIT_PAGES * 65536));
  cachedU8.set(rawBuf, pRaw);
  return runCasesJsonInWasm(wasm, pRaw, rawLen);
}

function runCasesJsonFile(filePath) {
  const fd = openSync(filePath, 'r');
  let rawLen = 0, wasm;
  const pRaw = 384;
  try {
    rawLen = fstatSync(fd).size;
    wasm = ensureWasmMem(Math.max(pRaw + rawLen + 64, INIT_PAGES * 65536));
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

module.exports = { getWasmCore, runCasesJsonBuffer, runCasesJsonFile, run };
