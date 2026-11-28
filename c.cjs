'use strict';
// High-speed exact drop-in implementation of makefun-diff 1.0.0 (V20).
// Pure-CJS 19B-TS -> 3.875 MiB (62 pages, ZERO mem.grow) Overlaid Pre-Slid Streaming WASM SIMD128:
// - 960 KiB direct output buffer overlaid over hot intern/solve buffers (0 cold output pages!)
// - trimSolveAndFormat runs prefix/suffix + Certified Kadane Phi + Bitset Pareto-LIS + Myers + formatPatch in 1 WASM call
// - 64B/iter zero-waste SIMD128 raw-JSON scanner + inline old eqBytes + 8B interleaved pIdMeta
// - 64B/iter SIMD128 Block-Sync direct-JSON scanner (ZERO cntB zero-fill, ZERO Step-1 pass)
// - Zero-alloc single-buffer WASM builder + SIMD128 wild-copy JSON patch emitter.

const { setFlagsFromString } = require('node:v8');
setFlagsFromString(
  '--no-incremental-marking --no-concurrent-recompilation --no-turbofan --no-maglev ' +
  '--no-concurrent-sparkplug --no-concurrent-marking --no-concurrent-sweeping ' +
  '--no-concurrent-minor-ms-marking --no-concurrent-array-buffer-sweeping ' +
  '--single-threaded-gc --no-use-osr --no-wasm-tier-up --no-wasm-dynamic-tiering ' +
  '--wasm-lazy-compilation --wasm-num-compilation-tasks=1',
);

const { openSync, fstatSync, readSync, writeSync, closeSync } = require('node:fs');

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;
const INIT_PAGES = 62; // 3.875 MiB: exact zero-grow budget for overlaid streaming
const I32 = 0x7f, I64 = 0x7e, V128 = 0x7b;
const ASCII_TBL = ['makefun-diff/1 old=', ' new=', ' hunks=', ' deleted=', ' inserted='];

const OP1 = new Uint8Array(128);
OP1[59]=0x0b; OP1[58]=0x05; OP1[82]=0x0f; OP1[43]=0x6a; OP1[45]=0x6b; OP1[42]=0x6c;
OP1[47]=0x6d; OP1[68]=0x6e; OP1[37]=0x70; OP1[38]=0x71; OP1[124]=0x72; OP1[94]=0x73;
OP1[60]=0x48; OP1[62]=0x4a; OP1[61]=0x46; OP1[33]=0x47; OP1[90]=0x45; OP1[76]=0x4c;
OP1[71]=0x4e; OP1[40]=0x74; OP1[41]=0x75; OP1[85]=0x76; OP1[84]=0x68;

function writeUleb(u, p, v) {
  let x = v >>> 0;
  while (x >= 0x80) { u[p++] = (x & 0x7f) | 0x80; x >>>= 7; }
  u[p++] = x;
  return p;
}

function writeSleb(u, p, v) {
  let x = v | 0;
  for (;;) {
    const b = x & 0x7f; x >>= 7;
    if ((x === 0 && (b & 0x40) === 0) || (x === -1 && (b & 0x40) !== 0)) { u[p++] = b; return p; }
    u[p++] = b | 0x80;
  }
}

const HASH_HDR = [0x20,0,0x20,0,0x6a,0x21,0,0x20,0,0x41,8,0x4e,0x04,0x40];
const GOLD64_SLEB = [0x95, 0xf8, 0xa9, 0xfa, 0x97, 0xf3, 0xee, 0x9b, 0x9e, 0x7f];
function emitHashIn(u, p, ptrL, startL, lenL, hL, tmpL, i64L) {
  const E = (a) => { for (let i = 0; i < a.length; i++) u[p++] = a[i]; };
  E([0x20, ptrL, 0x20, startL, 0x6a, 0x21, tmpL, 0x20, lenL, 0x41, 8, 0x4e, 0x04, 0x40,
       0x20, tmpL, 0x29, 0, 0,
       0x20, tmpL, 0x20, lenL, 0x6a, 0x41, 8, 0x6b, 0x29, 0, 0, 0x85,
       0x20, lenL, 0xad, 0x85, 0x42]);
    E(GOLD64_SLEB);
    E([0x7e, 0x22, i64L, 0x42, 32, 0x88, 0xa7, 0x20, i64L, 0xa7, 0x73, 0x21, hL,
     0x05, 0x20, lenL, 0x41, 4, 0x4e, 0x04, 0x40, 0x20, lenL, 0x20, tmpL, 0x28, 0, 0, 0x73, 0x41]);
    p = writeSleb(u, p, -2048144789);
    E([0x6c, 0x20, tmpL, 0x20, lenL, 0x6a, 0x41, 4, 0x6b, 0x28, 0, 0, 0x73, 0x22, hL,
       0x20, hL, 0x41, 16, 0x76, 0x73, 0x41]);
    p = writeSleb(u, p, -2048144789);
    E([0x6c, 0x22, hL, 0x20, hL, 0x41, 13, 0x76, 0x73, 0x21, hL,
     0x05, 0x41]); p = writeSleb(u, p, -2128831035);
    E([0x20, lenL, 0x73, 0x21, hL, 0x20, lenL, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 0, 0x73, 0x41]);
    p = writeSleb(u, p, 16777619); E([0x6c, 0x21, hL, 0x20, lenL, 0x41, 1, 0x4a, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 1, 0x73, 0x41]);
    p = writeSleb(u, p, 16777619); E([0x6c, 0x21, hL, 0x20, lenL, 0x41, 2, 0x4a, 0x04, 0x40, 0x20, hL, 0x20, tmpL, 0x2d, 0, 2, 0x73, 0x41]);
    p = writeSleb(u, p, 16777619); E([0x6c, 0x22, hL, 0x20, hL, 0x41, 16, 0x76, 0x73, 0x21, hL, 0x0b, 0x0b, 0x0b, 0x0b, 0x0b]);
  return p;
}
void HASH_HDR;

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

function emitCopyLine(u, p, dst, ch2, ptr, ps, li, bare, jm, sL, lenL) {
  const E = (a) => { for (let i = 0; i < a.length; i++) u[p++] = a[i]; };
  u[p++]=0x20; u[p++]=dst; u[p++]=0x41; if (ch2<=63) u[p++]=ch2; else p=writeSleb(u,p,ch2); u[p++]=0x3a; u[p++]=0; u[p++]=0;
  E([0x20, dst, 0x41, 1, 0x6a, 0x21, dst,
     0x20, ps, 0x20, li, 0x41, 2, 0x74, 0x6a, 0x22, sL,
     0x28, 0, 4, 0x20, sL, 0x28, 0, 0, 0x22, sL, 0x6b, 0x21, lenL,
     0x20, ptr, 0x20, sL, 0x6a, 0x21, sL,
     0x20, lenL, 0x41, 16, 0x4e, 0x04, 0x40,
       0x20, lenL, 0x41, 64, 0x4c, 0x04, 0x40,
         0x20, dst, 0x20, sL, 0xfd, 0, 0, 0, 0xfd, 11, 0, 0,
         0x20, lenL, 0x41, 32, 0x4a, 0x04, 0x40,
           0x20, dst, 0x20, sL, 0xfd, 0, 0, 16, 0xfd, 11, 0, 16,
           0x20, lenL, 0x41, 48, 0x4a, 0x04, 0x40,
             0x20, dst, 0x20, sL, 0xfd, 0, 0, 32, 0xfd, 11, 0, 32,
           0x0b,
         0x0b,
         0x20, dst, 0x20, lenL, 0x6a, 0x41, 16, 0x6b, 0x20, sL, 0x20, lenL, 0x6a, 0x41, 16, 0x6b, 0xfd, 0, 0, 0, 0xfd, 11, 0, 0,
       0x05,
         0x20, dst, 0x20, sL, 0x20, lenL, 0xfc, 0x0a, 0, 0,
       0x0b,
     0x05,
       0x20, lenL, 0x41, 8, 0x4e, 0x04, 0x40,
         0x20, dst, 0x20, sL, 0x29, 0, 0, 0x37, 0, 0,
         0x20, dst, 0x20, lenL, 0x6a, 0x41, 8, 0x6b, 0x20, sL, 0x20, lenL, 0x6a, 0x41, 8, 0x6b, 0x29, 0, 0, 0x37, 0, 0,
       0x05,
         0x20, dst, 0x20, sL, 0x20, lenL, 0xfc, 0x0a, 0, 0,
       0x0b,
     0x0b,
     0x20, dst, 0x20, lenL, 0x6a, 0x21, dst,
     0x20, li, 0x20, bare, 0x46, 0x04, 0x40,
       0x20, jm, 0x04, 0x40,
         0x20, dst, 0x41]); p=writeSleb(u,p,92); E([0x3a, 0, 0, 0x20, dst, 0x41]); p=writeSleb(u,p,110);
         E([0x3a, 0, 1, 0x20, dst, 0x41, 37, 0x3a, 0, 2, 0x20, dst, 0x41]); p=writeSleb(u,p,92);
         E([0x3a, 0, 3, 0x20, dst, 0x41]); p=writeSleb(u,p,110); E([0x3a, 0, 4, 0x20, dst, 0x41, 5, 0x6a, 0x21, dst,
       0x05,
         0x20, dst, 0x41, 10, 0x3a, 0, 0, 0x20, dst, 0x41, 37, 0x3a, 0, 1, 0x20, dst, 0x41, 10, 0x3a, 0, 2,
         0x20, dst, 0x41, 3, 0x6a, 0x21, dst,
       0x0b,
     0x0b]);
  return p;
}

// Compact Sparkplug-optimal mnemonic decoder (tiny bytecode, zero closures)
function decodeAsm(src, u, p) {
  const n = src.length;
  let i = 0;
  while (i < n) {
    const ch = src.charCodeAt(i++);
    if (ch <= 32) continue;
    const o1 = OP1[ch];
    if (o1 !== 0) { u[p++] = o1; continue; }
    let v = 0, b = 0, a2 = 0, a3 = 0, a4 = 0, a5 = 0, a6 = 0, a7 = 0, a8 = 0;
    switch (ch) {
      case 103: case 115: case 116: case 122: case 117: case 100: case 98: case 102: case 107:
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
        if (ch === 103) { u[p++] = 0x20; u[p++] = v; }
        else if (ch === 115) { u[p++] = 0x21; u[p++] = v; }
        else if (ch === 116) { u[p++] = 0x22; u[p++] = v; }
        else if (ch === 122) { u[p++] = 0x41; u[p++] = 0; u[p++] = 0x21; u[p++] = v; }
        else if (ch === 117 || ch === 100) { u[p++]=0x20; u[p++]=v; u[p++]=0x41; u[p++]=1; u[p++]=ch===117?0x6a:0x6b; u[p++]=0x21; u[p++]=v; }
        else { u[p++] = ch === 98 ? 0x0c : ch === 102 ? 0x0d : 0x10; u[p++] = v; }
        break;
      case 99: {
        let neg = 0; if (i < n && src.charCodeAt(i) === 45) { neg = 1; i++; }
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
        if (neg) v = -v;
        u[p++]=0x41; if (v>=-64 && v<=63) u[p++]=v&0x7f; else p=writeSleb(u,p,v); break;
      }
      case 123: u[p++]=0x02; u[p++]=0x40; u[p++]=0x03; u[p++]=0x40; break;
      case 125: u[p++]=0x0b; u[p++]=0x0b; break;
      case 66: u[p++]=0x02; u[p++]=0x40; break;
      case 63: u[p++]=0x04; u[p++]=0x40; break;
      case 73: u[p++]=0x04; u[p++]=0x7f; break;
      case 109: case 119: case 121: case 112: case 104: case 113:
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
        u[p++] = ch === 109 ? 0x28 : ch === 119 ? 0x36 : ch === 121 ? 0x2d : ch === 112 ? 0x3a : ch === 104 ? 0x2f : 0x3b;
        u[p++] = 0; if (v < 128) u[p++] = v; else p = writeUleb(u, p, v); break;
      case 97: case 114: case 101: case 120: case 111:
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { b = b * 10 + d; i++; } else break; }
        i++;
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
        u[p++]=0x20; u[p++]=b; u[p++]=0x20; u[p++]=v;
        if (ch === 111) { u[p++]=0x6a; u[p++]=0x2d; u[p++]=0; u[p++]=0; }
        else {
          u[p++]=0x41; u[p++]=(ch === 97 || ch === 114) ? 2 : 1; u[p++]=0x74; u[p++]=0x6a;
          if (ch === 114 || ch === 120) { u[p++]=ch===114?0x28:0x2f; u[p++]=0; u[p++]=0; }
        }
        break;
      case 67: case 87:
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
        v <<= 2;
        if (ch === 67) { u[p++]=0x20; u[p++]=0; u[p++]=0x28; u[p++]=0; } else { u[p++]=0x36; u[p++]=0; }
        if (v < 128) u[p++]=v; else p=writeUleb(u,p,v); break;
      case 65: case 88:
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { b = b * 10 + d; i++; } else break; }
        b <<= 2; i++;
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
        u[p++]=0x20; u[p++]=0; u[p++]=0x28; u[p++]=0; if (b<128) u[p++]=b; else p=writeUleb(u,p,b);
        u[p++]=0x20; u[p++]=v; u[p++]=0x41; u[p++]=2; u[p++]=0x74; u[p++]=0x6a;
        if (ch === 88) { u[p++]=0x28; u[p++]=0; u[p++]=0; } break;
      case 86: case 118: case 83:
        while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { v = v * 10 + d; i++; } else break; }
        u[p++]=0xfd;
        if (ch === 86) { u[p++]=0; u[p++]=0; u[p++]=v; }
        else if (ch === 83) u[p++]=v;
        else { u[p++]=0x0c; for (let j=0;j<16;j++) u[p++]=v; }
        break;
      case 77: case 70: u[p++]=0xfc; u[p++]=ch===77?0x0a:0x0b; u[p++]=0; if (ch===77) u[p++]=0; break;
      case 72: case 80: case 69: case 78: case 75: {
        let k = 0; b = 0; v = 0;
        for (;;) {
          let x = 0; while (i < n) { const d = src.charCodeAt(i) - 48; if (d >= 0 && d <= 9) { x = x * 10 + d; i++; } else break; }
          if (k===0) b=x; else if (k===1) v=x; else if (k===2) a2=x; else if (k===3) a3=x; else if (k===4) a4=x;
          else if (k===5) a5=x; else if (k===6) a6=x; else if (k===7) a7=x; else a8=x;
          k++; if (i < n && src.charCodeAt(i) === 44) i++; else break;
        }
        if (ch === 72) p = emitHashIn(u, p, b, v, a2, a3, a4, a5);
        else if (ch === 80) p = emitEqIn(u, p, b, v, a2, a3, a4);
        else if (ch === 75) p = emitCopyLine(u, p, b, v, a2, a3, a4, a5, a6, a7, a8);
        else if (ch === 69) {
          const s = ASCII_TBL[v];
          for (let j=0;j<s.length;j++) { const cc=s.charCodeAt(j); u[p++]=0x20; u[p++]=b; u[p++]=0x41; if (cc<=63) u[p++]=cc; else p=writeSleb(u,p,cc); u[p++]=0x3a; u[p++]=0; u[p++]=j; }
          u[p++]=0x20; u[p++]=b; u[p++]=0x41; u[p++]=s.length; u[p++]=0x6a; u[p++]=0x21; u[p++]=b;
        } else {
          u[p++]=0x20; u[p++]=v; u[p++]=0x04; u[p++]=0x40;
            u[p++]=0x20; u[p++]=b; u[p++]=0x41; p=writeSleb(u,p,92); u[p++]=0x3a; u[p++]=0; u[p++]=0;
            u[p++]=0x20; u[p++]=b; u[p++]=0x41; p=writeSleb(u,p,110); u[p++]=0x3a; u[p++]=0; u[p++]=1;
            u[p++]=0x20; u[p++]=b; u[p++]=0x41; u[p++]=2; u[p++]=0x6a; u[p++]=0x21; u[p++]=b;
          u[p++]=0x05;
            u[p++]=0x20; u[p++]=b; u[p++]=0x41; u[p++]=10; u[p++]=0x3a; u[p++]=0; u[p++]=0;
            u[p++]=0x20; u[p++]=b; u[p++]=0x41; u[p++]=1; u[p++]=0x6a; u[p++]=0x21; u[p++]=b;
          u[p++]=0x0b;
        }
        break;
      }
      case 74: p = decodeAsm(INTERN_OLD_BODY, u, p); break;
    }
  }
  return p;
}

// Inline old-line interner with inline SIMD128 equality check P (zero call overhead!)
const INTERN_OLD_BODY = `g20g19-s21H0,19,21,22,27,34g22c65535&s23g22c-65536&s24g0g19+s29{r5,23t25Z?a5,23g24g32|w0g7g32c3(+t27g33c16(c1|w0g27c0w4e6,33g32q0u32b2;g25c-65536&g24=?g25c65535&s26g7g26c3(+t27m0c16Uc2(g3+t28m0s30g28m4g30-g21=?g0g30+s30P29,30,21,28,31g31?g27g27m0c1+w0e6,33g26q0b4;;;g23c1+c65535&s23b0}u33g20s19`;

const JSON_WASM_FUNCS = [
  // 0: scanAndInternOld
  [[[26, I32], [1, I64], [5, V128]], `g5c0c262144Fc1s32z33g3g4m0c2(+s8g1g2G?c-1R;g0g1+t17y0c34!?c-1R;g17c1+t17s16g16g0-s19g3t9g19w0g0g2+t18c68-s10v32s36v96s37v34s38v92s39{g17g10>f1g17V0t35g36S113g37S44g35g38S35S80g35g39S35S80S100t11Z?g17c16+t17V0t35g36S113g37S44g35g38S35S80g35g39S35S80S100t11Z?g17c16+t17V0t35g36S113g37S44g35g38S35S80g35g39S35S80S100t11Z?g17c16+t17V0t35g36S113g37S44g35g38S35S80g35g39S35S80S100t11Z?g17c16+s17b4;;;;{g11Zf1g11Ts12g17g12+t13y0s14g14c92=?g13y1s15g15c110=?g9c4+t9g8G?c-2R;g9g13g0-c2+t20w0J:g15c114=?g13h2c28252=?g9c4+t9g8G?c-2R;g9g13g0-c4+t20w0g0g3g5g6g7g19g20g32g33k9s32u33g20s19g12c4+t12c16<?g11c-1g12(&s11b5:g13c4+s17b7;;:g15c34!g15c92!&g15c116!&g15c98!&g15c102!&?c-1R;;;g12c2+t12c16<?g11c-1g12(&s11b2:g13c2+s17b4;;g14c34=?z15g13g0-s20g19g20<?c1s15g9c4+t9g8G?c-2R;g9g20w0g0g3g5g6g7g19g20g32g33k9s32u33;g4g20c1+w0g4g15w4g4g13g16-w8g4g32c1-w12g33R;c-1R}g17c16+s17b0}{g17g18G?c-1R;g17y0s14g14c34=?z15g17g0-s20g19g20<?c1s15g9c4+t9g8G?c-2R;g9g20w0g0g3g5g6g7g19g20g32g33k9s32u33;g4g20c1+w0g4g15w4g4g17g16-w8g4g32c1-w12g33R;g14c92=?g17c1+g18G?c-1R;g17y1s15g15c110=?g9c4+t9g8G?c-2R;g9g17g0-c2+t20w0g0g3g5g6g7g19g20g32g33k9s32u33g20s19:g15c114!g15c34!&g15c92!&g15c116!&g15c98!&g15c102!&?c-1R;;g17c2+s17b1;g14c32<g14c128G|?c-1R;u17b0}c-1`],

  // 1: scanAndInternNew
  [[[37, I32], [1, I64], [5, V128]], `g4m0s13g1g2G?c-1R;g0g1+t18y0c34!?c-1R;g18c1+t18s21g3t22g21g0-w0g0g2+t19c20-s20z14z15g6g7-s16r5,16s17v32s52v96s53v34s54v92s55{g15g16<?r5,15s23g17g23-s24g19g18-t44g24<?g44s24;z25{g25c64+g24>f1g0g23+g25+t44V0g18g25+t45V0S81g44V16g45V16S81S80g44V32g45V32S81S80g44V48g45V48S81S80S83f1g25c64+s25b0}g25c32+g24L?g0g23+g25+t44V0g18g25+t45V0S81g44V16g45V16S81S80S83Z?g25c32+s25;;g25c16+g24L?g0g23+g25+V0g18g25+V0S81S83Z?g25c16+s25;;g25?g23g25+s26g18g0-g23-s27a5,15s28{g15g16Gf1g28m4t29g26>f1g14c1+g13G?c-2R;g22c4+t22g29g27+w0x9,15s30e10,14g30q0g11g30c3(+t44g14c16(g44m4c65535&c1+|w4u14u15g28c4+s28b0}g0g22m0+s18;;g18g0-s31z49B{g18g20>f1g18V0t51g52S113g53S44g51g54S35S80g51g55S35S80S100t36Z?g18c16+s18b1;{g36Zf1g36Ts37g18g37+t38y0s34g34c92=?g38y1s35g35c110=?g38c2+t18g0-s32b6;g35c114=?g38h2c28252=?g38c4+t18g0-s32b7;:g35c34!g35c92!&g35c116!&g35c98!&g35c102!&?c-1R;;g37c2+t37c16<?g36c-1g37(&s36b2:g38c2+s18b4;;g34c34=?c1s49g38g0-s32g38c1+s18b5;c-1R}g18c16+s18b0}{g18g19G?c-1R;g18y0s34g34c34=?c1s49g18g0-s32u18b3;g34c92=?g18c1+g19G?c-1R;g18y1s35g35c110=?g18c2+t18g0-s32b4;g35c114!g35c34!&g35c92!&g35c116!&g35c98!&g35c102!&?c-1R;g18c2+s18b1;g34c32<g34c128G|?c-1R;u18b0};g49g31g32=&?g4g18g0-w0g4c0w4g4g32g21g0--w8g14R;g14c1+g13G?c-2R;g22c4+t22g32w0g32g31-s33g0g31+s46Bg15g6<?a5,15t44m0s45g44m4g45-g33=?g46g0g45+g33k10?x9,15s30e10,14g30q0g11g30c3(+t44g14c16(g44m4c65535&c1+|w4u15b3;;g15c1+t43g6<?a5,43t44m0s45g44m4g45-g33=?g46g0g45+g33k10?x9,43s30e10,14g30q0g11g30c3(+t44g14c16(g44m4c65535&c1+|w4g15c2+s15b4;;;;H0,31,33,39,44,50g39c65535&s40g39c-65536&s41c65535s30{r8,40t42Zf1g42c-65536&g41=?g42c65535&s43g11g43c3(+m0c16Uc2(g5+t44m0s45g44m4g45-g33=?g46g0g45+g33k10?g43s30b4;;;g40c1+c65535&s40b0}e10,14g30q0g30c65534<?g11g30c3(+t44g14c16(g44m4c65535&c1+|w4g44m0t44c65535&c1=?g44c16Uc1+s15:u15;;;u14g49?g4g18g0-w0g4c1w4g4g32g21g0--w8g14R;b0}c-1`],

  // 2: smallEditDist
  [[[10, I32]], `{g2g3Gf1g4g5Gf1x0,2x1,4!f1u2u4b0}{g3g2Lf1g5g4Lf1g3c1-s13g5c1-s14x0,13x1,14!f1g13s3g14s5b0}g3g2-s7g5g4-s8g7Z?g8R;g8Z?g7R;g7c1=?x0,2s16g4s14{g14g5Gf1x1,14g16=?g8c1-R;u14b0}g8c1+R;g8c1=?x1,4t16c65534<?g2s13{g13g3Gf1x0,13g16=?g7c1-R;u13b0};g7c1+R;g7g8+s9g9c1+s10a6,10c0w0c1s11{g11g9>f1c0g11-s12{g12g11>f1g10g12+s15g12c0g11-=?g15c1+s16r6,16s13:g12g11!?g15c1-s16r6,16g15c1+s16r6,16<?r6,16s13:g15c1-s16r6,16c1+s13;:g15c1-s16r6,16c1+s13;;g13g12-s14{g13g7Gf1g14g8Gf1g2g13+s16x0,16g4g14+s16x1,16!f1u13u14b0}a6,15g13w0g13g7G?g14g8G?g11R;;g12c2+s12b0}u11b0}g9`],

  // 3: myersChunk
  [[[17, I32]], `g3g5+s13g13c1+s14a6,14c0w0g9c0w0g8c0w0c1s15c-1s25c1s16{g16g13>f1a9,16g15w0c0g16-s17{g17g16>f1g14g17+s18g17c0g16->Ig18c1-s26r6,26:c-1;s19g17g16<Ig18c1+s26r6,26:c-1;s20g19c0GIg19g3<Ig19c1+:c-1;:c-1;s21g20c0GIg20g17-c1-g5<Ig20:c-1;:c-1;s22g21c0<?g22c0<?a7,18c-1w0a8,15c-1w0u15g17c2+s17b2;;g21g22GIg21:g22;s23g23g17-s24{g23g3Gf1g24g5Gf1g2g23+s26x0,26g4g24+s26x1,26!f1u23u24b0}a7,18g23w0a8,15g23w0u15g23g3G?g24g5G?g16s25b5;;g17c2+s17b0}g6s26g7s6g26s7u16b0}g3g5-s17g25s16{g16c1<f1g16c1-s26r9,26s27g17c1-s28g17c1+s29g28c0g26-GIg28g26LIg27g28g26+c1)+s18r8,18:c-1;:c-1;s19g29c0g26-GIg29g26LIg27g29g26+c1)+s18r8,18:c-1;:c-1;s20g19c0GIg19g3<Ig19c1+:c-1;:c-1;s21g20c0GIg20g17-c1-g5<Ig20:c-1;:c-1;s22g21g22G?g10g26+c0p0a11,26g2g19+w0a12,26g4g19+g28-w0g28s17:g10g26+c1p0a11,26g2g20+w0a12,26g4g20+g29-w0g29s17;g26s16b0}g25`],

  // 4: writeUint
  [[[3, I32]], `g1Z?g0c48p0g0c1+R;g0s2g0s3{g1Zf1g3g1c10%c48+p0g1c10Ds1u3b0}g3s0d3{g2g3Gf1g2y0s4g2g3y0p0g3g4p0u2d3b0}g0`],

  // 5: formatPatch
  [[[24, I32]], `g11s16z17z18z19g13?g16c34p0u16;z20{g20g10Gf1g17r8,20+s17g18r9,20+s18r6,20s21g20Z?g12c0w0c1s19:g20c1-s37r6,37r8,37+s22g21g22-c6>?g19c1(c1-s37a12,37g20w0g19c1(s37a12,37g20w0u19;;u20b0}g10c0>?g19c1(c1-s37a12,37g10w0;E16,0g16g2k4s16E16,1g16g5k4s16E16,2g16g19k4s16E16,3g16g17k4s16E16,4g16g18k4s16N16,13z23{g23g19Gf1g23c1(s37r12,37s24u37r12,37s25r6,24s32r7,24s33g32c3>Ig32c3-:c0;s26g33g32g26--s27g25c1-s37r6,37r8,37+s34r7,37r9,37+s35g2g34-t36c3>?c3s36;g34g36+s28g35g36+s29g16c64p0g16c32p1g16c2+s16g16g26c1+k4s16g16c32p0u16g16g28g26-k4s16g16c32p0u16g16g27c1+k4s16g16c32p0u16g16g29g27-k4s16N16,13g26s30g24s31{g31g25Gf1r6,31s32r7,31s33r8,31s34r9,31s35{g30g32Gf1g30s37K16,61,0,1,37,14,13,38,39u30b0}z36{g36g34Gf1g32g36+s37K16,45,0,1,37,14,13,38,39u36b0}z36{g36g35Gf1g33g36+s37K16,43,3,4,37,15,13,38,39u36b0}g32g34+s30u31b0}{g30g28Gf1g30s37K16,61,0,1,37,14,13,38,39u30b0}u23b0}g13?g16c34p0u16;g16g11-`],

  // 6: pushChangeWasm
  [[[2, I32]], `g3c0G?g4c0G?C31t5c0>?g5c1-s6g5C51L?X29,6c0G?X30,6c0G?X27,6X29,6+g1=?X28,6X30,6+g2=?A29,6X29,6g3+w0A30,6X30,6g4+w0R;;;;;;;;C31t5C51G?g0g5c1+W31R;A27,5g1w0A28,5g2w0A29,5g3w0A30,5g4w0g0g5c1+W31`],

  // 7: solveLeafWasm
  [[[14, I32]], `C0s5C2s6C7s7{g2Zf1g4Zf1x5,1x6,3!f1u1u3d2d4b0}g2c1>g4c1>&?C4s15C6s16z8z17{g8g2Gf1g8g4Gf1g1g2+c1-g8-s10x5,10s9g3g4+c1-g8-s10x6,10g9!f1u8g9g16L?g15g9c3(+t18m0c65535&c1=?g18m4c65535&c1=?g8s17;;;b0}g17?g2g17-s2g4g17-s4;;g2Z?g4c0>?g0g7g1+g7g3+c0g4k6;c0R;g4Z?g0g7g1+g7g3+g2c0k6c0R;g2c1=?g4c1=?g0g7g1+g7g3+c1c1k6c0R;C4x5,1t9c3(+m4c65535&?c1s8{g8g4Gf1g3g8+s10x6,10g9=?g0g7g1+g7g3+c0g8k6g8c1+g4<?g0g7g1+c1+g7g3+g8+c1+c0g4g8-c1-k6;c0R;u8b0};g0g7g1+g7g3+c1g4k6c0R;g4c1=?x6,3t9c65534<?c1s8{g8g2Gf1g1g8+s10x5,10g9=?g0g7g1+g7g3+g8c0k6g8c1+g2<?g0g7g1+g8+c1+g7g3+c1+g2g8-c1-c0k6;c0R;u8b0};g0g7g1+g7g3+g2c1k6c0R;g2g4+C52>?g0c1W50g0g1g3c0g2-c0g4-k6c0R;C23s11C24s12C25s13g5g6g1g2g3g4C20C21C26C22g11g12g13k3s10z8{g8g10Gf1o11,8s14g0g7r12,8+g7r13,8+g14Zg14c1=k6u8b0}c0`],

  // 8: solveCertifiedWasm
  [[[60, I32]], `C0s1C1s2C2s3C3s4C4s5C6s7C7s8C9s9C42s10C43s11C46s12C16s45C17s46C18s47C44s48C47s49C48s50g0c0W31g0g2g4+W49g0c0W50g9c0g7c3Uc4+Fg2g4+c128L?g0c0g2c0g4k7c0<?c-1R;C31R;C8?z16{g16g4Gf1x3,16t17g7L?g5g17c3(+t27m0c65535&c1=?g27m4c65535&c1=?g27g16g8+c16(c1|w4;;;u16b0};z14z40z15{g15g2Gf1x1,15s17g5g17c3(+t27m0c65535&c1=?g27m4t27c65535&c1=?g14g50G?c-5R;g27c16Ug8-s16c1s25c1s24c1s26{g15g25+t27g2Gf1g16g25+t53g4Gf1x1,27t17x3,53!f1u25g5g17c3(+t53m0c65535&c1=?g53m4c65535&c1=?u24g25s26;;b0}A10,14g15w0A11,14g16w0A12,14g26w0A13,14g24w0C15g14+c0p0g16g26+c1-s51g40Z?A14,14c-1w0g45g51w0g46g24w0g47g14w0c1s40:g40c1-s27g16r45,27>?A14,14r47,27w0a45,40g51w0a46,40r46,27g24+w0a47,40g14w0u40:z21g40s22{g21g22Gf1g21g22+c1Us23r45,23g16<?g23c1+s21:g23s22;b0}g21c1-t27c0G?r46,27g24+s41A14,14r47,27w0:g24s41A14,14c-1w0;z21g40s22{g21g22Gf1g21g22+c1Us23r45,23g51L?g23c1+s21:g23s22;b0}g21c1-s27Bg27c0G?r46,27g41Gf1;g27c0GIr45,27g51=Ig27:g27c1+;:c0;s52g27c1+s53{g53g40Gf1r46,53g41>f1u53b0}g40g53-t54c0>?g52c1+t27g53!?a45,27a45,53g54c2(Ma46,27a46,53g54c2(Ma47,27a47,53g54c2(M;;a45,52g51w0a46,52g41w0a47,52g14w0g52c1+g54+s40;;;u14g15g25+s15b2;;u15b0}g40Z?c-1R;g40c1-s27r46,27c4<?c-1R;r47,27s44z13g44s18{g18c0<f1u13X14,18s18b0}g13s15g44s18{g15c1<f1C15g18+c1p0a10,15X10,18w0a11,15X11,18w0a48,15X12,18w0X13,18t24A45,15g24w0a12,15g24w0a49,15g15w0X14,18s18d15b0}g13c1+s27a49,27g27w0z19z15{g15g14Gf1C15g15+y0Z?X10,15s29X11,15s30X12,15s25X13,15s24{g19g13Gf1g19c1+s27r10,27g29Gf1u19b0}z21g13s22{g21g22Gf1g21g22+c1+c1Us23r11,23g30<?g23s21:g23c1-s22;b0}g21s20g19g20<?g19c1+s21g20s22:g20c1+s21g19s22;g21g22L?z41g21s18{g41g24Gf1g18s27{g27g13>f1r12,27c0>f1r49,27s27b0}g18s53{g53g27Gf1r49,53s54a49,53g27w0g54s53b0}g27g22>f1r12,27s42g24g41-s43g42g43<?g42s43;a12,27g42g43-t42w0g41g43+s41g42Z?a49,27g27c1+w0g27c1+s18:g27s18;b0}g41c0>?z16z38{g38g41Gf1g16g25Gf1g29g16+s27x1,27s17g5g17c3(+t27m0c65535&c1=?g27m4c65535&c1=?g9g17c3U+t27g27y0c1g17c7&(|p0u38;;u16b0};;;u15b0}z28z39z15{g15g13>f1g15Z?z29z30:r10,15r48,15+s29r11,15r48,15+s30;g15g13=?g2s33g4s34:g15c1+s27r10,27s33r11,27s34;g29g33!g30g34!|?{g29g33Gf1g30g34Gf1x1,29x3,30!f1u29u30b0}g33s31g34s32{g31g29Lf1g32g30Lf1g31c1-s21g32c1-s22x1,21x3,22!f1g21s31g22s32b0}g31g29-s35g32g30-s36g35g36|?g35g36+c900>?c-2R;g35Z?g36s37:g36Z?g35s37:g35c1=g36c1=&?c2s37:g1g3g29g31g30g32C19k2s37;;;z38g29s16{g16g31Gf1x1,16s17g5g17c3(+m4c65535&Z?u38:g9g17c3U+y0c1g17c7&(&?u38;;u16b0}g30s16{g16g32Gf1x3,16t17c65534G?u38:g9g17c3U+y0c1g17c7&(&?u38;;u16b0}A32,28g29w0A33,28g30w0A34,28g33w0A35,28g34w0A36,28g37g38-w0A37,28g15w0A38,28g15c1+w0g39g37+s39u28;;u15b0}g0g39W49g28Z?c0R;z15{g15g28>f1g15Z?c1s21:g15c1-s27X38,27s21;g15g28=?g13s22:X37,15s22;z41g21s16{g16g22>f1g41r12,16+s41u16b0}A39,15g41c1(w0u15b0}C40c0w0c1s15{g15g28>f1g15c1-s27X40,27X39,27-t41c0<?z41;A40,15g41X36,27+w0u15b0}A41,28c0w0g28c1-s15{g15c0<f1g15c1+s27X41,27X39,27-t41c0<?z41;A41,15g41X36,15+w0d15b0}z43X32,43s29X33,43s30c1s15{g15g28>f1g15g28=Ic1:X39,15X40,15X41,15+>;?g15c1-s27g15g28=?g2s33g4s34:X34,27s33X35,27s34;g33g29-s35g34g30-s36g43Zg15g28=&g35g36+C52>&?c-3R;g35Z?g36c0>?g0g8g29+g8g30+c0g36k6;:g36Z?g0g8g29+g8g30+g35c0k6:g35c1=g36c1=&?g0g8g29+g8g30+c1c1k6:g0g29g35g30g36k7c0<?c-4R;;;;g15g28<?g15s43X32,15s29X33,15s30;;u15b0}C31`],

  // 9: internOldLine
  [[[10, I32], [1, I64]], `g6g5-s9H0,5,9,10,15,19g10c65535&s11g10c-65536&s12g0g5+s17{r2,11t13Z?a2,11g12g7|w0g4g7c3(+t15g8c16(c1|w0g15c0w4e3,8g7q0g7c1+R;g13c-65536&g12=?g13c65535&s14g4g14c3(+t15m0c16Uc2(g1+t16m0s18g16m4g18-g9=?g17g0g18+g9k10?g15g15m0c1+w0e3,8g14q0g7R;;;g11c1+c65535&s11b0}g7`],

  // 10: eqBytes
  [[[1, I32]], `g2c16G?z3{g3c16+g2Gf1g0g3+V0g1g3+V0S81S83?c0R;g3c16+s3b0}g2c16-s3g0g3+V0g1g3+V0S81S83ZR;g2c8G?g0m0g1m0!?c0R;g0m4g1m4!?c0R;g2c8-s3g0g3+m0g1g3+m0!?c0R;g0g3+m4g1g3+m4=R;g2c4G?g0m0g1m0!?c0R;g2c4-s3g0g3+m0g1g3+m0=R;z3{g3g2Gf1g0g3+y0g1g3+y0!?c0R;u3b0}c1`],

  // 11: trimSolveAndFormat(ctx, n, m, pOutFmt, outCap, jsonMode, oldBareIdx, newBareIdx) -> outLen (<0 => JS fallback)
  [[[20, I32]], `
C53s14C54s15C4s16C55s24C56s25
g1g2<Ig1:g2;s8z9
{g9g8Gf1x14,9t13x15,9!f1g16g13c3(+s17g17g17m0c1-w0g17g17m4c1-w4u9b0}
g9g1=g9g2=&?
  C58g24g1C58g25g2C27C28C29C30c0g3C57g5c-1c-1k5R;
z10g8g9-s17
{g10g17Gf1g1c1-g10-s19x14,19t13g2c1-g10-s19x15,19!f1g16g13c3(+s19g19g19m0c1-w0g19g19m4c1-w4u10b0}
g1g9-g10-s11g2g9-g10-s12
g0g14g9c1(+W0g0g11W1g0g15g9c1(+W2g0g12W3g0g9W7g0g10W8
g11Z?
  C27g9w0C28g9w0C29c0w0C30g12w0c1s18
: g12Z?
  C27g9w0C28g9w0C29g11w0C30c0w0c1s18
: g0k8t18c0<?g18R;g18C59G?c-6R;C50?c-6R;;;
z26z27z19
{g19g18Gf1
  X27,19s20X28,19s21X29,19s22X30,19s23
  g20c3>Ig20c3-:c0;s17
  g20g22+c3+t13g1<Ig13:g1;s13
  g27g13g17-g23++s27
  g26r24,13r24,17-+g21g23+s13r25,13r25,21-+s26u19b0}
g26g27c4*+g18c72*+c2048+g4>?c-7R;
C58g24g1C58g25g2C27C28C29C30g18g3C57g5g6g7k5`],
];

const JSON_WASM_TYPES = [[8,1],[13,1],[7,1],[13,1],[2,1],[16,1],[5,0],[5,1],[1,1],[9,1],[3,1],[8,1]];
const JSON_WASM_EXPORTS = [
  ['scanAndInternOld',0],['scanAndInternNew',1],['formatPatch',5],['solveCertifiedWasm',8],['trimSolveAndFormat',11],
];

// Also make buildWasmBinary completely closure-free
function wStrAt(out, pos, s) { pos = writeUleb(out, pos, s.length); for (let i = 0; i < s.length; i++) out[pos++] = s.charCodeAt(i); return pos; }
function buildWasmBinary(funcs, types, exportsList, initPages) {
  const pages = initPages || INIT_PAGES;
  const out = new Uint8Array(16384);
  let p = 8, lp = 0, st = 0, len = 0;
  out[0] = 0; out[1] = 0x61; out[2] = 0x73; out[3] = 0x6d; out[4] = 1;

  out[p++] = 1; lp = p; p += 3; st = p;
  p = writeUleb(out, p, types.length);
  for (let i = 0; i < types.length; i++) {
    const [np, nr] = types[i]; out[p++] = 0x60; p = writeUleb(out, p, np);
    for (let j = 0; j < np; j++) out[p++] = I32;
    p = writeUleb(out, p, nr);
    for (let j = 0; j < nr; j++) out[p++] = I32;
  }
  len = p - st; out[lp] = (len & 0x7f) | 0x80; out[lp+1] = ((len >>> 7) & 0x7f) | 0x80; out[lp+2] = len >>> 14;

  out[p++] = 2; lp = p; p += 3; st = p;
  out[p++] = 1; p = wStrAt(out, p, 'env'); p = wStrAt(out, p, 'mem');
  out[p++] = 2; out[p++] = 1; p = writeUleb(out, p, pages); p = writeUleb(out, p, 8192);
  len = p - st; out[lp] = (len & 0x7f) | 0x80; out[lp+1] = ((len >>> 7) & 0x7f) | 0x80; out[lp+2] = len >>> 14;

  out[p++] = 3; lp = p; p += 3; st = p;
  p = writeUleb(out, p, funcs.length);
  for (let i = 0; i < funcs.length; i++) out[p++] = i;
  len = p - st; out[lp] = (len & 0x7f) | 0x80; out[lp+1] = ((len >>> 7) & 0x7f) | 0x80; out[lp+2] = len >>> 14;

  out[p++] = 7; lp = p; p += 3; st = p;
  p = writeUleb(out, p, exportsList.length);
  for (let i = 0; i < exportsList.length; i++) { p = wStrAt(out, p, exportsList[i][0]); out[p++] = 0; out[p++] = exportsList[i][1]; }
  len = p - st; out[lp] = (len & 0x7f) | 0x80; out[lp+1] = ((len >>> 7) & 0x7f) | 0x80; out[lp+2] = len >>> 14;

  out[p++] = 10; lp = p; p += 3; st = p;
  p = writeUleb(out, p, funcs.length);
  for (let i = 0; i < funcs.length; i++) {
    const [locals, src] = funcs[i];
    const flp = p; p += 2; const fStart = p;
    p = writeUleb(out, p, locals.length);
    for (let j = 0; j < locals.length; j++) { p = writeUleb(out, p, locals[j][0]); out[p++] = locals[j][1]; }
    p = decodeAsm(src, out, p); out[p++] = 0x0b;
    const flen = p - fStart; out[flp] = (flen & 0x7f) | 0x80; out[flp+1] = flen >>> 7;
  }
  len = p - st; out[lp] = (len & 0x7f) | 0x80; out[lp+1] = ((len >>> 7) & 0x7f) | 0x80; out[lp+2] = len >>> 14;
  return out.subarray(0, p);
}

let wasmCore = null, cachedBuf = null, cachedNodeBuf = null, cachedI32 = null, cachedU16 = null, cachedU8 = null;
function getWasmCore() {
  if (wasmCore !== null) return wasmCore;
  const memory = new WebAssembly.Memory({ initial: INIT_PAGES, maximum: 8192 });
  const mod = new WebAssembly.Module(buildWasmBinary(JSON_WASM_FUNCS, JSON_WASM_TYPES, JSON_WASM_EXPORTS, INIT_PAGES));
  wasmCore = { memory, exports: new WebAssembly.Instance(mod, { env: { mem: memory } }).exports };
  return wasmCore;
}
function ensureWasmMem(needBytes) {
  if (wasmCore === null) wasmCore = getWasmCore();
  const mem = wasmCore.memory;
  if (mem.buffer.byteLength < needBytes) mem.grow(((needBytes - mem.buffer.byteLength + 65535) >>> 16) + 16);
  if (cachedBuf !== mem.buffer) {
    cachedBuf = mem.buffer;
    cachedNodeBuf = Buffer.from(cachedBuf);
    cachedI32 = new Int32Array(cachedBuf);
    cachedU16 = new Uint16Array(cachedBuf);
    cachedU8 = new Uint8Array(cachedBuf);
  }
  return wasmCore.exports;
}
function getViews() { return { nodeBuf: cachedNodeBuf, i32: cachedI32, u16: cachedU16, u8: cachedU8 }; }
function align8(x) { return (x + 7) & ~7; }

function packCtxLayout(pCtx, pIdMeta, maxId, scratchBase, pChO, pChP, pChDels, pChIns, maxSlots, chCap, chunkMaxSum, pAIdsBase, pBIdsBase, pStartsA, pStartsB, pHunkBounds, pRaw) {
  const rSlots = maxSlots + 4;
  const pPaidBits = scratchBase;
  const pUA = align8(pPaidBits + (maxId >>> 3) + 16), pUB = align8(pUA + rSlots * 4), pUSpan = align8(pUB + rSlots * 4);
  const pUW = align8(pUSpan + rSlots * 4), pUPrev = align8(pUW + rSlots * 4), pUInLis = align8(pUPrev + rSlots * 4);
  const pFrontB = align8(pUInLis + rSlots + 16), pFrontW = align8(pFrontB + rSlots * 4), pFrontRun = align8(pFrontW + rSlots * 4);
  const pRunA = align8(pFrontRun + rSlots * 4), pRunB = align8(pRunA + rSlots * 4), pRunSpan = align8(pRunB + rSlots * 4);
  const pRunW = align8(pRunSpan + rSlots * 4), pRunFree = align8(pRunW + rSlots * 4), pNextFree = align8(pRunFree + rSlots * 4);
  const pSmallV = align8(pNextFree + rSlots * 4), pChunkVP = align8(pSmallV + 8192), pChunkVC = align8(pChunkVP + 2048);
  const pChunkOff = align8(pChunkVC + 2048), pOpKind = align8(pChunkOff + 1024), pOpX = align8(pOpKind + 512), pOpY = align8(pOpX + 1024);
  const pGX0 = align8(pOpY + 1024), pGY0 = align8(pGX0 + rSlots * 4), pGRawX1 = align8(pGY0 + rSlots * 4), pGRawY1 = align8(pGRawX1 + rSlots * 4);
  const pGS = align8(pGRawY1 + rSlots * 4), pGLAnc = align8(pGS + rSlots * 4), pGRAnc = align8(pGLAnc + rSlots * 4);
  const pBlkA = align8(pGRAnc + rSlots * 4), pKadL = align8(pBlkA + rSlots * 4), pKadR = align8(pKadL + rSlots * 4);
  const pChunkTr = align8(pKadR + rSlots * 4);
  const needEnd = align8(pChunkTr + (((chunkMaxSum + 2) * (chunkMaxSum + 3)) << 1));
  ensureWasmMem(needEnd);

  const i32 = cachedI32, cb = pCtx >> 2;
  i32[cb+4]=pIdMeta; i32[cb+5]=0; i32[cb+6]=maxId; i32[cb+9]=pPaidBits;
  i32[cb+10]=pUA; i32[cb+11]=pUB; i32[cb+12]=pUSpan; i32[cb+13]=pUW; i32[cb+14]=pUPrev; i32[cb+15]=pUInLis;
  i32[cb+16]=pFrontB; i32[cb+17]=pFrontW; i32[cb+18]=pFrontRun;
  i32[cb+19]=pSmallV; i32[cb+20]=pChunkVP; i32[cb+21]=pChunkVC; i32[cb+22]=pChunkOff; i32[cb+23]=pOpKind;
  i32[cb+24]=pOpX; i32[cb+25]=pOpY; i32[cb+26]=pChunkTr;
  i32[cb+27]=pChO; i32[cb+28]=pChP; i32[cb+29]=pChDels; i32[cb+30]=pChIns; i32[cb+31]=0;
  i32[cb+32]=pGX0; i32[cb+33]=pGY0; i32[cb+34]=pGRawX1; i32[cb+35]=pGRawY1; i32[cb+36]=pGS;
  i32[cb+37]=pGLAnc; i32[cb+38]=pGRAnc; i32[cb+39]=pBlkA; i32[cb+40]=pKadL; i32[cb+41]=pKadR;
  i32[cb+42]=pRunA; i32[cb+43]=pRunB; i32[cb+44]=pRunSpan; i32[cb+45]=pRunW; i32[cb+46]=pRunFree; i32[cb+47]=pNextFree;
  i32[cb+48]=maxSlots; i32[cb+51]=chCap; i32[cb+52]=chunkMaxSum;
  i32[cb+53]=pAIdsBase; i32[cb+54]=pBIdsBase; i32[cb+55]=pStartsA; i32[cb+56]=pStartsB;
  i32[cb+57]=pHunkBounds; i32[cb+58]=pRaw; i32[cb+59]=chCap;
}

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
  if (b === 123 || b === 91) {
    const close = b === 123 ? 125 : 93;
    pos = skipWs(buf, pos + 1, end); if (pos < end && buf[pos] === close) return pos + 1;
    while (pos < end) {
      if (b === 123) { pos = skipJsonString(buf, pos, end); if (pos < 0) return -1; pos = skipWs(buf, pos, end); if (pos >= end || buf[pos] !== 58) return -1; pos++; }
      pos = skipJsonValue(buf, pos, end); if (pos < 0) return -1;
      pos = skipWs(buf, pos, end); if (pos >= end) return -1;
      if (buf[pos] === 44) { pos = skipWs(buf, pos + 1, end); continue; }
      if (buf[pos] === close) return pos + 1;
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
function writeAllSync(fd, u8, offset, len) {
  let sent = 0;
  while (sent < len) { const w = writeSync(fd, u8, offset + sent, len - sent); if (w <= 0) return false; sent += w; }
  return true;
}

function runCasesJsonStream(wasm, pRaw, rawCap, initialLen, inFd, fileOffset, totalFileSize, outFd, slotMax) {
  const pCtx = 64, pMeta = 320, fixedChCap = 2560;
  // 62-page (3.875 MiB) zero-grow overlaid layout: pOutArr (960 KiB) shares hot intern+solve pages!
  const pStartsA = align8(pRaw + rawCap + 64);
  const pStartsB = align8(pStartsA + (slotMax + 6) * 4);
  const fixedChBase = align8(pStartsB + (slotMax + 6) * 4);
  const fixedHunkBounds = align8(fixedChBase + fixedChCap * 16);
  const overlayBase = align8(fixedHunkBounds + (fixedChCap * 2 + 4) * 4);
  const pOutArr = overlayBase, outArrCap = 960 * 1024;
  const pAIds = overlayBase, pBIds = align8(pAIds + (slotMax + 6) * 2), pIdMeta = align8(pBIds + (slotMax + 6) * 2);
  const workBase0 = align8(pIdMeta + (slotMax + 6) * 8), pHt = workBase0;

  ensureWasmMem(Math.max(pOutArr + outArrCap, INIT_PAGES * 65536));
  const fChO = fixedChBase, fChP = align8(fChO + fixedChCap * 4), fChD = align8(fChP + fixedChCap * 4), fChI = align8(fChD + fixedChCap * 4);
  packCtxLayout(pCtx, pIdMeta, slotMax, workBase0, fChO, fChP, fChD, fChI, 2048, fixedChCap, 250, pAIds, pBIds, pStartsA, pStartsB, fixedHunkBounds, pRaw);

  let rawLen = initialLen, rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);
  const slideAndTopUp = (pos) => {
    if (fileOffset >= totalFileSize) return pos;
    const rem = rawLen - pos;
    if (pos > 0 && rem > 0) cachedU8.copyWithin(pRaw, pRaw + pos, pRaw + rawLen);
    rawLen = rem;
    while (rawLen < rawCap && fileOffset < totalFileSize) {
      const want = Math.min(rawCap - rawLen, totalFileSize - fileOffset);
      const got = readSync(inFd, cachedU8, pRaw + rawLen, want, fileOffset);
      if (got <= 0) break;
      rawLen += got; fileOffset += got;
    }
    rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);
    return 0;
  };

  let pos = skipWs(rawBuf, 0, rawLen);
  if (pos >= rawLen || rawBuf[pos] !== 91) return false;
  pos = skipWs(rawBuf, pos + 1, rawLen);
  if (pos < rawLen && rawBuf[pos] === 93) {
    pos = skipWs(rawBuf, pos + 1, rawLen);
    if (pos !== rawLen || fileOffset < totalFileSize) return false;
    const e = new Uint8Array([91, 93]);
    return writeAllSync(outFd, e, 0, 2);
  }

  let outCursor = 0;
  const flushOut = () => {
    if (outCursor === 0) return true;
    const ok = writeAllSync(outFd, cachedU8, pOutArr, outCursor);
    outCursor = 0;
    return ok;
  };

  let caseIdx = 0;
  const metaBase = pMeta >> 2, cb = pCtx >> 2;

  while (pos < rawLen) {
    if (fileOffset < totalFileSize && pos > 0) { pos = slideAndTopUp(pos); pos = skipWs(rawBuf, pos, rawLen); }
    if (pos >= rawLen || rawBuf[pos] !== 123) return false;
    pos = skipWs(rawBuf, pos + 1, rawLen);

    let gotOld = false, gotNew = false, n = 0, bareA = 0, maxId = 0, m = 0, bareB = 0;

    while (pos < rawLen && rawBuf[pos] !== 125) {
      const kAfterInput = matchKey(rawBuf, pos, rawLen, 'input');
      if (kAfterInput >= 0) {
        pos = skipWs(rawBuf, kAfterInput, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return false;
        pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 123) return false;
        pos = skipWs(rawBuf, pos + 1, rawLen);
        while (pos < rawLen && rawBuf[pos] !== 125) {
          const kOld = matchKey(rawBuf, pos, rawLen, 'old');
          const kNew = kOld < 0 ? matchKey(rawBuf, pos, rawLen, 'new') : -1;
          if (kOld >= 0) {
            pos = skipWs(rawBuf, kOld, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return false;
            pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 34) return false;
            cachedI32[metaBase] = slotMax;
            n = wasm.scanAndInternOld(pRaw, pos, rawLen, pStartsA, pMeta, pHt, pAIds, pIdMeta);
            if (n < 0) return false;
            pos = cachedI32[metaBase]; bareA = cachedI32[metaBase + 1]; maxId = cachedI32[metaBase + 3]; gotOld = true;
          } else if (kNew >= 0) {
            if (!gotOld) return false;
            pos = skipWs(rawBuf, kNew, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return false;
            pos = skipWs(rawBuf, pos + 1, rawLen); if (pos >= rawLen || rawBuf[pos] !== 34) return false;
            cachedI32[metaBase] = slotMax;
            m = wasm.scanAndInternNew(pRaw, pos, rawLen, pStartsB, pMeta, pStartsA, n, bareA, pHt, pAIds, pBIds, pIdMeta, 0);
            if (m < 0) return false;
            pos = cachedI32[metaBase]; bareB = cachedI32[metaBase + 1]; gotNew = true;
          } else {
            const kEnd = skipJsonString(rawBuf, pos, rawLen); if (kEnd < 0) return false;
            for (let q = pos + 1; q < kEnd - 1; q++) if (rawBuf[q] === 92) return false;
            pos = skipWs(rawBuf, kEnd, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return false;
            pos = skipJsonValue(rawBuf, pos + 1, rawLen); if (pos < 0) return false;
          }
          pos = skipWs(rawBuf, pos, rawLen);
          if (pos < rawLen && rawBuf[pos] === 44) { pos = skipWs(rawBuf, pos + 1, rawLen); continue; }
          if (pos < rawLen && rawBuf[pos] === 125) break;
          return false;
        }
        if (pos >= rawLen || rawBuf[pos] !== 125) return false;
        pos++;
      } else {
        const kEnd = skipJsonString(rawBuf, pos, rawLen); if (kEnd < 0) return false;
        for (let q = pos + 1; q < kEnd - 1; q++) if (rawBuf[q] === 92) return false;
        pos = skipWs(rawBuf, kEnd, rawLen); if (pos >= rawLen || rawBuf[pos] !== 58) return false;
        pos = skipJsonValue(rawBuf, pos + 1, rawLen); if (pos < 0) return false;
      }
      pos = skipWs(rawBuf, pos, rawLen);
      if (pos < rawLen && rawBuf[pos] === 44) { pos = skipWs(rawBuf, pos + 1, rawLen); continue; }
      if (pos < rawLen && rawBuf[pos] === 125) break;
      return false;
    }

    if (pos >= rawLen || rawBuf[pos] !== 125 || !gotOld || !gotNew) return false;
    pos++;

    cachedI32[cb + 6] = maxId;
    const outLen = wasm.trimSolveAndFormat(pCtx, n, m, pOutArr + 1, outArrCap - 2, 1, bareA ? n - 1 : -1, bareB ? m - 1 : -1);
    if (outLen >= 0) {
      cachedU8[pOutArr] = caseIdx === 0 ? 91 : 44;
      outCursor = 1 + outLen;
    } else {
      const fb = require('./fallback.cjs');
      const prefix = cachedI32[cb + 7], suffix = cachedI32[cb + 8];
      const res = fb.solveInternedAndFormatWasm(
        wasm, pCtx, pRaw, pStartsA, n, pRaw, pStartsB, m, prefix, suffix, n - prefix - suffix, m - prefix - suffix, maxId,
        pAIds + (prefix << 1), pBIds + (prefix << 1), pIdMeta,
        workBase0, true, bareA ? n - 1 : -1, bareB ? m - 1 : -1,
        pOutArr + 1, outArrCap - 2, fixedChBase, fixedHunkBounds,
      );
      rawBuf = cachedU8.subarray(pRaw, pRaw + rawLen);
      if (res === null) return false;
      if (res.usedDirect) { cachedU8[pOutArr] = caseIdx === 0 ? 91 : 44; outCursor = 1 + res.outLen; }
      else {
        const lead = new Uint8Array([caseIdx === 0 ? 91 : 44]);
        if (!writeAllSync(outFd, lead, 0, 1) || !writeAllSync(outFd, cachedU8, res.pOut, res.outLen)) return false;
        outCursor = 0;
      }
    }

    caseIdx++;
    pos = skipWs(rawBuf, pos, rawLen);
    if (pos >= rawLen && fileOffset < totalFileSize) { pos = slideAndTopUp(pos); pos = skipWs(rawBuf, pos, rawLen); }
    if (pos < rawLen && rawBuf[pos] === 44) {
      if (outCursor > 0 && !flushOut()) return false;
      pos = skipWs(rawBuf, pos + 1, rawLen); continue;
    }
    if (pos < rawLen && rawBuf[pos] === 93) {
      pos = skipWs(rawBuf, pos + 1, rawLen);
      if (pos !== rawLen || fileOffset < totalFileSize) return false;
      if (outCursor >= outArrCap && !flushOut()) return false;
      cachedU8[pOutArr + outCursor++] = 93;
      return flushOut();
    }
    return false;
  }
  return false;
}

function runCasesJsonFileToFile(casesPath, outPath) {
  const inFd = openSync(casesPath, 'r');
  let outFd = -1;
  try {
    const totalSize = fstatSync(inFd).size, pRaw = 384;
    const rawCap = Math.min(totalSize, 2621440);
    const wasm = ensureWasmMem(Math.max(pRaw + rawCap + 64, INIT_PAGES * 65536));
    let got = 0;
    while (got < rawCap) { const n = readSync(inFd, cachedU8, pRaw + got, rawCap - got, got); if (n <= 0) break; got += n; }
    if (got !== rawCap) return false;
    outFd = openSync(outPath, 'w');
    if (runCasesJsonStream(wasm, pRaw, rawCap, got, inFd, got, totalSize, outFd, 33000)) return true;
    closeSync(outFd); outFd = -1;
    const fullWasm = ensureWasmMem(pRaw + totalSize + 64);
    let fg = 0;
    while (fg < totalSize) { const n = readSync(inFd, cachedU8, pRaw + fg, totalSize - fg, fg); if (n <= 0) break; fg += n; }
    if (fg !== totalSize) return false;
    const fullRes = require('./fallback.cjs').runCasesJsonCoreJs(fullWasm, pRaw, totalSize, totalSize, 65530);
    if (fullRes !== null) { outFd = openSync(outPath, 'w'); return writeAllSync(outFd, fullRes, 0, fullRes.length); }
    return false;
  } finally {
    closeSync(inFd);
    if (outFd >= 0) closeSync(outFd);
  }
}

module.exports = {
  INIT_PAGES, buildWasmBinary, getWasmCore, ensureWasmMem, getViews,
  align8, packCtxLayout, runCasesJsonFileToFile,
};

if (require.main && require.main.filename.endsWith('main.ts')) {
  const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const casesPath = `${INPUT_DIR}/cases.json`, outPath = `${OUTPUT_DIR}/answers.json`;
  if (!runCasesJsonFileToFile(casesPath, outPath)) {
    const { readFileSync, writeFileSync } = require('node:fs');
    const { run } = require('./fallback.cjs');
    const cases = JSON.parse(readFileSync(casesPath, 'utf8'));
    const answers = new Array(cases.length);
    for (let i = 0; i < cases.length; i++) answers[i] = run(cases[i].input);
    writeFileSync(outPath, JSON.stringify(answers));
  }
}
