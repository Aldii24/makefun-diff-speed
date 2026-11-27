// High-speed exact drop-in implementation of makefun-diff 1.0.0.
// Uses reusable flat typed-array buffers (zero GC pressure), O(1) sampled line hashing
// with run-skipping hint acceleration, packed bitmask flags, two-level certified
// slack-based exact decomposition via crossing LIS pairs and disjoint guarded gap
// lower bounds, with exact pruned forward Myers fallback.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

// Bitmask flags per interned line ID
const F_UNIQ = 1;
const F_IN_LIS = 2;
const F_PAIRED = 4;
const F_WIDE_NL = 8;

// Lazily-grown reusable module-level scratch buffers
let scratchStartsA = new Int32Array(4096);
let scratchEndsA = new Int32Array(4096);
let scratchStartsB = new Int32Array(4096);
let scratchEndsB = new Int32Array(4096);

let scratchHtId = new Int32Array(4096);
let scratchHtHash = new Int32Array(4096);
let scratchIdStart = new Int32Array(4096);
let scratchIdEnd = new Int32Array(4096);
let scratchAIds = new Int32Array(4096);
let scratchBIds = new Int32Array(4096);
let scratchCntA = new Int32Array(4096);
let scratchCntB = new Int32Array(4096);
let scratchFirstPosA = new Int32Array(4096);

let scratchPosB = new Int32Array(4096);
let scratchFlags = new Uint8Array(4096);
let scratchTailsVal = new Int32Array(4096);
let scratchTailsIdx = new Int32Array(4096);
let scratchMatchA = new Int32Array(4096);
let scratchMatchB = new Int32Array(4096);
let scratchPrevMatch = new Int32Array(4096);
let scratchAncA = new Int32Array(4096);
let scratchAncB = new Int32Array(4096);
let scratchLisUsed = new Uint8Array(4096);

// Flat gap arrays (zero per-gap JS object allocation)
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

// Flat change-run arrays (zero per-change JS object allocation)
let chO = new Int32Array(2048);
let chP = new Int32Array(2048);
let chDels = new Int32Array(2048);
let chIns = new Int32Array(2048);
let chLen = 0;

let scratchV = new Int32Array(2048);
let scratchChunkVP = new Int32Array(1024);
let scratchChunkVC = new Int32Array(1024);
let scratchChunkTrace = new Int32Array(16384);
let scratchChunkOff = new Int32Array(512);
let scratchOpKind = new Uint8Array(512);
let scratchOpX = new Int32Array(512);
let scratchOpY = new Int32Array(512);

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

function pushChange(o, p, dels, ins) {
  if (chLen > 0) {
    const last = chLen - 1;
    if (chO[last] + chDels[last] === o && chP[last] + chIns[last] === p) {
      chDels[last] += dels;
      chIns[last] += ins;
      return;
    }
  }
  if (chLen === chO.length) {
    const cap = chO.length << 1;
    const grow = (old) => {
      const n = new Int32Array(cap);
      n.set(old);
      return n;
    };
    chO = grow(chO);
    chP = grow(chP);
    chDels = grow(chDels);
    chIns = grow(chIns);
  }
  chO[chLen] = o;
  chP[chLen] = p;
  chDels[chLen] = dels;
  chIns[chLen] = ins;
  chLen++;
}

function scanLines(text, isA) {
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
      ns.set(starts);
      ne.set(ends);
      starts = ns;
      ends = ne;
    }
    starts[count] = pos;
    ends[count] = end;
    count++;
    pos = end;
  }
  if (isA) {
    scratchStartsA = starts;
    scratchEndsA = ends;
  } else {
    scratchStartsB = starts;
    scratchEndsB = ends;
  }
  return { starts, ends, count };
}

function linesEqual(aText, aStart, aEnd, bText, bStart, bEnd) {
  const len = aEnd - aStart;
  if (len !== bEnd - bStart) return false;
  if (len === 0) return true;
  if (aText.charCodeAt(aStart) !== bText.charCodeAt(bStart)) return false;
  if (len === 1) return true;
  if (aText.charCodeAt(aEnd - 1) !== bText.charCodeAt(bEnd - 1)) return false;
  if (len === 2) return true;
  return aText.slice(aStart, aEnd) === bText.slice(bStart, bEnd);
}

function hashSlice(text, start, end) {
  const len = end - start;
  let h = (2166136261 ^ len) | 0;
  if (len >= 4) {
    const mid = start + (len >> 1);
    const w0 =
      (text.charCodeAt(start) |
        (text.charCodeAt(start + 1) << 8) |
        (text.charCodeAt(start + 2) << 16) |
        (text.charCodeAt(start + 3) << 24)) |
      0;
    const w1 =
      (text.charCodeAt(mid - 1) |
        (text.charCodeAt(mid) << 8) |
        (text.charCodeAt(end - 2) << 16) |
        (text.charCodeAt(end - 1) << 24)) |
      0;
    h = Math.imul(h ^ w0, 0x85ebca6b);
    h = Math.imul(h ^ w1, 0xc2b2ae35);
    if (len >= 12) {
      const q1 = start + (len >> 2);
      const q3 = start + ((len * 3) >> 2);
      const w2 =
        (text.charCodeAt(q1) |
          (text.charCodeAt(q1 + 1) << 8) |
          (text.charCodeAt(q3) << 16) |
          (text.charCodeAt(q3 + 1) << 24)) |
        0;
      h = Math.imul(h ^ w2, 0x85ebca6b);
    }
  } else {
    for (let i = start; i < end; i++) {
      h = Math.imul(h ^ text.charCodeAt(i), 16777619);
    }
  }
  h ^= h >>> 16;
  h = Math.imul(h, 0x85ebca6b);
  h ^= h >>> 13;
  return h | 0;
}

/**
 * Hint-accelerated zero-substring line interning using reusable open-addressing tables.
 */
function internLines(oldText, aStarts, aEnds, newText, bStarts, bEnds, prefix, midN, midM) {
  let htSize = 64;
  const minSize = (midN << 1) + 16;
  while (htSize < minSize) htSize <<= 1;
  const mask = htSize - 1;

  scratchHtId = ensureI32(scratchHtId, htSize);
  scratchHtHash = ensureI32(scratchHtHash, htSize);
  scratchHtId.fill(0, 0, htSize);

  const htId = scratchHtId;
  const htHash = scratchHtHash;

  scratchIdStart = ensureI32(scratchIdStart, midN + 2);
  scratchIdEnd = ensureI32(scratchIdEnd, midN + 2);
  scratchAIds = ensureI32(scratchAIds, midN);
  scratchBIds = ensureI32(scratchBIds, midM);
  scratchCntA = ensureI32(scratchCntA, midN + 2);
  scratchFirstPosA = ensureI32(scratchFirstPosA, midN + 2);

  const idStart = scratchIdStart;
  const idEnd = scratchIdEnd;
  const aIds = scratchAIds;
  const bIds = scratchBIds;
  const cntA = scratchCntA;
  const firstPosA = scratchFirstPosA;

  let nextId = 1;
  for (let i = 0; i < midN; i++) {
    const idx = prefix + i;
    const s = aStarts[idx];
    const e = aEnds[idx];
    const len = e - s;
    const h = hashSlice(oldText, s, e);
    let slot = h & mask;
    let id = 0;
    while (true) {
      const cand = htId[slot];
      if (cand === 0) {
        id = nextId++;
        htId[slot] = id;
        htHash[slot] = h;
        idStart[id] = s;
        idEnd[id] = e;
        cntA[id] = 0;
        firstPosA[id] = i;
        break;
      }
      if (htHash[slot] === h) {
        const cs = idStart[cand];
        if (idEnd[cand] - cs === len && linesEqual(oldText, s, e, oldText, cs, idEnd[cand])) {
          id = cand;
          break;
        }
      }
      slot = (slot + 1) & mask;
    }
    aIds[i] = id;
    cntA[id]++;
  }

  scratchCntB = ensureI32(scratchCntB, nextId + 1);
  const cntB = scratchCntB;
  cntB.fill(0, 0, nextId + 1);

  let hintA = 0;
  for (let j = 0; j < midM; j++) {
    const idx = prefix + j;
    const s = bStarts[idx];
    const e = bEnds[idx];
    const len = e - s;

    // Fast run-matching path against predicted position hintA in oldText
    if (hintA < midN) {
      const aIdx = prefix + hintA;
      const as = aStarts[aIdx];
      const ae = aEnds[aIdx];
      if (ae - as === len && linesEqual(newText, s, e, oldText, as, ae)) {
        const id = aIds[hintA];
        bIds[j] = id;
        cntB[id]++;
        hintA++;
        // Tight run loop for consecutive unchanged lines
        while (j + 1 < midM && hintA < midN) {
          const nj = j + 1;
          const ns = bStarts[prefix + nj];
          const ne = bEnds[prefix + nj];
          const nas = aStarts[prefix + hintA];
          const nae = aEnds[prefix + hintA];
          if (nae - nas !== ne - ns || !linesEqual(newText, ns, ne, oldText, nas, nae)) break;
          const nid = aIds[hintA];
          bIds[nj] = nid;
          cntB[nid]++;
          j = nj;
          hintA++;
        }
        continue;
      }
      if (hintA + 1 < midN) {
        const aIdx1 = prefix + hintA + 1;
        const as1 = aStarts[aIdx1];
        const ae1 = aEnds[aIdx1];
        if (ae1 - as1 === len && linesEqual(newText, s, e, oldText, as1, ae1)) {
          const id = aIds[hintA + 1];
          bIds[j] = id;
          cntB[id]++;
          hintA += 2;
          continue;
        }
      }
    }

    const h = hashSlice(newText, s, e);
    let slot = h & mask;
    let id = -2;
    while (true) {
      const cand = htId[slot];
      if (cand === 0) break;
      if (htHash[slot] === h) {
        const cs = idStart[cand];
        if (idEnd[cand] - cs === len && linesEqual(newText, s, e, oldText, cs, idEnd[cand])) {
          id = cand;
          break;
        }
      }
      slot = (slot + 1) & mask;
    }
    bIds[j] = id;
    if (id > 0) {
      cntB[id]++;
      if (cntA[id] === 1) {
        hintA = firstPosA[id] + 1;
      } else {
        hintA++;
      }
    }
  }

  for (let i = 0; i < midN; i++) {
    if (cntB[aIds[i]] === 0) aIds[i] = -1;
  }

  return { aIds, bIds, cntA, cntB, maxId: nextId };
}

function smallEditDist(aIds, bIds, x0, x1, y0, y1) {
  while (x0 < x1 && y0 < y1 && aIds[x0] === bIds[y0]) {
    x0++;
    y0++;
  }
  while (x1 > x0 && y1 > y0 && aIds[x1 - 1] === bIds[y1 - 1]) {
    x1--;
    y1--;
  }
  const gn = x1 - x0;
  const gm = y1 - y0;
  if (gn === 0) return gm;
  if (gm === 0) return gn;
  if (gn === 1) {
    const v = aIds[x0];
    if (v >= 0) {
      for (let j = y0; j < y1; j++) {
        if (bIds[j] === v) return gm - 1;
      }
    }
    return gm + 1;
  }
  if (gm === 1) {
    const v = bIds[y0];
    if (v >= 0) {
      for (let i = x0; i < x1; i++) {
        if (aIds[i] === v) return gn - 1;
      }
    }
    return gn + 1;
  }

  const gMax = gn + gm;
  const need = 2 * gMax + 3;
  if (scratchV.length < need) scratchV = new Int32Array(need << 1);
  const V = scratchV;
  const off = gMax + 1;

  let x = 0;
  while (x < gn && x < gm && aIds[x0 + x] === bIds[y0 + x]) x++;
  V[off] = x;
  if (x >= gn && x >= gm) return 0;

  for (let d = 1; d <= gMax; d++) {
    for (let k = -d; k <= d; k += 2) {
      let px;
      if (k === -d || (k !== d && V[off + k - 1] < V[off + k + 1])) {
        px = V[off + k + 1];
      } else {
        px = V[off + k - 1] + 1;
      }
      let py = px - k;
      while (px < gn && py < gm && aIds[x0 + px] === bIds[y0 + py]) {
        px++;
        py++;
      }
      V[off + k] = px;
      if (px >= gn && py >= gm) return d;
    }
  }
  return gMax;
}

/**
 * Exact forward Myers with makefun-diff's deletion-over-insertion tie-breaking
 * on a subrange A[baseA .. baseA + n) vs B[baseB .. baseB + m).
 */
function myersExactChunk(aIds, bIds, baseA, n, baseB, m) {
  let pre = 0;
  while (pre < n && pre < m && aIds[baseA + pre] === bIds[baseB + pre]) pre++;
  baseA += pre;
  baseB += pre;
  n -= pre;
  m -= pre;

  if (n === 0 && m === 0) return;
  if (n === 0) {
    pushChange(baseA, baseB, 0, m);
    return;
  }
  if (m === 0) {
    pushChange(baseA, baseB, n, 0);
    return;
  }
  if (n === 1) {
    const v = aIds[baseA];
    if (v >= 0) {
      for (let j = 1; j < m; j++) {
        if (bIds[baseB + j] === v) {
          pushChange(baseA, baseB, 0, j);
          if (j + 1 < m) pushChange(baseA + 1, baseB + j + 1, 0, m - j - 1);
          return;
        }
      }
    }
    pushChange(baseA, baseB, 1, m);
    return;
  }
  if (m === 1) {
    const v = bIds[baseB];
    if (v >= 0) {
      for (let i = 1; i < n; i++) {
        if (aIds[baseA + i] === v) {
          pushChange(baseA, baseB, i, 0);
          if (i + 1 < n) pushChange(baseA + i + 1, baseB + 1, n - i - 1, 0);
          return;
        }
      }
    }
    pushChange(baseA, baseB, n, 1);
    return;
  }

  const maxEdit = n + m;
  const offset = maxEdit + 1;
  const size = 2 * maxEdit + 3;
  if (scratchChunkVP.length < size) {
    scratchChunkVP = new Int32Array(size << 1);
    scratchChunkVC = new Int32Array(size << 1);
  }
  if (scratchChunkOff.length < maxEdit + 2) {
    scratchChunkOff = new Int32Array((maxEdit + 2) << 1);
  }
  let vp = scratchChunkVP;
  let vc = scratchChunkVC;
  const traceOff = scratchChunkOff;

  vp[offset] = 0;
  traceOff[0] = 0;
  scratchChunkTrace[0] = 0;
  let traceLen = 1;
  let finalD = -1;

  for (let d = 1; d <= maxEdit; d++) {
    const slots = d + 1;
    if (traceLen + slots > scratchChunkTrace.length) {
      let ncap = scratchChunkTrace.length;
      while (traceLen + slots > ncap) ncap <<= 1;
      const nb = new Int32Array(ncap);
      nb.set(scratchChunkTrace.subarray(0, traceLen));
      scratchChunkTrace = nb;
    }
    const traceBuf = scratchChunkTrace;
    traceOff[d] = traceLen;

    for (let k = -d; k <= d; k += 2) {
      const idx = offset + k;
      const remX = k > -d ? vp[idx - 1] : -1;
      const addX = k < d ? vp[idx + 1] : -1;

      const canRemove = remX >= 0 && remX < n;
      const canAdd = addX >= 0 && addX - k - 1 < m;

      if (!canRemove && !canAdd) {
        vc[idx] = -1;
        traceBuf[traceLen++] = -1;
        continue;
      }

      const byDel = canRemove ? remX + 1 : -1;
      const byIns = canAdd ? addX : -1;
      let x = byDel >= byIns ? byDel : byIns;
      let y = x - k;

      while (x < n && y < m && aIds[baseA + x] === bIds[baseB + y]) {
        x++;
        y++;
      }

      vc[idx] = x;
      traceBuf[traceLen++] = x;

      if (x >= n && y >= m) {
        finalD = d;
        break;
      }
    }
    if (finalD !== -1) break;

    const tmp = vp;
    vp = vc;
    vc = tmp;
  }

  scratchOpKind = ensureU8(scratchOpKind, finalD);
  scratchOpX = ensureI32(scratchOpX, finalD);
  scratchOpY = ensureI32(scratchOpY, finalD);
  const opKind = scratchOpKind;
  const opX = scratchOpX;
  const opY = scratchOpY;
  const traceBuf = scratchChunkTrace;

  let k = n - m;
  for (let d = finalD; d >= 1; d--) {
    const pOff = traceOff[d - 1];
    const kDel = k - 1;
    const kIns = k + 1;
    const remX = kDel >= -(d - 1) && kDel <= d - 1 ? traceBuf[pOff + ((kDel + d - 1) >> 1)] : -1;
    const addX = kIns >= -(d - 1) && kIns <= d - 1 ? traceBuf[pOff + ((kIns + d - 1) >> 1)] : -1;

    const canRemove = remX >= 0 && remX < n;
    const canAdd = addX >= 0 && addX - k - 1 < m;
    const byDel = canRemove ? remX + 1 : -1;
    const byIns = canAdd ? addX : -1;

    if (byDel >= byIns) {
      opKind[d - 1] = 0;
      opX[d - 1] = baseA + remX;
      opY[d - 1] = baseB + remX - kDel;
      k = kDel;
    } else {
      opKind[d - 1] = 1;
      opX[d - 1] = baseA + addX;
      opY[d - 1] = baseB + addX - kIns;
      k = kIns;
    }
  }

  for (let i = 0; i < finalD; i++) {
    const kind = opKind[i];
    pushChange(opX[i], opY[i], kind === 0 ? 1 : 0, kind === 1 ? 1 : 0);
  }
}

/**
 * Exact forward Myers fallback with admissible lower-bound pruning (d + h(x, y) <= U).
 * Appends directly into flat change arrays chO/chP/chDels/chIns offset by baseA/baseB.
 */
function myersExactPrunedFallback(aIds, baseA, n, bIds, baseB, m, upperBound) {
  if (n === 0 && m === 0) return;
  if (n === 0) {
    pushChange(baseA, baseB, 0, m);
    return;
  }
  if (m === 0) {
    pushChange(baseA, baseB, n, 0);
    return;
  }

  const unmA = new Int32Array(n + 1);
  for (let i = n - 1, acc = 0; i >= 0; i--) {
    if (aIds[baseA + i] < 0) acc++;
    unmA[i] = acc;
  }
  const unmB = new Int32Array(m + 1);
  for (let j = m - 1, acc = 0; j >= 0; j--) {
    if (bIds[baseB + j] < 0) acc++;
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
  while (x0 < n && x0 < m && aIds[baseA + x0] === bIds[baseB + x0]) x0++;
  if (x0 >= n && x0 >= m) return;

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
      if (!canRemove && !canAdd) {
        VCurr[idx] = -1;
        continue;
      }

      const byDel = canRemove ? remX + 1 : -1;
      const byIns = canAdd ? addX : -1;
      let x = byDel >= byIns ? byDel : byIns;
      let y = x - k;

      while (x < n && y < m && aIds[baseA + x] === bIds[baseB + y]) {
        x++;
        y++;
      }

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
      if (d + h > upperBound) {
        VCurr[idx] = -1;
        continue;
      }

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
    for (let k = nextLo; k <= nextHi; k += 2) {
      traceBuf[traceLen++] = VCurr[offset + k];
    }

    for (let k = prevKLo; k <= prevKHi; k += 2) VPrev[offset + k] = -1;
    const tmp = VPrev;
    VPrev = VCurr;
    VCurr = tmp;
    prevKLo = nextLo;
    prevKHi = nextHi;

    if (finalD !== -1) break;
  }

  if (finalD === -1) {
    throw new Error('makefun-diff: pruned search did not reach end');
  }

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
      opKind[d - 1] = 0;
      opX[d - 1] = baseA + remX;
      opY[d - 1] = baseB + remX - kDel;
      k = kDel;
    } else {
      opKind[d - 1] = 1;
      opX[d - 1] = baseA + addX;
      opY[d - 1] = baseB + addX - kIns;
      k = kIns;
    }
  }

  for (let i = 0; i < finalD; i++) {
    const kind = opKind[i];
    pushChange(opX[i], opY[i], kind === 0 ? 1 : 0, kind === 1 ? 1 : 0);
  }
}

function solveLeafChunk(aIds, bIds, startA, endA, startB, endB) {
  const cn = endA - startA;
  const cm = endB - startB;
  if (cn <= 0 && cm <= 0) return;
  if (cn + cm > 8000) {
    myersExactPrunedFallback(aIds, startA, cn, bIds, startB, cm, cn + cm);
  } else {
    myersExactChunk(aIds, bIds, startA, cn, startB, cm);
  }
}

/**
 * Certified two-level exact decomposition solver. Populates chO/chP/chDels/chIns/chLen.
 */
function solveMiddleExact(aIds, n, bIds, m, cntA, cntB, maxId) {
  if (n + m <= 128) {
    myersExactChunk(aIds, bIds, 0, n, 0, m);
    return;
  }

  // 1. Identify 1-to-1 unique lines using packed bitmask `flags`
  scratchPosB = ensureI32(scratchPosB, maxId + 1);
  scratchFlags = ensureU8(scratchFlags, maxId + 1);
  const posB = scratchPosB;
  const flags = scratchFlags;
  flags.fill(0, 0, maxId + 1);

  for (let j = 0; j < m; j++) {
    const id = bIds[j];
    if (id > 0 && cntA[id] === 1 && cntB[id] === 1) {
      posB[id] = j + 1;
      flags[id] = F_UNIQ;
    }
  }

  // 2. Patience LIS over unique lines in A
  const minNM = n < m ? n : m;
  scratchTailsVal = ensureI32(scratchTailsVal, minNM + 1);
  scratchTailsIdx = ensureI32(scratchTailsIdx, minNM + 1);
  scratchMatchA = ensureI32(scratchMatchA, minNM);
  scratchMatchB = ensureI32(scratchMatchB, minNM);
  scratchPrevMatch = ensureI32(scratchPrevMatch, minNM);
  const tailsVal = scratchTailsVal;
  const tailsIdx = scratchTailsIdx;
  const matchA = scratchMatchA;
  const matchB = scratchMatchB;
  const prevMatch = scratchPrevMatch;

  let mc = 0;
  let lis = 0;
  for (let i = 0; i < n; i++) {
    const id = aIds[i];
    if (id <= 0 || (flags[id] & F_UNIQ) === 0) continue;
    const jb = posB[id] - 1;
    let lo;
    if (lis === 0 || tailsVal[lis - 1] < jb) {
      lo = lis;
    } else {
      lo = 0;
      let hi = lis;
      while (lo < hi) {
        const mid = (lo + hi) >>> 1;
        if (tailsVal[mid] < jb) lo = mid + 1;
        else hi = mid;
      }
    }
    matchA[mc] = i;
    matchB[mc] = jb;
    prevMatch[mc] = lo > 0 ? tailsIdx[lo - 1] : -1;
    tailsVal[lo] = jb;
    tailsIdx[lo] = mc;
    if (lo === lis) lis++;
    mc++;
  }

  if (lis < 4) {
    myersExactPrunedFallback(aIds, 0, n, bIds, 0, m, n + m);
    return;
  }

  // Reconstruct LIS arrays: 1-based indices 1..lis
  scratchAncA = ensureI32(scratchAncA, lis + 2);
  scratchAncB = ensureI32(scratchAncB, lis + 2);
  const ancA = scratchAncA;
  const ancB = scratchAncB;

  let cur = tailsIdx[lis - 1];
  for (let idx = lis; idx >= 1; idx--) {
    const ai = matchA[cur];
    const bi = matchB[cur];
    ancA[idx] = ai;
    ancB[idx] = bi;
    flags[aIds[ai]] |= F_IN_LIS;
    cur = prevMatch[cur];
  }
  ancA[0] = -1;
  ancB[0] = -1;
  ancA[lis + 1] = n;
  ancB[lis + 1] = m;

  // 3. Pair tight non-LIS 1-to-1 unique lines (span <= 2) first
  scratchLisUsed = ensureU8(scratchLisUsed, lis + 2);
  const lisUsed = scratchLisUsed;
  lisUsed.fill(0, 0, lis + 2);

  const nonLisCount = mc - lis;
  const wideNlId = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
  const wideNlLo = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
  const wideNlHi = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
  let wideNlLen = 0;

  if (nonLisCount > 0) {
    let idxA = 0;
    for (let i = 0; i < n; i++) {
      const id = aIds[i];
      if (id <= 0 || (flags[id] & (F_UNIQ | F_IN_LIS)) !== F_UNIQ) continue;
      while (idxA < lis && ancA[idxA + 1] < i) idxA++;
      const jb = posB[id] - 1;
      let lo = 0;
      let hi = lis;
      while (lo < hi) {
        const mid = (lo + hi + 1) >>> 1;
        if (ancB[mid] < jb) lo = mid;
        else hi = mid - 1;
      }
      const idxB = lo;
      const cLo = idxA < idxB ? idxA + 1 : idxB + 1;
      const cHi = idxA < idxB ? idxB : idxA;
      if (cLo <= cHi) {
        if (cHi - cLo <= 2) {
          for (let r = cLo; r <= cHi; r++) {
            if (lisUsed[r] === 0) {
              lisUsed[r] = 2;
              flags[id] |= F_PAIRED;
              break;
            }
          }
        } else {
          wideNlId[wideNlLen] = id;
          wideNlLo[wideNlLen] = cLo;
          wideNlHi[wideNlLen] = cHi;
          wideNlLen++;
          flags[id] |= F_WIDE_NL;
        }
      }
    }
  }

  // 4. Collect non-empty gaps into flat typed arrays
  let G = 0;
  for (let g = 0; g <= lis; g++) {
    let x0 = g === 0 ? 0 : ancA[g] + 1;
    let y0 = g === 0 ? 0 : ancB[g] + 1;
    let x1 = ancA[g + 1];
    let y1 = ancB[g + 1];
    while (x0 < x1 && y0 < y1 && aIds[x0] === bIds[y0]) {
      x0++;
      y0++;
    }
    while (x1 > x0 && y1 > y0 && aIds[x1 - 1] === bIds[y1 - 1]) {
      x1--;
      y1--;
    }
    if (x0 === x1 && y0 === y1) continue;
    const gn = x1 - x0;
    const gm = y1 - y0;
    if (gn + gm > 400) {
      myersExactPrunedFallback(aIds, 0, n, bIds, 0, m, n + m);
      return;
    }
    const c = smallEditDist(aIds, bIds, x0, x1, y0, y1);
    let u = 0;
    let potBase = 0;
    for (let i = x0; i < x1; i++) {
      const id = aIds[i];
      if (id < 0) {
        u++;
        potBase++;
      } else if ((flags[id] & (F_PAIRED | F_WIDE_NL)) !== 0) {
        potBase++;
      }
    }
    for (let j = y0; j < y1; j++) {
      const id = bIds[j];
      if (id < 0) {
        u++;
        potBase++;
      } else if ((flags[id] & (F_PAIRED | F_WIDE_NL)) !== 0) {
        potBase++;
      }
    }
    if (G === gX0.length) growGaps(G + 1);
    gX0[G] = x0;
    gY0[G] = y0;
    gX1[G] = x1;
    gY1[G] = y1;
    gC[G] = c;
    gU[G] = u;
    gPot[G] = potBase;
    gLAnc[G] = g;
    gRAnc[G] = g + 1;
    G++;
  }

  if (G === 0) return;

  // 5. Merge tiny adjacent under-guarded gaps in-place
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
            const st = lisUsed[r];
            if (st === 0) freeU++;
            else if (st === 2) {
              hasPartner = true;
              break;
            }
          }
          if (!hasPartner && freeU < needPrev + needCur) {
            const mc2 = smallEditDist(aIds, bIds, gX0[p], gX1[i], gY0[p], gY1[i]);
            for (let r = rStart; r <= rEnd; r++) lisUsed[r] = 3;
            gX1[p] = gX1[i];
            gY1[p] = gY1[i];
            gRAnc[p] = gRAnc[i];
            gC[p] = mc2;
            let u = 0;
            let potBase = 0;
            for (let x = gX0[p]; x < gX1[p]; x++) {
              const id = aIds[x];
              if (id < 0) {
                u++;
                potBase++;
              } else if ((flags[id] & (F_PAIRED | F_WIDE_NL)) !== 0) {
                potBase++;
              }
            }
            for (let y = gY0[p]; y < gY1[p]; y++) {
              const id = bIds[y];
              if (id < 0) {
                u++;
                potBase++;
              } else if ((flags[id] & (F_PAIRED | F_WIDE_NL)) !== 0) {
                potBase++;
              }
            }
            gU[p] = u;
            gPot[p] = potBase;
            merged = true;
            continue;
          }
        }
      }
      if (outG !== i) {
        gX0[outG] = gX0[i];
        gY0[outG] = gY0[i];
        gX1[outG] = gX1[i];
        gY1[outG] = gY1[i];
        gC[outG] = gC[i];
        gU[outG] = gU[i];
        gPot[outG] = gPot[i];
        gLAnc[outG] = gLAnc[i];
        gRAnc[outG] = gRAnc[i];
      }
      outG++;
    }
    G = outG;
  }

  let U = 0;
  for (let t = 0; t < G; t++) U += gC[t];

  // 6. Reserve disjoint guard LIS anchors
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
        if (lisUsed[r] === 0) {
          lisUsed[r] = 1;
          taken++;
        }
      }
      takeL[t] = taken;
    }

    if (t < G - 1) {
      const rightEnd = gLAnc[t + 1];
      const nextNeed = gC[t + 1] > gPot[t + 1] ? ((gC[t + 1] - gPot[t + 1] + 1) >> 1) : 0;
      let avail = 0;
      for (let r = gRAnc[t]; r <= rightEnd; r++) {
        if (lisUsed[r] === 0) avail++;
      }
      let maxTake = need;
      if (avail < need + nextNeed && nextNeed > 0) {
        maxTake = Math.min(need, Math.floor((avail * need) / (need + nextNeed)));
      }
      let taken = 0;
      for (let r = gRAnc[t]; r <= rightEnd && taken < maxTake; r++) {
        if (lisUsed[r] === 0) {
          lisUsed[r] = 1;
          taken++;
        }
      }
      takeR[t] = taken;
    }
  }

  // 7. Pair wide non-LIS unique lines with remaining free crossing LIS anchors
  if (wideNlLen > 0) {
    const nextFree = new Int32Array(lis + 2);
    let nxt = lis + 1;
    nextFree[lis + 1] = lis + 1;
    for (let r = lis; r >= 1; r--) {
      if (lisUsed[r] === 0) nxt = r;
      nextFree[r] = nxt;
    }
    const findFree = (r) => {
      let x = r;
      while (x <= lis && lisUsed[x] !== 0) x = nextFree[x];
      let c = r;
      while (c < x) {
        const tmp = nextFree[c];
        nextFree[c] = x;
        c = tmp;
      }
      return x;
    };
    for (let p = 0; p < wideNlLen; p++) {
      const cLo = wideNlLo[p];
      const cHi = wideNlHi[p];
      const mid = (cLo + cHi) >>> 1;
      let r = findFree(mid);
      if (r > cHi) r = findFree(cLo);
      if (r <= cHi) {
        lisUsed[r] = 2;
        nextFree[r] = r + 1;
        flags[wideNlId[p]] |= F_PAIRED;
      }
    }
  }

  // 8. Verify exact per-gap lower bound gW[t] and global totalLB
  let totalLB = 0;
  for (let t = 0; t < G; t++) {
    let actualBase = gU[t];
    if (gPot[t] > actualBase) {
      const x0 = gX0[t];
      const x1 = gX1[t];
      for (let i = x0; i < x1; i++) {
        const id = aIds[i];
        if (id > 0 && (flags[id] & F_PAIRED) !== 0) actualBase++;
      }
      const y0 = gY0[t];
      const y1 = gY1[t];
      for (let j = y0; j < y1; j++) {
        const id = bIds[j];
        if (id > 0 && (flags[id] & F_PAIRED) !== 0) actualBase++;
      }
    }
    if (actualBase < gPot[t]) {
      const need = gC[t] > actualBase ? ((gC[t] - actualBase + 1) >> 1) : 0;
      if (t > 0 && takeL[t] < need) {
        const leftStart = gRAnc[t - 1];
        for (let r = gLAnc[t]; r >= leftStart && takeL[t] < need; r--) {
          if (lisUsed[r] === 0) {
            lisUsed[r] = 1;
            takeL[t]++;
          }
        }
      }
      if (t < G - 1 && takeR[t] < need) {
        const rightEnd = gLAnc[t + 1];
        for (let r = gRAnc[t]; r <= rightEnd && takeR[t] < need; r++) {
          if (lisUsed[r] === 0) {
            lisUsed[r] = 1;
            takeR[t]++;
          }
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

  // Level-1 proven mandatory split points
  const splitA = [];
  const splitB = [];
  const splitGapIdx = [];
  if (minFreeForSplit <= lis) {
    for (let t = 0; t < G - 1; t++) {
      const runStart = gRAnc[t];
      const runEnd = gLAnc[t + 1];
      if (runEnd - runStart + 1 < minFreeForSplit) continue;
      let freeCount = 0;
      for (let r = runStart; r <= runEnd; r++) {
        if (lisUsed[r] === 0) freeCount++;
      }
      if (freeCount >= minFreeForSplit) {
        const target = freeCount >> 1;
        let seen = 0;
        for (let r = runStart; r <= runEnd; r++) {
          if (lisUsed[r] === 0) {
            if (seen === target) {
              splitA.push(ancA[r]);
              splitB.push(ancB[r]);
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
    myersExactPrunedFallback(aIds, 0, n, bIds, 0, m, U);
    return;
  }

  // Level-2 local-slack refinement & exact chunk solving
  let chunkStartA = 0;
  let chunkStartB = 0;
  let gStart = 0;
  const numSplits = splitA.length;

  for (let si = 0; si <= numSplits; si++) {
    const endA = si < numSplits ? splitA[si] : n;
    const endB = si < numSplits ? splitB[si] : m;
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
          for (let r = runStart; r <= runEnd; r++) {
            if (lisUsed[r] === 0) freeCount++;
          }
          if (freeCount >= localMinFree) {
            const target = freeCount >> 1;
            let seen = 0;
            for (let r = runStart; r <= runEnd; r++) {
              if (lisUsed[r] === 0) {
                if (seen === target) {
                  const sa = ancA[r];
                  const sb = ancB[r];
                  solveLeafChunk(aIds, bIds, subStartA, sa, subStartB, sb);
                  subStartA = sa + 1;
                  subStartB = sb + 1;
                  break;
                }
                seen++;
              }
            }
          }
        }
        solveLeafChunk(aIds, bIds, subStartA, endA, subStartB, endB);
        chunkStartA = endA + 1;
        chunkStartB = endB + 1;
        gStart = gEnd + 1;
        continue;
      }
    }

    solveLeafChunk(aIds, bIds, chunkStartA, endA, chunkStartB, endB);
    chunkStartA = endA + 1;
    chunkStartB = endB + 1;
    gStart = gEnd + 1;
  }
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

  const aScan = scanLines(oldText, true);
  const bScan = scanLines(newText, false);
  const n = aScan.count;
  const m = bScan.count;
  const aStarts = aScan.starts;
  const aEnds = aScan.ends;
  const bStarts = bScan.starts;
  const bEnds = bScan.ends;

  let prefix = 0;
  const minNM = n < m ? n : m;
  while (
    prefix < minNM &&
    linesEqual(oldText, aStarts[prefix], aEnds[prefix], newText, bStarts[prefix], bEnds[prefix])
  ) {
    prefix++;
  }

  let suffix = 0;
  const maxSuf = minNM - prefix;
  while (
    suffix < maxSuf &&
    linesEqual(
      oldText,
      aStarts[n - 1 - suffix],
      aEnds[n - 1 - suffix],
      newText,
      bStarts[m - 1 - suffix],
      bEnds[m - 1 - suffix],
    )
  ) {
    suffix++;
  }

  const midN = n - prefix - suffix;
  const midM = m - prefix - suffix;

  chLen = 0;
  if (midN === 0) {
    pushChange(0, 0, 0, midM);
  } else if (midM === 0) {
    pushChange(0, 0, midN, 0);
  } else {
    const { aIds, bIds, cntA, cntB, maxId } = internLines(
      oldText,
      aStarts,
      aEnds,
      newText,
      bStarts,
      bEnds,
      prefix,
      midN,
      midM,
    );
    solveMiddleExact(aIds, midN, bIds, midM, cntA, cntB, maxId);
  }

  // Offset change runs by prefix, sum deleted/inserted, and identify hunk boundaries
  let deleted = 0;
  let inserted = 0;
  const numChanges = chLen;
  const hunkStarts = [];
  const hunkEnds = [];

  for (let i = 0; i < numChanges; i++) {
    const o = chO[i] + prefix;
    const p = chP[i] + prefix;
    const d = chDels[i];
    const ins = chIns[i];
    chO[i] = o;
    chP[i] = p;
    deleted += d;
    inserted += ins;

    if (i === 0 || o - (chO[i - 1] + chDels[i - 1]) > 2 * CONTEXT) {
      hunkStarts.push(i);
      if (i > 0) hunkEnds.push(i);
    }
  }
  if (numChanges > 0) hunkEnds.push(numChanges);

  const numHunks = hunkStarts.length;
  const oldBareIdx = n > 0 && oldText.charCodeAt(aEnds[n - 1] - 1) !== 10 ? n - 1 : -1;
  const newBareIdx = m > 0 && newText.charCodeAt(bEnds[m - 1] - 1) !== 10 ? m - 1 : -1;

  const out = [`${FORMAT} old=${n} new=${m} hunks=${numHunks} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < numHunks; hi++) {
    const hs = hunkStarts[hi];
    const he = hunkEnds[hi];
    const firstO = chO[hs];
    const firstP = chP[hs];
    const lastIdx = he - 1;
    const lastOEnd = chO[lastIdx] + chDels[lastIdx];
    const lastPEnd = chP[lastIdx] + chIns[lastIdx];

    const oldStart = firstO > CONTEXT ? firstO - CONTEXT : 0;
    const newStart = firstP - (firstO - oldStart);
    const remOld = n - lastOEnd;
    const after = remOld < CONTEXT ? remOld : CONTEXT;
    const oldEnd = lastOEnd + after;
    const newEnd = lastPEnd + after;

    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (let ci = hs; ci < he; ci++) {
      const co = chO[ci];
      const cp = chP[ci];
      const cd = chDels[ci];
      const cins = chIns[ci];
      for (; at < co; at++) {
        out.push(at === oldBareIdx ? '=' + oldText.slice(aStarts[at], aEnds[at]) + '\n%\n' : '=' + oldText.slice(aStarts[at], aEnds[at]));
      }
      for (let i = 0; i < cd; i++) {
        const idx = co + i;
        out.push(idx === oldBareIdx ? '-' + oldText.slice(aStarts[idx], aEnds[idx]) + '\n%\n' : '-' + oldText.slice(aStarts[idx], aEnds[idx]));
      }
      for (let i = 0; i < cins; i++) {
        const idx = cp + i;
        out.push(idx === newBareIdx ? '+' + newText.slice(bStarts[idx], bEnds[idx]) + '\n%\n' : '+' + newText.slice(bStarts[idx], bEnds[idx]));
      }
      at = co + cd;
    }
    for (; at < oldEnd; at++) {
      out.push(at === oldBareIdx ? '=' + oldText.slice(aStarts[at], aEnds[at]) + '\n%\n' : '=' + oldText.slice(aStarts[at], aEnds[at]));
    }
  }
  return out.join('');
}
