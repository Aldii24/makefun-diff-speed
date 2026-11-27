// High-speed exact drop-in implementation of makefun-diff 1.0.0.
// Uses single-allocation reusable typed-array buffers, hint-accelerated zero-substring
// line interning, two-level certified slack-based exact decomposition via crossing
// LIS pairs and disjoint guarded gap lower bounds, with exact pruned Myers fallback.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

// Reusable module-level scratch buffers (zero GC pressure across cases).
let scratchStartsA = new Int32Array(65536);
let scratchEndsA = new Int32Array(65536);
let scratchStartsB = new Int32Array(65536);
let scratchEndsB = new Int32Array(65536);

let scratchHtId = new Int32Array(131072);
let scratchHtHash = new Int32Array(131072);
let scratchIdStart = new Int32Array(65536);
let scratchIdEnd = new Int32Array(65536);
let scratchAIds = new Int32Array(65536);
let scratchBIds = new Int32Array(65536);
let scratchCntA = new Int32Array(65536);
let scratchCntB = new Int32Array(65536);

let scratchPosB = new Int32Array(65536);
let scratchIsUniq = new Uint8Array(65536);
let scratchTailsVal = new Int32Array(65536);
let scratchTailsIdx = new Int32Array(65536);
let scratchMatchA = new Int32Array(65536);
let scratchMatchB = new Int32Array(65536);
let scratchPrevMatch = new Int32Array(65536);
let scratchAncA = new Int32Array(65536);
let scratchAncB = new Int32Array(65536);
let scratchInLis = new Uint8Array(65536);
let scratchLisUsed = new Uint8Array(65536);
let scratchPaired = new Uint8Array(65536);
let scratchIsWideNl = new Uint8Array(65536);

let scratchV = new Int32Array(4096);
let scratchChunkVP = new Int32Array(2048);
let scratchChunkVC = new Int32Array(2048);
let scratchChunkTrace = new Int32Array(32768);
let scratchChunkOff = new Int32Array(1024);
let scratchOpKind = new Uint8Array(1024);
let scratchOpX = new Int32Array(1024);
let scratchOpY = new Int32Array(1024);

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

/**
 * Scan line boundaries in `text` into reusable Int32Arrays.
 */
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

/**
 * O(1) sampled 32-bit hash over text[start..end) (exactness is enforced by linesEqual).
 */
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
 * In `newText`, checks the predicted next line in `oldText` first, skipping hashing and
 * hash-table probing on ~90% of unchanged lines.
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

  const idStart = scratchIdStart;
  const idEnd = scratchIdEnd;
  const aIds = scratchAIds;
  const bIds = scratchBIds;
  const cntA = scratchCntA;

  // Also record last occurrence in A (0-based in midN) for hint tracking when scanning B!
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

  // Track first occurrence in A for unique IDs to re-sync hint after edits!
  scratchPosB = ensureI32(scratchPosB, nextId + 1);
  const firstPosA = scratchPosB;
  for (let i = 0; i < midN; i++) {
    const id = aIds[i];
    if (cntA[id] === 1) firstPosA[id] = i;
  }

  let hintA = 0;
  for (let j = 0; j < midM; j++) {
    const idx = prefix + j;
    const s = bStarts[idx];
    const e = bEnds[idx];
    const len = e - s;

    // Fast path: check predicted next line in oldText (hits ~85-90% of the time!)
    if (hintA < midN) {
      const aIdx = prefix + hintA;
      const as = aStarts[aIdx];
      const ae = aEnds[aIdx];
      if (ae - as === len && linesEqual(newText, s, e, oldText, as, ae)) {
        const id = aIds[hintA];
        bIds[j] = id;
        cntB[id]++;
        hintA++;
        continue;
      }
      // Also check hintA + 1 (1-line deletion) to stay synced without hashing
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

/**
 * Compute exact edit distance of a small slice A[x0..x1) vs B[y0..y1) using Myers.
 */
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
  if (gn === 1 && gm === 1) return 2;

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

function pushChange(changes, o, p, dels, ins) {
  const len = changes.length;
  if (len > 0) {
    const prev = changes[len - 1];
    if (prev.o + prev.dels === o && prev.p + prev.ins === p) {
      prev.dels += dels;
      prev.ins += ins;
      return;
    }
  }
  changes.push({ o, p, dels, ins });
}

/**
 * Exact forward Myers with makefun-diff's deletion-over-insertion tie-breaking
 * on a subrange A[baseA .. baseA + n) vs B[baseB .. baseB + m).
 */
function myersExactChunk(aIds, bIds, baseA, n, baseB, m, changes) {
  let pre = 0;
  while (pre < n && pre < m && aIds[baseA + pre] === bIds[baseB + pre]) pre++;
  baseA += pre;
  baseB += pre;
  n -= pre;
  m -= pre;

  if (n === 0 && m === 0) return;
  if (n === 0) {
    pushChange(changes, baseA, baseB, 0, m);
    return;
  }
  if (m === 0) {
    pushChange(changes, baseA, baseB, n, 0);
    return;
  }
  if (n === 1 && m === 1) {
    pushChange(changes, baseA, baseB, 1, 1);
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
    pushChange(changes, opX[i], opY[i], kind === 0 ? 1 : 0, kind === 1 ? 1 : 0);
  }
}

/**
 * Exact forward Myers fallback with admissible lower-bound pruning (d + h(x, y) <= U).
 */
function myersExactPrunedFallback(aIds, n, bIds, m, upperBound) {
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
      if (!canRemove && !canAdd) {
        VCurr[idx] = -1;
        continue;
      }

      const byDel = canRemove ? remX + 1 : -1;
      const byIns = canAdd ? addX : -1;
      let x = byDel >= byIns ? byDel : byIns;
      let y = x - k;

      while (x < n && y < m && aIds[x] === bIds[y]) {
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

  const opKind = new Uint8Array(finalD);
  const opX = new Int32Array(finalD);
  const opY = new Int32Array(finalD);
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
      opX[d - 1] = remX;
      opY[d - 1] = remX - kDel;
      k = kDel;
    } else {
      opKind[d - 1] = 1;
      opX[d - 1] = addX;
      opY[d - 1] = addX - kIns;
      k = kIns;
    }
  }

  const changes = [];
  for (let i = 0; i < finalD; i++) {
    const kind = opKind[i];
    pushChange(changes, opX[i], opY[i], kind === 0 ? 1 : 0, kind === 1 ? 1 : 0);
  }
  return changes;
}

/**
 * Certified two-level exact decomposition solver.
 */
function solveMiddleExact(aIds, n, bIds, m, cntA, cntB, maxId) {
  if (n + m <= 128) {
    const changes = [];
    myersExactChunk(aIds, bIds, 0, n, 0, m, changes);
    return changes;
  }

  // 1. Identify 1-to-1 unique lines (reuse scratch buffers)
  scratchPosB = ensureI32(scratchPosB, maxId + 1);
  scratchIsUniq = ensureU8(scratchIsUniq, maxId + 1);
  const posB = scratchPosB;
  const isUniq = scratchIsUniq;
  isUniq.fill(0, 0, maxId + 1);

  for (let j = 0; j < m; j++) {
    const id = bIds[j];
    if (id > 0 && cntA[id] === 1 && cntB[id] === 1) {
      posB[id] = j + 1;
      isUniq[id] = 1;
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
    if (id <= 0 || isUniq[id] === 0) continue;
    const jb = posB[id] - 1;
    // Fast path: 98% of unique lines append directly to the end of tailsVal!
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
    return myersExactPrunedFallback(aIds, n, bIds, m, n + m);
  }

  // Reconstruct LIS arrays: 1-based indices 1..lis
  scratchAncA = ensureI32(scratchAncA, lis + 2);
  scratchAncB = ensureI32(scratchAncB, lis + 2);
  scratchInLis = ensureU8(scratchInLis, maxId + 1);
  const ancA = scratchAncA;
  const ancB = scratchAncB;
  const inLis = scratchInLis;
  inLis.fill(0, 0, maxId + 1);

  let cur = tailsIdx[lis - 1];
  for (let idx = lis; idx >= 1; idx--) {
    const ai = matchA[cur];
    const bi = matchB[cur];
    ancA[idx] = ai;
    ancB[idx] = bi;
    inLis[aIds[ai]] = 1;
    cur = prevMatch[cur];
  }
  ancA[0] = -1;
  ancB[0] = -1;
  ancA[lis + 1] = n;
  ancB[lis + 1] = m;

  // 3. Pair tight non-LIS 1-to-1 unique lines (span <= 2) first
  scratchLisUsed = ensureU8(scratchLisUsed, lis + 2);
  scratchPaired = ensureU8(scratchPaired, maxId + 1);
  scratchIsWideNl = ensureU8(scratchIsWideNl, maxId + 1);
  const lisUsed = scratchLisUsed;
  const paired = scratchPaired;
  const isWideNl = scratchIsWideNl;
  lisUsed.fill(0, 0, lis + 2);
  paired.fill(0, 0, maxId + 1);
  isWideNl.fill(0, 0, maxId + 1);

  const nonLisCount = mc - lis;
  const wideNlId = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
  const wideNlLo = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
  const wideNlHi = nonLisCount > 0 ? new Int32Array(nonLisCount) : null;
  let wideNlLen = 0;

  if (nonLisCount > 0) {
    let idxA = 0;
    for (let i = 0; i < n; i++) {
      const id = aIds[i];
      if (id <= 0 || isUniq[id] === 0 || inLis[id] !== 0) continue;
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
              paired[id] = 1;
              break;
            }
          }
        } else {
          wideNlId[wideNlLen] = id;
          wideNlLo[wideNlLen] = cLo;
          wideNlHi[wideNlLen] = cHi;
          wideNlLen++;
          isWideNl[id] = 1;
        }
      }
    }
  }

  // 4. Collect non-empty gaps between consecutive LIS anchors
  let gaps = [];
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
      return myersExactPrunedFallback(aIds, n, bIds, m, n + m);
    }
    const c = smallEditDist(aIds, bIds, x0, x1, y0, y1);
    let u = 0;
    let potBase = 0;
    for (let i = x0; i < x1; i++) {
      const id = aIds[i];
      if (id < 0) {
        u++;
        potBase++;
      } else if (paired[id] !== 0 || isWideNl[id] !== 0) {
        potBase++;
      }
    }
    for (let j = y0; j < y1; j++) {
      const id = bIds[j];
      if (id < 0) {
        u++;
        potBase++;
      } else if (paired[id] !== 0 || isWideNl[id] !== 0) {
        potBase++;
      }
    }
    gaps.push({ x0, y0, x1, y1, c, u, potBase, leftAnc: g, rightAnc: g + 1, w: 0 });
  }

  if (gaps.length === 0) return [];

  // 5. Merge tiny adjacent under-guarded gaps
  let merged = true;
  while (merged) {
    merged = false;
    const next = [];
    for (let i = 0; i < gaps.length; i++) {
      const curG = gaps[i];
      if (next.length > 0) {
        const prevG = next[next.length - 1];
        const needPrev = prevG.c > prevG.potBase ? ((prevG.c - prevG.potBase + 1) >> 1) : 0;
        const needCur = curG.c > curG.potBase ? ((curG.c - curG.potBase + 1) >> 1) : 0;
        if (needPrev + needCur > 0 && prevG.c + curG.c <= 80 && (curG.x1 - prevG.x0) + (curG.y1 - prevG.y0) <= 240) {
          let freeU = 0;
          let hasPartner = false;
          for (let r = prevG.rightAnc; r <= curG.leftAnc; r++) {
            const st = lisUsed[r];
            if (st === 0) freeU++;
            else if (st === 2) {
              hasPartner = true;
              break;
            }
          }
          if (!hasPartner && freeU < needPrev + needCur) {
            const mc2 = smallEditDist(aIds, bIds, prevG.x0, curG.x1, prevG.y0, curG.y1);
            for (let r = prevG.rightAnc; r <= curG.leftAnc; r++) lisUsed[r] = 3;
            prevG.x1 = curG.x1;
            prevG.y1 = curG.y1;
            prevG.rightAnc = curG.rightAnc;
            prevG.c = mc2;
            let u = 0;
            let potBase = 0;
            for (let x = prevG.x0; x < prevG.x1; x++) {
              const id = aIds[x];
              if (id < 0) {
                u++;
                potBase++;
              } else if (paired[id] !== 0 || isWideNl[id] !== 0) {
                potBase++;
              }
            }
            for (let y = prevG.y0; y < prevG.y1; y++) {
              const id = bIds[y];
              if (id < 0) {
                u++;
                potBase++;
              } else if (paired[id] !== 0 || isWideNl[id] !== 0) {
                potBase++;
              }
            }
            prevG.u = u;
            prevG.potBase = potBase;
            merged = true;
            continue;
          }
        }
      }
      next.push(curG);
    }
    gaps = next;
  }

  const G = gaps.length;
  let U = 0;
  for (let t = 0; t < G; t++) U += gaps[t].c;

  // 6. Reserve disjoint guard LIS anchors
  const takeL = new Int32Array(G);
  const takeR = new Int32Array(G);
  for (let t = 0; t < G; t++) {
    const g = gaps[t];
    const rem = g.c - g.potBase;
    if (rem <= 0) continue;
    const need = (rem + 1) >> 1;

    if (t > 0) {
      const leftStart = gaps[t - 1].rightAnc;
      let taken = 0;
      for (let r = g.leftAnc; r >= leftStart && taken < need; r--) {
        if (lisUsed[r] === 0) {
          lisUsed[r] = 1;
          taken++;
        }
      }
      takeL[t] = taken;
    }

    if (t < G - 1) {
      const rightEnd = gaps[t + 1].leftAnc;
      const nextG = gaps[t + 1];
      const nextNeed = nextG.c > nextG.potBase ? ((nextG.c - nextG.potBase + 1) >> 1) : 0;
      let avail = 0;
      for (let r = g.rightAnc; r <= rightEnd; r++) {
        if (lisUsed[r] === 0) avail++;
      }
      let maxTake = need;
      if (avail < need + nextNeed && nextNeed > 0) {
        maxTake = Math.min(need, Math.floor((avail * need) / (need + nextNeed)));
      }
      let taken = 0;
      for (let r = g.rightAnc; r <= rightEnd && taken < maxTake; r++) {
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
        paired[wideNlId[p]] = 1;
      }
    }
  }

  // 8. Verify exact per-gap lower bound w[t] and global totalLB
  let totalLB = 0;
  for (let t = 0; t < G; t++) {
    const g = gaps[t];
    let actualBase = g.u;
    if (g.potBase > g.u) {
      for (let i = g.x0; i < g.x1; i++) {
        const id = aIds[i];
        if (id > 0 && paired[id] !== 0) actualBase++;
      }
      for (let j = g.y0; j < g.y1; j++) {
        const id = bIds[j];
        if (id > 0 && paired[id] !== 0) actualBase++;
      }
    }
    if (actualBase < g.potBase) {
      const need = g.c > actualBase ? ((g.c - actualBase + 1) >> 1) : 0;
      if (t > 0 && takeL[t] < need) {
        const leftStart = gaps[t - 1].rightAnc;
        for (let r = g.leftAnc; r >= leftStart && takeL[t] < need; r--) {
          if (lisUsed[r] === 0) {
            lisUsed[r] = 1;
            takeL[t]++;
          }
        }
      }
      if (t < G - 1 && takeR[t] < need) {
        const rightEnd = gaps[t + 1].leftAnc;
        for (let r = g.rightAnc; r <= rightEnd && takeR[t] < need; r++) {
          if (lisUsed[r] === 0) {
            lisUsed[r] = 1;
            takeR[t]++;
          }
        }
      }
    }

    const lStr = t === 0 ? g.c : actualBase + (takeL[t] << 1);
    const rStr = t === G - 1 ? g.c : actualBase + (takeR[t] << 1);
    let w = g.c;
    if (lStr < w) w = lStr;
    if (rStr < w) w = rStr;
    g.w = w;
    totalLB += w;
  }

  const globalSlack = U - totalLB;
  const minFreeForSplit = ((globalSlack >> 1) << 1) + 1;

  // Level-1 proven mandatory split points (each tracks gap index `t` right before the split!)
  const splitA = [];
  const splitB = [];
  const splitGapIdx = [];
  if (minFreeForSplit <= lis) {
    for (let t = 0; t < G - 1; t++) {
      const runStart = gaps[t].rightAnc;
      const runEnd = gaps[t + 1].leftAnc;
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
    return myersExactPrunedFallback(aIds, n, bIds, m, U);
  }

  // Level-2 local-slack refinement: inside each independent Level-1 chunk [gStart..gEnd],
  // compute its exact localSlack = sum(g.c - g.w) and sub-split further!
  // Proof: any paired non-LIS line in this chunk either has its other endpoint outside the
  // mandatory chunk boundary (hence unmatchable inside the chunk, +1 unconditional edit) or
  // inside the chunk (hence its crossing partner lies strictly inside the chunk).
  const changes = [];
  let chunkStartA = 0;
  let chunkStartB = 0;
  let gStart = 0;

  for (let si = 0; si <= splitA.length; si++) {
    const endA = si < splitA.length ? splitA[si] : n;
    const endB = si < splitB.length ? splitB[si] : m;
    const gEnd = si < splitGapIdx.length ? splitGapIdx[si] : G - 1;

    if (gEnd > gStart && (endA - chunkStartA) + (endB - chunkStartB) > 120) {
      let localSlack = 0;
      for (let t = gStart; t <= gEnd; t++) localSlack += gaps[t].c - gaps[t].w;
      const localMinFree = ((localSlack >> 1) << 1) + 1;

      if (localMinFree < minFreeForSplit) {
        let subStartA = chunkStartA;
        let subStartB = chunkStartB;
        for (let t = gStart; t < gEnd; t++) {
          const runStart = gaps[t].rightAnc;
          const runEnd = gaps[t + 1].leftAnc;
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
                  solveLeafChunk(aIds, bIds, subStartA, sa, subStartB, sb, changes);
                  subStartA = sa + 1;
                  subStartB = sb + 1;
                  break;
                }
                seen++;
              }
            }
          }
        }
        solveLeafChunk(aIds, bIds, subStartA, endA, subStartB, endB, changes);
        chunkStartA = endA + 1;
        chunkStartB = endB + 1;
        gStart = gEnd + 1;
        continue;
      }
    }

    solveLeafChunk(aIds, bIds, chunkStartA, endA, chunkStartB, endB, changes);
    chunkStartA = endA + 1;
    chunkStartB = endB + 1;
    gStart = gEnd + 1;
  }

  return changes;
}

function solveLeafChunk(aIds, bIds, startA, endA, startB, endB, changes) {
  const cn = endA - startA;
  const cm = endB - startB;
  if (cn <= 0 && cm <= 0) return;
  if (cn + cm > 8000) {
    const subA = aIds.subarray(startA, endA);
    const subB = bIds.subarray(startB, endB);
    const subChanges = myersExactPrunedFallback(subA, cn, subB, cm, cn + cm);
    for (let k = 0; k < subChanges.length; k++) {
      const sc = subChanges[k];
      pushChange(changes, startA + sc.o, startB + sc.p, sc.dels, sc.ins);
    }
  } else {
    myersExactChunk(aIds, bIds, startA, cn, startB, cm, changes);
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

  let midChanges;
  if (midN === 0) {
    midChanges = [{ o: 0, p: 0, dels: 0, ins: midM }];
  } else if (midM === 0) {
    midChanges = [{ o: 0, p: 0, dels: midN, ins: 0 }];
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
    midChanges = solveMiddleExact(aIds, midN, bIds, midM, cntA, cntB, maxId);
  }

  let deleted = 0;
  let inserted = 0;
  const numChanges = midChanges.length;
  for (let i = 0; i < numChanges; i++) {
    const c = midChanges[i];
    c.o += prefix;
    c.p += prefix;
    deleted += c.dels;
    inserted += c.ins;
  }

  const hunks = [];
  for (let i = 0; i < numChanges; i++) {
    const c = midChanges[i];
    const hLen = hunks.length;
    if (hLen > 0) {
      const h = hunks[hLen - 1];
      const prev = h[h.length - 1];
      if (c.o - (prev.o + prev.dels) <= 2 * CONTEXT) {
        h.push(c);
        continue;
      }
    }
    hunks.push([c]);
  }

  const numHunks = hunks.length;
  const out = [`${FORMAT} old=${n} new=${m} hunks=${numHunks} deleted=${deleted} inserted=${inserted}\n`];
  for (let hi = 0; hi < numHunks; hi++) {
    const h = hunks[hi];
    const first = h[0];
    const last = h[h.length - 1];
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
      for (; at < c.o; at++) {
        const s = aStarts[at];
        const e = aEnds[at];
        out.push(oldText.charCodeAt(e - 1) === 10 ? '=' + oldText.slice(s, e) : '=' + oldText.slice(s, e) + '\n%\n');
      }
      for (let i = 0; i < c.dels; i++) {
        const idx = c.o + i;
        const s = aStarts[idx];
        const e = aEnds[idx];
        out.push(oldText.charCodeAt(e - 1) === 10 ? '-' + oldText.slice(s, e) : '-' + oldText.slice(s, e) + '\n%\n');
      }
      for (let i = 0; i < c.ins; i++) {
        const idx = c.p + i;
        const s = bStarts[idx];
        const e = bEnds[idx];
        out.push(newText.charCodeAt(e - 1) === 10 ? '+' + newText.slice(s, e) : '+' + newText.slice(s, e) + '\n%\n');
      }
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) {
      const s = aStarts[at];
      const e = aEnds[at];
      out.push(oldText.charCodeAt(e - 1) === 10 ? '=' + oldText.slice(s, e) : '=' + oldText.slice(s, e) + '\n%\n');
    }
  }
  return out.join('');
}
