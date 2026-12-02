// Nonogram solver — single file, Node 22, built-ins only.
// Design: DP line solver O(n*k) with static buffers + queue propagation +
// trail/undo + full two-value probing at root + iterative DFS with limited
// probing per node + seeded Luby restarts + global work budget (never clock).
// Deterministic: no Date, no Math.random, no network. Budget is work count.
import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';
import { join } from 'node:path';

// ---- tunables (calibrated on practice set; see stderr logs) ----
const TOTAL_WORK = 800000000; // global work budget for the whole set
const MIN_PER = 20000000;     // minimum work share per puzzle
const ROOT_K = 400;           // probed candidates per root-probing round
const LUBY_UNIT = 15000000;   // work units per Luby unit

// ---- seeded PRNG (xorshift32), deterministic tie-breaks only ----
let rngS = 2166136261;
function rnd() {
  let x = rngS | 0;
  x ^= x << 13; x ^= x >>> 17; x ^= x << 5;
  rngS = x >>> 0;
  return rngS;
}
function luby(i) {
  let k = 1;
  while (((1 << k) - 1) < i) k++;
  if (((1 << k) - 1) === i) return 1 << (k - 1);
  return luby(i - (1 << (k - 1)) + 1);
}

// ---- solver state ----
function makeSolver(W, H, rows, cols) {
  const N = W * H;
  const maxN = W > H ? W : H;
  let maxK = 0;
  for (const c of rows) if (c.length > maxK) maxK = c.length;
  for (const c of cols) if (c.length > maxK) maxK = c.length;
  const s = {
    W, H, N, rows, cols, maxK,
    stride: maxN + 1,
    g: new Uint8Array(N),       // 0 unknown, 1 filled, 2 empty
    ru: new Uint16Array(H),     // unknown per row
    cu: new Uint16Array(W),     // unknown per col
    unk: N,
    trail: new Int32Array(N),   // changed cell indices (undo stack)
    top: 0,
    undone: new Int32Array(N),
    q: new Int32Array(H + W + 1), // dirty-line ring queue (cap H+W+1)
    qh: 0, qt: 0, qcap: H + W + 1,
    inQ: new Uint8Array(H + W),
    ln: new Uint8Array(maxN),   // scratch line states
    F: new Uint8Array((maxK + 1) * (maxN + 1)),
    B: new Uint8Array((maxK + 1) * (maxN + 1)),
    pref: new Int16Array(maxN + 1),
    diff: new Int16Array(maxN + 1),
    fPos: new Int16Array(maxN),
    fVal: new Uint8Array(maxN),
    fCount: 0,
    stamp: new Int32Array(N),
    pval: new Uint8Array(N),
    stampCur: 0,
    prow: new Float64Array(N),   // P(filled) from row placement counts
    pcol: new Float64Array(N),   // P(filled) from column placement counts
    CntF: new Float64Array((maxK + 1) * (maxN + 1)),
    CntB: new Float64Array((maxK + 1) * (maxN + 1)),
    pdiff: new Float64Array(maxN + 1),
    rowDirty: new Uint8Array(H).fill(1),
    colDirty: new Uint8Array(W).fill(1),
    s1idx: new Int32Array(N), s1val: new Uint8Array(N), s1n: 0,
    s0idx: new Int32Array(N), s0val: new Uint8Array(N), s0n: 0,
    work: 0, nodes: 0, restarts: 0,
    seed: 0, base: 0, ready: false, restartIdx: 1, shuffle: false,
    unkAfterLine: 0, unkAfterProbe: 0,
  };
  for (let y = 0; y < H; y++) s.ru[y] = W;
  for (let x = 0; x < W; x++) s.cu[x] = H;
  return s;
}

// ---- line solver: DP forward/backward, O(n*k) ----
// ln[0..n): 0 unknown, 1 filled, 2 empty. cl: block lengths.
// Returns -1 contradiction, 0 no progress, 1 progress (forced in fPos/fVal).
function solveLine(s, n, cl) {
  const k = cl.length, st = s.stride;
  const l = s.ln, F = s.F, B = s.B, pref = s.pref, diff = s.diff;
  s.work += n * (k + 1);
  pref[0] = 0;
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (l[i] === 2 ? 1 : 0);
  // F[j][i]: first j blocks fit in first i cells
  F[0] = 1;
  for (let i = 1; i <= n; i++) F[i] = (F[i - 1] && l[i - 1] !== 1) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const L = cl[j - 1], b = j * st, pb = (j - 1) * st;
    F[b] = 0;
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (F[b + i - 1] && l[i - 1] !== 1) v = 1;
      else if (i >= L) {
        const p = i - L;
        if (pref[i] - pref[p] === 0) {
          if (p === 0) { if (j === 1) v = 1; }
          else if (F[pb + p - 1] && l[p - 1] !== 1) v = 1;
        }
      }
      F[b + i] = v;
    }
  }
  if (!F[k * st + n]) return -1;
  // B[j][i]: blocks j..k-1 fit in cells i..n-1
  const kb = k * st;
  B[kb + n] = 1;
  for (let i = n - 1; i >= 0; i--) B[kb + i] = (B[kb + i + 1] && l[i] !== 1) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const L = cl[j], b = j * st, nb = (j + 1) * st;
    B[b + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (B[b + i + 1] && l[i] !== 1) v = 1;
      else if (i + L <= n) {
        const e = i + L;
        if (pref[e] - pref[i] === 0) {
          if (e === n) { if (j === k - 1) v = 1; }
          else if (B[nb + e + 1] && l[e] !== 1) v = 1;
        }
      }
      B[b + i] = v;
    }
  }
  // canFill via difference array over all valid block placements
  for (let i = 0; i <= n; i++) diff[i] = 0;
  for (let j = 0; j < k; j++) {
    const L = cl[j], b = j * st, nb = (j + 1) * st;
    for (let p = 0; p + L <= n; p++) {
      const e = p + L;
      if (pref[e] - pref[p] !== 0) continue;
      let ok = 0;
      if (p === 0) { if (j === 0) ok = 1; }
      else if (F[b + p - 1] && l[p - 1] !== 1) ok = 1;
      if (!ok) continue;
      if (e === n) { if (j !== k - 1) continue; }
      else if (!(B[nb + e + 1] && l[e] !== 1)) continue;
      diff[p]++; diff[e]--;
    }
  }
  let fc = 0, cnt = 0;
  for (let i = 0; i < n; i++) {
    fc += diff[i];
    let ce = 0;
    if (l[i] !== 1) {
      for (let j = 0; j <= k; j++) {
        if (F[j * st + i] && B[j * st + i + 1]) { ce = 1; break; }
      }
    }
    if (fc > 0 && !ce) { if (l[i] === 0) { s.fPos[cnt] = i; s.fVal[cnt] = 1; cnt++; } }
    else if (ce && fc === 0) { if (l[i] === 0) { s.fPos[cnt] = i; s.fVal[cnt] = 2; cnt++; } }
    else if (!ce && fc === 0) return -1;
  }
  s.fCount = cnt;
  return cnt > 0 ? 1 : 0;
}

// ---- propagation ----
function loadLine(s, id) {
  const ln = s.ln;
  if (id < s.H) {
    const base = id * s.W;
    for (let i = 0; i < s.W; i++) ln[i] = s.g[base + i];
    return s.W;
  }
  const x = id - s.H;
  for (let i = 0; i < s.H; i++) ln[i] = s.g[i * s.W + x];
  return s.H;
}
function enq(s, id) {
  if (!s.inQ[id]) {
    s.inQ[id] = 1;
    s.q[s.qt] = id;
    s.qt++;
    if (s.qt === s.qcap) s.qt = 0;
  }
}
function setCell(s, idx, v) {
  s.g[idx] = v;
  s.trail[s.top++] = idx;
  const x = idx % s.W, y = (idx / s.W) | 0;
  s.ru[y]--; s.cu[x]--; s.unk--;
  s.rowDirty[y] = 1; s.colDirty[x] = 1;
  enq(s, y); enq(s, s.H + x);
}
function undoTo(s, mark) {
  let n = 0;
  while (s.top > mark) {
    const idx = s.trail[--s.top];
    s.g[idx] = 0;
    const x = idx % s.W, y = (idx / s.W) | 0;
    s.ru[y]++; s.cu[x]++; s.unk++;
    s.rowDirty[y] = 1; s.colDirty[x] = 1;
    s.undone[n++] = idx;
  }
  s.qh = 0; s.qt = 0; s.inQ.fill(0);
  for (let i = 0; i < n; i++) {
    const idx = s.undone[i];
    enq(s, (idx / s.W) | 0);
    enq(s, s.H + (idx % s.W));
  }
}
function propagate(s) {
  while (s.qh !== s.qt) {
    const id = s.q[s.qh];
    s.qh++;
    if (s.qh === s.qcap) s.qh = 0;
    s.inQ[id] = 0;
    const n = loadLine(s, id);
    const r = solveLine(s, n, id < s.H ? s.rows[id] : s.cols[id - s.H]);
    if (r < 0) return false;
    if (r > 0) {
      for (let i = 0; i < s.fCount; i++) {
        const pos = s.fPos[i];
        const idx = id < s.H ? id * s.W + pos : pos * s.W + (id - s.H);
        if (s.g[idx] === 0) setCell(s, idx, s.fVal[i]);
      }
    }
  }
  s.qh = 0; s.qt = 0;
  return true;
}

// ---- probing ----
function capture(s, mark, idxArr, valArr) {
  let n = 0;
  for (let t = mark; t < s.top; t++) {
    const idx = s.trail[t];
    idxArr[n] = idx; valArr[n] = s.g[idx]; n++;
  }
  return n;
}
// Try both values for an unknown cell. Returns -1 both contradict,
// 1 filled forced, 2 empty forced, 0 both consistent (S1/S0 captured).
function probeCell(s, idx) {
  let mark = s.top;
  setCell(s, idx, 1);
  const ok1 = propagate(s);
  let n1 = 0;
  if (ok1) n1 = capture(s, mark, s.s1idx, s.s1val);
  undoTo(s, mark);
  setCell(s, idx, 2);
  const ok2 = propagate(s);
  let n2 = 0;
  if (ok2) n2 = capture(s, mark, s.s0idx, s.s0val);
  undoTo(s, mark);
  s.s1n = n1; s.s0n = n2;
  if (!ok1 && !ok2) return -1;
  if (!ok1) return 2;
  if (!ok2) return 1;
  return 0;
}
// Apply cells forced identically by both trial sides. Returns count applied.
function applyIntersection(s) {
  s.stampCur++;
  const cur = s.stampCur;
  for (let i = 0; i < s.s0n; i++) { s.stamp[s.s0idx[i]] = cur; s.pval[s.s0idx[i]] = s.s0val[i]; }
  let forced = 0;
  for (let i = 0; i < s.s1n; i++) {
    const idx = s.s1idx[i];
    if (s.stamp[idx] === cur && s.pval[idx] === s.s1val[i] && s.g[idx] === 0) {
      setCell(s, idx, s.s1val[i]);
      forced++;
    }
  }
  return forced;
}

// Full two-value probing at root, but only over the most constrained
// lines each round (probing every unknown cell is unaffordable at 60-70).
// Rounds until no change. Returns 0 ok, -1 contradiction, 1 work budget hit.
function rootProbe(s, budget) {
  for (let round = 0; round < 50; round++) {
    let changed = false;
    const cands = pickCandidates(s, ROOT_K);
    if (cands.length === 0) return 0;
    for (const idx of cands) {
      if (s.g[idx] !== 0) continue;
      if (s.work >= budget) return 1;
      const r = probeCell(s, idx);
      if (r < 0) return -1;
      if (r === 1 || r === 2) {
        setCell(s, idx, r);
        if (!propagate(s)) return -1;
        changed = true;
      } else {
        if (applyIntersection(s) > 0) {
          if (!propagate(s)) return -1;
          changed = true;
        }
      }
      if (s.unk === 0) return 0;
    }
    if (!changed) return 0;
  }
  return 0;
}

// Candidate cells: unknowns of the most constrained lines first.
function pickCandidates(s, K) {
  const lines = [];
  for (let y = 0; y < s.H; y++) if (s.ru[y] > 0) lines.push([s.ru[y], y]);
  for (let x = 0; x < s.W; x++) if (s.cu[x] > 0) lines.push([s.cu[x], s.H + x]);
  lines.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
  s.stampCur++;
  const cur = s.stampCur;
  const out = [];
  for (const [u, id] of lines) {
    if (out.length >= K) break;
    if (id < s.H) {
      const base = id * s.W;
      for (let i = 0; i < s.W && out.length < K; i++) {
        const idx = base + i;
        if (s.g[idx] === 0 && s.stamp[idx] !== cur) { s.stamp[idx] = cur; out.push(idx); }
      }
    } else {
      const x = id - s.H;
      for (let i = 0; i < s.H && out.length < K; i++) {
        const idx = i * s.W + x;
        if (s.g[idx] === 0 && s.stamp[idx] !== cur) { s.stamp[idx] = cur; out.push(idx); }
      }
    }
  }
  if (s.shuffle && out.length > 1) {
    for (let i = out.length - 1; i > 0; i--) {
      const j = rnd() % (i + 1);
      const t = out[i]; out[i] = out[j]; out[j] = t;
    }
  }
  return out;
}

// ---- placement counting: P(filled) per cell of one line ----
// Counts valid placements (capped) with a DP mirroring solveLine, then
// weights each placement onto the cells it covers. P is a heuristic only:
// final solutions are still verified against the clues.
const PCAP = 1e12;
function countLine(s, id) {
  const n = loadLine(s, id);
  const cl = id < s.H ? s.rows[id] : s.cols[id - s.H];
  const k = cl.length, st = s.stride;
  const l = s.ln, C = s.CntF, D = s.CntB, pref = s.pref, pd = s.pdiff;
  s.work += 2 * n * (k + 1);
  pref[0] = 0;
  for (let i = 0; i < n; i++) pref[i + 1] = pref[i] + (l[i] === 2 ? 1 : 0);
  // C[j][i]: ways to place first j blocks in first i cells
  C[0] = 1;
  for (let i = 1; i <= n; i++) C[i] = l[i - 1] !== 1 ? C[i - 1] : 0;
  for (let j = 1; j <= k; j++) {
    const L = cl[j - 1], b = j * st, pb = (j - 1) * st;
    C[b] = 0;
    for (let i = 1; i <= n; i++) {
      let v = l[i - 1] !== 1 ? C[b + i - 1] : 0;
      if (i >= L) {
        const p = i - L;
        if (pref[i] - pref[p] === 0) {
          if (p === 0) { if (j === 1) v += 1; }
          else if (l[p - 1] !== 1) v += C[pb + p - 1];
        }
      }
      C[b + i] = v > PCAP ? PCAP : v;
    }
  }
  const T = C[k * st + n];
  if (T === 0) return -1;
  // D[j][i]: ways to place blocks j..k-1 in cells i..n-1
  const kb = k * st;
  D[kb + n] = 1;
  for (let i = n - 1; i >= 0; i--) D[kb + i] = l[i] !== 1 ? D[kb + i + 1] : 0;
  for (let j = k - 1; j >= 0; j--) {
    const L = cl[j], b = j * st, nb = (j + 1) * st;
    D[b + n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let v = l[i] !== 1 ? D[b + i + 1] : 0;
      if (i + L <= n) {
        const e = i + L;
        if (pref[e] - pref[i] === 0) {
          if (e === n) { if (j === k - 1) v += 1; }
          else if (l[e] !== 1) v += D[nb + e + 1];
        }
      }
      D[b + i] = v > PCAP ? PCAP : v;
    }
  }
  // weight each valid block placement onto the cells it covers
  for (let i = 0; i <= n; i++) pd[i] = 0;
  for (let j = 0; j < k; j++) {
    const L = cl[j], b = j * st, nb = (j + 1) * st;
    for (let p = 0; p + L <= n; p++) {
      const e = p + L;
      if (pref[e] - pref[p] !== 0) continue;
      let wb = 0;
      if (p === 0) { if (j === 0) wb = 1; }
      else if (l[p - 1] !== 1) wb = C[b + p - 1];
      if (wb === 0) continue;
      let wa = 0;
      if (e === n) { if (j === k - 1) wa = 1; }
      else if (l[e] !== 1) wa = D[nb + e + 1];
      if (wa === 0) continue;
      let w = wb * wa;
      if (w > PCAP) w = PCAP;
      pd[p] += w; pd[e] -= w;
    }
  }
  let acc = 0;
  if (id < s.H) {
    const base = id * s.W;
    for (let i = 0; i < n; i++) { acc += pd[i]; s.prow[base + i] = acc / T; }
  } else {
    const x = id - s.H;
    for (let i = 0; i < n; i++) { acc += pd[i]; s.pcol[i * s.W + x] = acc / T; }
  }
  return 0;
}
function ensureLineP(s, id) {
  if (id < s.H) {
    if (!s.rowDirty[id]) return 0;
    s.rowDirty[id] = 0;
    return countLine(s, id);
  }
  const x = id - s.H;
  if (!s.colDirty[x]) return 0;
  s.colDirty[x] = 0;
  return countLine(s, id);
}
// Branch cell: unknown cell whose combined row+column P is most extreme
// (closest to 0 or 1). Returns {cell, p}; cell -2 = line contradiction.
function bestBranch(s) {
  let best = -1, bestScore = -1, bestP = 0.5;
  for (let idx = 0; idx < s.N; idx++) {
    if (s.g[idx] !== 0) continue;
    const y = (idx / s.W) | 0, x = idx % s.W;
    if (s.rowDirty[y]) { if (ensureLineP(s, y) < 0) return { cell: -2, p: 0.5 }; }
    if (s.colDirty[x]) { if (ensureLineP(s, s.H + x) < 0) return { cell: -2, p: 0.5 }; }
    let pr = s.prow[idx], pc = s.pcol[idx];
    if (pr < 1e-4) pr = 1e-4; else if (pr > 1 - 1e-4) pr = 1 - 1e-4;
    if (pc < 1e-4) pc = 1e-4; else if (pc > 1 - 1e-4) pc = 1 - 1e-4;
    const odds = (pr / (1 - pr)) * (pc / (1 - pc));
    const p = odds / (1 + odds);
    const score = p >= 0.5 ? p - 0.5 : 0.5 - p;
    if (score > bestScore) { bestScore = score; best = idx; bestP = p; }
  }
  return { cell: best, p: bestP };
}

function backtrack(s, stack) {
  while (stack.length > 0) {
    const fr = stack.pop();
    if (fr.stage === 1) {
      undoTo(s, fr.mark);
      setCell(s, fr.cell, fr.v2);
      if (propagate(s)) {
        fr.stage = 2;
        stack.push(fr);
        return true;
      }
      undoTo(s, fr.mark);
    } else {
      undoTo(s, fr.mark);
    }
  }
  return false;
}

// Iterative DFS guided by placement-count probabilities.
// Returns 1 solved, 0 work slice exhausted, -1 proved unsat.
function dfs(s, sliceEnd, restartIdx) {
  const stack = [];
  const flip = (restartIdx & 1) === 1;
  while (true) {
    if (s.unk === 0) return 1;
    if (s.work >= sliceEnd) return 0;
    const br = bestBranch(s);
    if (br.cell === -2) {
      if (!backtrack(s, stack)) return -1;
      continue;
    }
    if (br.cell < 0) return 1;
    let v1 = br.p >= 0.5 ? 1 : 2;
    if (flip) v1 = 3 - v1; // flipped restarts try the unlikely value first
    const v2 = 3 - v1;
    s.nodes++;
    const mark = s.top;
    setCell(s, br.cell, v1);
    if (!propagate(s)) {
      undoTo(s, mark);
      setCell(s, br.cell, v2);
      if (!propagate(s)) {
        undoTo(s, mark);
        if (!backtrack(s, stack)) return -1;
        continue;
      }
      stack.push({ cell: br.cell, mark, stage: 2, v2 });
    } else {
      stack.push({ cell: br.cell, mark, stage: 1, v2 });
    }
  }
}

// Solve one puzzle within absolute work budget. Returns status string.
function solvePuzzle(s, budget) {
  if (!s.ready) {
    for (let y = 0; y < s.H; y++) enq(s, y);
    for (let x = 0; x < s.W; x++) enq(s, s.H + x);
    if (!propagate(s)) return 'contra';
    s.unkAfterLine = s.unk;
    if (s.unk === 0) { s.ready = true; s.base = s.top; return 'solved'; }
    // Root probing gets at most 30% of this puzzle's allocation;
    // DFS must keep the bulk, or it never gets to run.
    const rootCap = s.work + Math.floor((budget - s.work) * 0.3);
    const rp = rootProbe(s, rootCap);
    if (rp === -1) return 'contra';
    s.unkAfterProbe = s.unk;
    s.ready = true;
    s.base = s.top;
    s.restartIdx = 1;
    rngS = s.seed >>> 0;
  }
  while (s.work < budget) {
    const slice = Math.min(budget, s.work + luby(s.restartIdx) * LUBY_UNIT);
    const res = dfs(s, slice, s.restartIdx);
    if (res === 1) return 'solved';
    if (res === -1) return 'contra';
    undoTo(s, s.base);
    s.restartIdx++;
    s.shuffle = s.restartIdx > 1;
    rngS = (s.seed ^ Math.imul(s.restartIdx, 2654435761)) >>> 0;
  }
  undoTo(s, s.base);
  return 'budget';
}

// ---- verification & io ----
function verifyGrid(s) {
  for (let y = 0; y < s.H; y++) {
    if (!lineMatches(s, y, true)) return false;
  }
  for (let x = 0; x < s.W; x++) {
    if (!lineMatches(s, x, false)) return false;
  }
  return true;
}
function lineMatches(s, i, isRow) {
  const cl = isRow ? s.rows[i] : s.cols[i];
  const runs = [];
  let run = 0;
  const n = isRow ? s.W : s.H;
  for (let j = 0; j < n; j++) {
    const v = isRow ? s.g[i * s.W + j] : s.g[j * s.W + i];
    if (v === 1) run++;
    else if (run > 0) { runs.push(run); run = 0; }
  }
  if (run > 0) runs.push(run);
  if (runs.length !== cl.length) return false;
  for (let j = 0; j < runs.length; j++) if (runs[j] !== cl[j]) return false;
  return true;
}
function parsePuzzle(text) {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  const parts = lines[0].split(/\s+/);
  const W = Number(parts[0]), H = Number(parts[1]);
  const clue = (l) => (l === '0' ? [] : l.split(/\s+/).map(Number));
  const rows = [], cols = [];
  for (let y = 0; y < H; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < W; x++) cols.push(clue(lines[1 + H + x]));
  return { W, H, rows, cols };
}
function hashPuzzle(p) {
  let h = 2166136261 >>> 0;
  const mix = (v) => {
    h ^= v & 0xff; h = Math.imul(h, 16777619);
    h ^= (v >>> 8) & 0xff; h = Math.imul(h, 16777619);
  };
  mix(p.W); mix(p.H);
  for (const c of p.rows) for (const v of c) mix(v + 1);
  for (const c of p.cols) for (const v of c) mix(v + 1);
  return h >>> 0;
}
function writeSolution(outDir, id, s) {
  const lines = [];
  for (let y = 0; y < s.H; y++) {
    let row = '';
    for (let x = 0; x < s.W; x++) row += s.g[y * s.W + x] === 1 ? '#' : '.';
    lines.push(row);
  }
  writeFileSync(join(outDir, id, 'solution.txt'), lines.join('\n') + '\n');
}

function main() {
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const ids = readdirSync(inDir).filter((d) => {
    try { readFileSync(join(inDir, d, 'puzzle.txt')); return true; } catch { return false; }
  }).sort();
  const puzzles = [];
  for (const id of ids) {
    const p = parsePuzzle(readFileSync(join(inDir, id, 'puzzle.txt'), 'utf8'));
    puzzles.push({ id, ...p });
    const dir = join(outDir, id);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, 'solution.txt'), ('.'.repeat(p.W) + '\n').repeat(p.H));
  }
  // Smallest area first; leftover budget flows to the big ones.
  puzzles.sort((a, b) => (a.W * a.H - b.W * b.H) || (a.id < b.id ? -1 : 1));
  let totalArea = 0;
  for (const p of puzzles) totalArea += p.W * p.H;
  let GWORK = 0;
  const failed = [];
  for (const p of puzzles) {
    const s = makeSolver(p.W, p.H, p.rows, p.cols);
    s.work = GWORK;
    s.seed = hashPuzzle(p);
    const area = p.W * p.H;
    let alloc = Math.floor((TOTAL_WORK - GWORK) * area / totalArea);
    if (alloc < MIN_PER) alloc = Math.min(MIN_PER, TOTAL_WORK - GWORK);
    if (alloc <= 0) alloc = TOTAL_WORK - GWORK;
    const budget = GWORK + alloc;
    const res = solvePuzzle(s, budget);
    GWORK = s.work;
    totalArea -= area;
    const ok = res === 'solved' && s.unk === 0 && verifyGrid(s);
    if (ok) writeSolution(outDir, p.id, s);
    else failed.push({ p, s });
    console.error(`${p.id} ${p.W}x${p.H} unkLine=${s.unkAfterLine} unkProbe=${s.unkAfterProbe} unk=${s.unk} nodes=${s.nodes} restarts=${s.restartIdx - 1} work=${s.work} ${res} ${ok ? 'SOLVED' : 'FAIL'}`);
    if (TOTAL_WORK - GWORK <= 0) break;
  }
  // Second pass: failed puzzles share the leftover budget, fresh restarts.
  if (failed.length > 0 && TOTAL_WORK - GWORK > 0) {
    const per = Math.floor((TOTAL_WORK - GWORK) / failed.length);
    for (const { p, s } of failed) {
      const budget = GWORK + per;
      const res = solvePuzzle(s, budget);
      GWORK = s.work;
      const ok = res === 'solved' && s.unk === 0 && verifyGrid(s);
      if (ok) writeSolution(outDir, p.id, s);
      console.error(`${p.id} pass2 ${p.W}x${p.H} unkLine=${s.unkAfterLine} unkProbe=${s.unkAfterProbe} unk=${s.unk} nodes=${s.nodes} restarts=${s.restartIdx - 1} work=${s.work} ${res} ${ok ? 'SOLVED' : 'FAIL'}`);
      if (TOTAL_WORK - GWORK <= 0) break;
    }
  }
}

main();
