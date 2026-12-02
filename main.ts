// Nonogram solver — vocaine entry, nonogram-solver-01-run-20261202.
// Approach: exact boolean-DP line solver (forced cells via canFill/canEmpty
// reachability, no counting), worklist propagation, then DFS branching on the
// line with fewest consistent placements. Deterministic: budgets are counted
// in work units, never wall-clock; no randomness, no environment reads.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Deterministic work budgets (counts, not time).
const GLOBAL_NODE_BUDGET = 80000;
const PER_PUZZLE_NODE_BUDGET = 20000;
const GLOBAL_PROBE_BUDGET = 250000;
const PER_PUZZLE_PROBE_BUDGET = 60000;
const PLACEMENT_CAP = 96;

let globalNodes = 0;
let globalProbes = 0;

function parsePuzzle(text) {
  const raw = text.split('\n');
  const [W, H] = raw[0].trim().split(/\s+/).map(Number);
  const rows = [];
  const cols = [];
  let k = 1;
  for (let r = 0; r < H; r++, k++) {
    const s = (raw[k] ?? '').trim();
    rows.push(s === '' ? [] : s.split(/\s+/).map(Number));
  }
  for (let c = 0; c < W; c++, k++) {
    const s = (raw[k] ?? '').trim();
    cols.push(s === '' ? [] : s.split(/\s+/).map(Number));
  }
  return { W, H, rows, cols };
}

// ---- Boolean DP line solver (prefix-sum accelerated) --------------------
// st: Int8Array of 0 unknown / 1 filled / 2 empty, length n.
// clue: array of block lengths.
// Returns null on contradiction, else an array of [index, value] forced cells.
// Buffers are module-level and reused (lineSolve is never re-entered).
const MAXN = 128;
const MAXK = 80;
const STRIDE = MAXN + 1;
const prefBuf = new Uint8Array((MAXK + 1) * STRIDE);
const suffBuf = new Uint8Array((MAXK + 1) * STRIDE);
const preE = new Int16Array(STRIDE);
const preF = new Int16Array(STRIDE);
function lineSolve(st, clue) {
  const n = st.length;
  const k = clue.length;
  const pref = prefBuf;
  const suff = suffBuf;
  const P = (j, i) => pref[j * STRIDE + i];
  const S = (j, i) => suff[j * STRIDE + i];
  preE[0] = 0;
  preF[0] = 0;
  for (let i = 0; i < n; i++) {
    preE[i + 1] = preE[i] + (st[i] === 2 ? 1 : 0);
    preF[i + 1] = preF[i] + (st[i] === 1 ? 1 : 0);
  }
  pref[0] = 1;
  for (let i = 1; i <= n; i++) pref[i] = (st[i - 1] !== 1 && pref[i - 1]) ? 1 : 0;
  for (let j = 1; j <= k; j++) pref[j * STRIDE] = 0; // no blocks fit in 0 cells
  for (let j = 0; j < k; j++) suff[j * STRIDE + n] = 0; // blocks left, no cells left
  for (let j = 1; j <= k; j++) {
    const L = clue[j - 1];
    for (let i = 1; i <= n; i++) {
      let v = 0;
      if (st[i - 1] !== 1 && P(j, i - 1)) v = 1;
      if (!v && i >= L && preE[i] - preE[i - L] === 0) {
        if (i - L === 0) { if (P(j - 1, 0)) v = 1; }
        else if (st[i - L - 1] !== 1 && P(j - 1, i - L - 1)) v = 1;
      }
      pref[j * STRIDE + i] = v;
    }
  }
  if (!P(k, n)) return null;
  suff[k * STRIDE + n] = 1;
  for (let i = n - 1; i >= 0; i--) suff[k * STRIDE + i] = (st[i] !== 1 && S(k, i + 1)) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const L = clue[j];
    for (let i = n - 1; i >= 0; i--) {
      let v = 0;
      if (st[i] !== 1 && S(j, i + 1)) v = 1;
      if (!v && i + L <= n && preE[i + L] - preE[i] === 0) {
        const after = i + L;
        if (after === n) { if (S(j + 1, n)) v = 1; }
        else if (st[after] !== 1 && S(j + 1, after + 1)) v = 1;
      }
      suff[j * STRIDE + i] = v;
    }
  }
  const forced = [];
  for (let p = 0; p < n; p++) {
    if (st[p] !== 0) continue;
    let canEmpty = 0;
    if (st[p] !== 1) {
      for (let j = 0; j <= k; j++) {
        if (P(j, p) && S(j, p + 1)) { canEmpty = 1; break; }
      }
    }
    let canFill = 0;
    for (let j = 0; j < k && !canFill; j++) {
      const L = clue[j];
      const sMin = Math.max(0, p - L + 1);
      const sMax = Math.min(p, n - L);
      for (let s = sMin; s <= sMax; s++) {
        if (preE[s + L] - preE[s] !== 0) continue;
        if (s > 0 && st[s - 1] === 1) continue;
        if (s + L < n && st[s + L] === 1) continue;
        const pre = s === 0 ? P(j, 0) : P(j, s - 1);
        const suf = s + L === n ? S(j + 1, n) : S(j + 1, s + L + 1);
        if (pre && suf) { canFill = 1; break; }
      }
    }
    if (canFill && !canEmpty) forced.push([p, 1]);
    else if (canEmpty && !canFill) forced.push([p, 2]);
    else if (!canFill && !canEmpty) return null;
  }
  return forced;
}

// ---- Placement enumeration (for branching) -------------------------------
// Returns an array of placements (each an Int8Array of 1/2 of length n),
// or null when the count exceeds cap.
function enumeratePlacements(st, clue, cap) {
  const n = st.length;
  const k = clue.length;
  const out = [];
  const cur = new Int8Array(n).fill(2);
  let over = false;
  // minimum cells needed from block j onward (blocks + mandatory gaps)
  const need = new Int16Array(k + 1);
  for (let j = k - 1; j >= 0; j--) need[j] = need[j + 1] + clue[j] + (j + 1 < k ? 1 : 0);
  function rec(j, minPos) {
    if (over) return;
    if (j === k) {
      // all remaining cells must be empty-compatible
      for (let p = minPos; p < n; p++) if (st[p] === 1) return;
      out.push(Int8Array.from(cur));
      if (out.length > cap) over = true;
      return;
    }
    const L = clue[j];
    const maxStart = n - need[j];
    for (let s = minPos; s <= maxStart; s++) {
      let ok = 1;
      for (let q = s; q < s + L; q++) if (st[q] === 2) { ok = 0; break; }
      if (!ok) continue;
      if (s > 0 && st[s - 1] === 1) continue;
      if (s + L < n && st[s + L] === 1) continue;
      // cells before s (from minPos) must be empty-compatible
      let okPre = 1;
      for (let q = minPos; q < s; q++) if (st[q] === 1) { okPre = 0; break; }
      if (!okPre) continue;
      for (let q = s; q < s + L; q++) cur[q] = 1;
      rec(j + 1, s + L + 1);
      for (let q = s; q < s + L; q++) cur[q] = 2;
      if (over) return;
      // if cell s is forced filled, no later start can work for this block
      if (st[s] === 1) break;
    }
  }
  rec(0, 0);
  return over ? null : out;
}

// ---- Propagation ----------------------------------------------------------
class Solver {
  constructor(puz) {
    this.W = puz.W;
    this.H = puz.H;
    this.rows = puz.rows;
    this.cols = puz.cols;
    this.grid = new Int8Array(puz.W * puz.H);
    this.scratch = new Int8Array(Math.max(puz.W, puz.H));
    this.failed = new Set();
    this.nodes = 0;
    this.probes = 0;
  }

  lineState(isRow, idx) {
    const s = this.scratch;
    if (isRow) {
      const base = idx * this.W;
      for (let c = 0; c < this.W; c++) s[c] = this.grid[base + c];
      return this.W;
    }
    for (let r = 0; r < this.H; r++) s[r] = this.grid[r * this.W + idx];
    return this.H;
  }

  // Propagate to fixpoint. dirty: line ids to seed the worklist (null = all).
  // Returns 0 contradiction, 1 ok, 2 solved.
  propagate(dirty) {
    const { W, H, grid } = this;
    const total = H + W;
    const queue = [];
    const inQ = new Uint8Array(total);
    const seed = dirty === null ? null : dirty;
    if (seed === null) {
      for (let i = 0; i < total; i++) { queue.push(i); inQ[i] = 1; }
    } else {
      for (const i of seed) if (!inQ[i]) { queue.push(i); inQ[i] = 1; }
    }
    let unknown = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === 0) unknown++;
    let head = 0;
    while (head < queue.length) {
      const id = queue[head++];
      inQ[id] = 0;
      const isRow = id < H;
      const idx = isRow ? id : id - H;
      const n = this.lineState(isRow, idx);
      const st = this.scratch.subarray(0, n);
      const clue = isRow ? this.rows[idx] : this.cols[idx];
      const forced = lineSolve(st, clue);
      if (forced === null) return 0;
      for (const [p, v] of forced) {
        const gi = isRow ? idx * W + p : p * W + idx;
        if (grid[gi] === 0) {
          grid[gi] = v;
          unknown--;
          const other = isRow ? H + p : p;
          if (!inQ[other]) { queue.push(other); inQ[other] = 1; }
        }
      }
    }
    return unknown === 0 ? 2 : 1;
  }

  key() {
    // Two independent 32-bit hashes over the grid bytes (collision odds negligible).
    let h1 = 2166136261;
    let h2 = 5381;
    for (let i = 0; i < this.grid.length; i++) {
      const b = this.grid[i] + 1;
      h1 = Math.imul(h1 ^ b, 16777619);
      h2 = ((h2 * 33) ^ b) | 0;
    }
    return (h1 >>> 0) + ':' + (h2 >>> 0);
  }

  // Pick the unsolved line with fewest consistent placements (<= cap).
  // Returns { line, placements } or null.
  pickBranchLine() {
    const cands = [];
    for (let id = 0; id < this.H + this.W; id++) {
      const isRow = id < this.H;
      const idx = isRow ? id : id - this.H;
      const n = this.lineState(isRow, idx);
      let unk = 0;
      for (let p = 0; p < n; p++) if (this.scratch[p] === 0) unk++;
      if (unk > 0) cands.push({ isRow, idx, n, unk });
    }
    cands.sort((a, b) => a.unk - b.unk);
    let bestLine = null;
    let bestPlacements = null;
    for (let ci = 0; ci < cands.length && ci < 8; ci++) {
      const c = cands[ci];
      this.lineState(c.isRow, c.idx);
      const st = Int8Array.from(this.scratch.subarray(0, c.n));
      const clue = c.isRow ? this.rows[c.idx] : this.cols[c.idx];
      const pls = enumeratePlacements(st, clue, PLACEMENT_CAP);
      if (pls === null || pls.length <= 1) continue;
      if (bestPlacements === null || pls.length < bestPlacements.length) {
        bestPlacements = pls;
        bestLine = c;
        if (pls.length === 2) break;
      }
    }
    return bestLine === null ? null : { line: bestLine, placements: bestPlacements };
  }

  // Probe one cell: try both values with full propagation on clones.
  // Returns { status, grid } where status is 'ok' (propagated fine),
  // 'bad' (contradiction), and grid is the clone's grid when ok.
  probeCell(r, c, v) {
    this.probes++;
    globalProbes++;
    const s = new Solver({ W: this.W, H: this.H, rows: this.rows, cols: this.cols });
    s.grid = this.grid.slice();
    s.grid[r * this.W + c] = v;
    const pr = s.propagate([r, this.H + c]);
    return pr === 0 ? { status: 'bad', grid: null } : { status: 'ok', grid: s.grid };
  }

  // Full probing to fixpoint: probe every unknown cell, apply one-sided
  // contradictions and two-sided consensus forces immediately, repeat.
  // Returns 'solved' | 'stalled' | 'budget' | 'contradiction'.
  fullProbe(maxPasses) {
    for (let pass = 0; pass < maxPasses; pass++) {
      let changed = false;
      for (let gi = 0; gi < this.grid.length; gi++) {
        if (this.grid[gi] !== 0) continue;
        if (this.probes >= PER_PUZZLE_PROBE_BUDGET || globalProbes >= GLOBAL_PROBE_BUDGET) return 'budget';
        const r = (gi / this.W) | 0;
        const c = gi % this.W;
        const a = this.probeCell(r, c, 1);
        const b = this.probeCell(r, c, 2);
        if (a.status === 'bad' && b.status === 'bad') return 'contradiction';
        const toApply = [];
        if (a.status === 'bad') toApply.push([gi, 2]);
        else if (b.status === 'bad') toApply.push([gi, 1]);
        else {
          for (let i = 0; i < this.grid.length; i++) {
            if (this.grid[i] === 0 && a.grid[i] !== 0 && a.grid[i] === b.grid[i]) toApply.push([i, a.grid[i]]);
          }
        }
        if (toApply.length > 0) {
          changed = true;
          const dirty = [];
          for (const [i, v] of toApply) {
            this.grid[i] = v;
            dirty.push((i / this.W) | 0, this.H + (i % this.W));
          }
          const pr = this.propagate(dirty);
          if (pr === 0) return 'contradiction';
          if (pr === 2) return 'solved';
        }
      }
      if (!changed) return 'stalled';
    }
    return 'stalled';
  }

  // One probing round. Candidate cells come from the lines with fewest
  // unknown cells (tightest lines) — placement counts are useless here
  // because loose lines have far more placements than any cap.
  // Probes up to 6 cells, collecting every consensus force from all of them
  // and picking the most constraining viable cell to branch on.
  // Returns null on contradiction, { forced: [[r,c,v],...] } when cells were
  // forced, or { cell: [r,c] } naming the best cell to branch on.
  probeOnce() {
    const cands = [];
    for (let id = 0; id < this.H + this.W; id++) {
      const isRow = id < this.H;
      const idx = isRow ? id : id - this.H;
      const n = this.lineState(isRow, idx);
      let unk = 0;
      for (let p = 0; p < n; p++) if (this.scratch[p] === 0) unk++;
      if (unk > 0) cands.push({ isRow, idx, n, unk });
    }
    if (cands.length === 0) return { cell: null };
    cands.sort((a, b) => a.unk - b.unk);
    const cells = [];
    for (let ci = 0; ci < cands.length && cells.length < 12; ci++) {
      const c = cands[ci];
      const perLine = ci < 2 ? 3 : 2;
      let taken = 0;
      if (c.isRow) {
        const base = c.idx * this.W;
        for (let p = 0; p < this.W && taken < perLine; p++) {
          if (this.grid[base + p] === 0) { cells.push([c.idx, p]); taken++; }
        }
      } else {
        for (let p = 0; p < this.H && taken < perLine; p++) {
          if (this.grid[p * this.W + c.idx] === 0) { cells.push([p, c.idx]); taken++; }
        }
      }
    }
    const forcedMap = new Map();
    let bestCell = null;
    let bestScore = -1;
    for (const [r, c] of cells) {
      globalNodes += 2;
      const a = this.probeCell(r, c, 1);
      const b = this.probeCell(r, c, 2);
      if (a.status === 'bad' && b.status === 'bad') return null;
      if (a.status === 'bad') return { forced: [[r, c, 2]] };
      if (b.status === 'bad') return { forced: [[r, c, 1]] };
      // Consensus: cells forced to the same value under both branches.
      let derivedA = 0;
      let derivedB = 0;
      for (let i = 0; i < this.grid.length; i++) {
        if (this.grid[i] !== 0) continue;
        if (a.grid[i] !== 0) derivedA++;
        if (b.grid[i] !== 0) derivedB++;
        if (a.grid[i] !== 0 && a.grid[i] === b.grid[i]) {
          forcedMap.set(i, a.grid[i]);
        }
      }
      const score = derivedA + derivedB;
      if (score > bestScore) { bestScore = score; bestCell = [r, c]; }
    }
    if (forcedMap.size > 0) {
      const forced = [];
      for (const [i, v] of forcedMap) forced.push([(i / this.W) | 0, i % this.W, v]);
      return { forced };
    }
    return { cell: bestCell };
  }

  // Lookahead: apply each placement to a clone, propagate, and rank by
  // remaining unknowns (contradictions dropped). Returns ranked clone grids.
  rankPlacements(line, placements) {
    const ranked = [];
    for (const pl of placements) {
      const s = new Solver({ W: this.W, H: this.H, rows: this.rows, cols: this.cols });
      s.grid = this.grid.slice();
      const perp = [];
      if (line.isRow) {
        const base = line.idx * this.W;
        for (let c = 0; c < this.W; c++) { s.grid[base + c] = pl[c]; perp.push(this.H + c); }
      } else {
        for (let r = 0; r < this.H; r++) { s.grid[r * this.W + line.idx] = pl[r]; perp.push(r); }
      }
      globalNodes++;
      const pr = s.propagate(perp);
      if (pr === 0) continue;
      let unk = 0;
      for (let i = 0; i < s.grid.length; i++) if (s.grid[i] === 0) unk++;
      ranked.push({ grid: s.grid, unk, solved: pr === 2 });
    }
    ranked.sort((a, b) => a.unk - b.unk);
    return ranked;
  }

  search(dirty) {
    this.nodes++;
    globalNodes++;
    if (this.nodes > PER_PUZZLE_NODE_BUDGET || globalNodes > GLOBAL_NODE_BUDGET) return null;
    let pr = this.propagate(dirty);
    if (pr === 0) return null;
    if (pr === 2) return this.grid;
    const k = this.key();
    if (this.failed.has(k)) return null;
    // Probing loop: force whatever probing proves, up to a few rounds.
    let branchCell = null;
    for (let round = 0; round < 4; round++) {
      const pb = this.probeOnce();
      if (pb === null) return null;
      if (pb.forced) {
        const dirty2 = [];
        for (const [r, c, v] of pb.forced) {
          this.grid[r * this.W + c] = v;
          dirty2.push(r, this.H + c);
        }
        pr = this.propagate(dirty2);
        if (pr === 0) return null;
        if (pr === 2) return this.grid;
        continue;
      }
      branchCell = pb.cell;
      break;
    }
    if (branchCell !== null) {
      const [r, c] = branchCell;
      const gi = r * this.W + c;
      for (const v of [1, 2]) {
        const saved = this.grid.slice();
        this.grid[gi] = v;
        const res = this.search([r, this.H + c]);
        if (res !== null) return res;
        this.grid = saved;
      }
      this.failed.add(k);
      return null;
    }
    const pick = this.pickBranchLine();
    if (pick === null) {
      let gi = -1;
      for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === 0) { gi = i; break; }
      if (gi < 0) return this.grid;
      const r = (gi / this.W) | 0;
      const cc = gi % this.W;
      for (const v of [1, 2]) {
        const saved = this.grid.slice();
        this.grid[gi] = v;
        const res = this.search([r, this.H + cc]);
        if (res !== null) return res;
        this.grid = saved;
      }
      this.failed.add(k);
      return null;
    }
    const { line: bestLine, placements: bestPlacements } = pick;
    // With few placements, rank them by lookahead before recursing.
    if (bestPlacements.length <= 8) {
      const ranked = this.rankPlacements(bestLine, bestPlacements);
      for (const cand of ranked) {
        if (cand.solved) return cand.grid;
        const saved = this.grid;
        this.grid = cand.grid;
        const res = this.search([]);
        if (res !== null) return res;
        this.grid = saved;
      }
      this.failed.add(k);
      return null;
    }
    for (const pl of bestPlacements) {
      const saved = this.grid.slice();
      const perp = [];
      if (bestLine.isRow) {
        const base = bestLine.idx * this.W;
        for (let c = 0; c < this.W; c++) { this.grid[base + c] = pl[c]; perp.push(this.H + c); }
      } else {
        for (let r = 0; r < this.H; r++) { this.grid[r * this.W + bestLine.idx] = pl[r]; perp.push(r); }
      }
      const res = this.search(perp);
      if (res !== null) return res;
      this.grid = saved;
    }
    this.failed.add(k);
    return null;
  }

  solve() {
    const pr0 = this.propagate(null);
    if (pr0 !== 1) return this.grid; // solved (2) or contradictory (0, impossible)
    const fp = this.fullProbe(30);
    if (fp === 'solved') return this.grid;
    // When full probing stalls with a huge remainder, DFS cannot finish it
    // in any affordable budget (verified on practice i007-i010): skip it.
    let unk = 0;
    for (let i = 0; i < this.grid.length; i++) if (this.grid[i] === 0) unk++;
    if (unk > 800) return this.grid;
    const r = this.search([]);
    return r !== null ? r : this.grid;
  }
}

function gridToText(grid, W, H) {
  const lines = [];
  for (let r = 0; r < H; r++) {
    let s = '';
    for (let c = 0; c < W; c++) s += grid[r * W + c] === 1 ? '#' : '.';
    lines.push(s);
  }
  return lines.join('\n') + '\n';
}

const ids = readdirSync(I).sort();
const jobs = [];
for (const id of ids) {
  const puz = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
  jobs.push({ id, puz, size: puz.W * puz.H });
}
jobs.sort((a, b) => a.size - b.size);
for (const { id, puz } of jobs) {
  const solver = new Solver(puz);
  const grid = solver.solve();
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), gridToText(grid, puz.W, puz.H));
}
