// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Written fresh for this bounty. Exact DP line solving (every line solved
// exactly, to the cells forced in all of its placements), propagation to a
// fixed point, full probing (each unknown cell tried both ways; a value that
// contradicts is ruled out, and cells both trials agree on are forced), then
// depth-first search. Every puzzle the generator keeps is one line solving
// alone cannot finish, so probing and search are essential.
// Deterministic: budgets are counted in work units (line solves); the wall
// clock is never read, so two executions write the same bytes.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

// Work budgets, in line-solve calls, per puzzle. Tuned so a 10-puzzle set
// finishes well inside the 60 s wall even on a slow grader machine.
const WORK_PER_PUZZLE = 100000;
const PROBE_WORK_PER_PUZZLE = 60000;
const MAX_DEPTH = 1000;

function makeSolver(W, H, rows, cols) {
  let maxK = 0;
  for (const c of rows) if (c.length > maxK) maxK = c.length;
  for (const c of cols) if (c.length > maxK) maxK = c.length;
  const maxN = Math.max(W, H);
  const cap = (maxN + 1) * (maxK + 1);
  return {
    W, H, rows, cols,
    pre: new Uint8Array(cap), suf: new Uint8Array(cap),
    emp: new Int32Array(maxN + 1), fd: new Int32Array(maxN + 1),
    line: new Int8Array(maxN),
    queue: new Int32Array(H + W + W * H + 16), inQ: new Uint8Array(H + W),
    ru: new Int32Array(H), cu: new Int32Array(W),
    changed: new Int32Array(W * H), changedN: 0,
    chA: new Int32Array(W * H), chAn: 0, chB: new Int32Array(W * H), chBn: 0,
    gA: new Int8Array(W * H), gB: new Int8Array(W * H),
    work: 0, budget: WORK_PER_PUZZLE, probeBudget: PROBE_WORK_PER_PUZZLE,
    nodes: 0,
  };
}

// Solve one line exactly. L is an Int8Array of UNKNOWN/EMPTY/FILLED, clue the
// block lengths. Deduces every cell forced in all placements consistent with
// the known cells. Returns -1 on contradiction, 0 for no change, 1 if a cell
// was fixed. Two DP tables, both exact:
//   pre[i][j]: blocks 0..j-1 fit in the first i cells
//   suf[i][j]: blocks j..k-1 fit in cells i..n-1
// A cell can be filled when some placement covers it (gap cells checked
// inline); it can be empty when some split of the blocks leaves it out.
function lineSolve(S, L, clue) {
  const n = L.length, k = clue.length, K = k + 1;
  const pre = S.pre, suf = S.suf, emp = S.emp, fd = S.fd;
  emp[0] = 0;
  for (let i = 0; i < n; i++) emp[i + 1] = emp[i] + (L[i] === EMPTY ? 1 : 0);
  const free = (s, len) => emp[s + len] - emp[s] === 0;

  pre[0] = 1;
  for (let j = 1; j <= k; j++) pre[j] = 0;
  for (let i = 1; i <= n; i++) {
    pre[i * K] = pre[(i - 1) * K] && L[i - 1] !== FILLED ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      let v = 0;
      if (L[i - 1] !== FILLED && pre[(i - 1) * K + j]) v = 1;
      else {
        const len = clue[j - 1], s = i - len;
        if (s >= 0 && free(s, len)) {
          if (s === 0) v = pre[j - 1] ? 1 : 0;
          else if (L[s - 1] !== FILLED && pre[(s - 1) * K + (j - 1)]) v = 1;
        }
      }
      pre[i * K + j] = v;
    }
  }
  if (!pre[n * K + k]) return -1;

  for (let j = 0; j < k; j++) suf[n * K + j] = 0;
  suf[n * K + k] = 1;
  for (let i = n - 1; i >= 0; i--) {
    suf[i * K + k] = suf[(i + 1) * K + k] && L[i] !== FILLED ? 1 : 0;
    for (let j = k - 1; j >= 0; j--) {
      let v = 0;
      if (L[i] !== FILLED && suf[(i + 1) * K + j]) v = 1;
      else {
        const len = clue[j], e = i + len;
        if (e <= n && free(i, len)) {
          if (e === n) v = suf[n * K + (j + 1)] ? 1 : 0;
          else if (L[e] !== FILLED && suf[(e + 1) * K + (j + 1)]) v = 1;
        }
      }
      suf[i * K + j] = v;
    }
  }

  // Cells some placement fills: mark every valid block placement's range.
  for (let i = 0; i <= n; i++) fd[i] = 0;
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= n; s++) {
      if (!free(s, len)) continue;
      const left = j === 0 ? pre[s * K] : s >= 1 && L[s - 1] !== FILLED && pre[(s - 1) * K + j];
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? suf[e * K + k] : e < n && L[e] !== FILLED && suf[(e + 1) * K + (j + 1)];
      if (!right) continue;
      fd[s]++;
      fd[e]--;
    }
  }

  let changed = 0, run = 0;
  for (let x = 0; x < n; x++) {
    run += fd[x];
    const canFill = run > 0;
    let canEmpty = false;
    if (L[x] !== FILLED) {
      for (let j = 0; j <= k; j++) {
        if (pre[x * K + j] && suf[(x + 1) * K + j]) { canEmpty = true; break; }
      }
    }
    if (L[x] === FILLED) {
      if (!canFill) return -1;
    } else if (L[x] === EMPTY) {
      if (!canEmpty) return -1;
    } else {
      if (!canFill && !canEmpty) return -1;
      if (!canFill) { L[x] = EMPTY; changed++; }
      else if (!canEmpty) { L[x] = FILLED; changed++; }
    }
  }
  return changed ? 1 : 0;
}

// A fully known line either matches its clue or contradicts it.
function verifyLine(L, clue) {
  let bi = 0, run = 0;
  for (let i = 0; i < L.length; i++) {
    if (L[i] === FILLED) run++;
    else if (run > 0) {
      if (bi >= clue.length || clue[bi] !== run) return false;
      bi++;
      run = 0;
    }
  }
  if (run > 0) {
    if (bi >= clue.length || clue[bi] !== run) return false;
    bi++;
  }
  return bi === clue.length;
}

// Propagate line solving to a fixed point. init is null (queue every line) or
// an array of line ids to start from (a grid already at a fixed point except
// those lines). Records every cell fixed into S.changed. Returns 1 solved,
// 0 stuck with unknowns left, -1 contradiction.
function propagate(S, grid, init) {
  const { W, H } = S;
  const q = S.queue, inQ = S.inQ;
  inQ.fill(0);
  S.changedN = 0;
  let head = 0, tail = 0;
  if (init === null) {
    for (let i = 0; i < H + W; i++) { q[tail++] = i; inQ[i] = 1; }
  } else {
    for (const id of init) {
      if (!inQ[id]) { q[tail++] = id; inQ[id] = 1; }
    }
  }
  while (head < tail) {
    const id = q[head++];
    inQ[id] = 0;
    const isRow = id < H;
    const n = isRow ? W : H;
    const clue = isRow ? S.rows[id] : S.cols[id - H];
    const L = S.line;
    if (isRow) {
      for (let x = 0; x < W; x++) L[x] = grid[id * W + x];
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) L[y] = grid[y * W + x];
    }
    // A line with no unknown cell cannot change; it only needs verifying.
    let hasUnknown = false;
    for (let i = 0; i < n; i++) if (L[i] === UNKNOWN) { hasUnknown = true; break; }
    if (!hasUnknown) {
      if (!verifyLine(L.subarray(0, n), clue)) return -1;
      continue;
    }
    S.work++;
    const r = lineSolve(S, L.subarray(0, n), clue);
    if (r === -1) return -1;
    if (r === 1) {
      if (isRow) {
        for (let x = 0; x < W; x++) {
          if (grid[id * W + x] !== L[x]) {
            grid[id * W + x] = L[x];
            S.changed[S.changedN++] = id * W + x;
            const cid = H + x;
            if (!inQ[cid]) { q[tail++] = cid; inQ[cid] = 1; }
          }
        }
      } else {
        const x = id - H;
        for (let y = 0; y < H; y++) {
          if (grid[y * W + x] !== L[y]) {
            grid[y * W + x] = L[y];
            S.changed[S.changedN++] = y * W + x;
            if (!inQ[y]) { q[tail++] = y; inQ[y] = 1; }
          }
        }
      }
    }
  }
  for (let i = 0; i < W * H; i++) if (grid[i] === UNKNOWN) return 0;
  return 1;
}

// Unknown cells ordered by how constrained their lines are (fewest unknowns
// in row plus column first), lowest index on ties.
function unknownCells(S, grid) {
  const { W, H } = S;
  const ru = S.ru, cu = S.cu;
  ru.fill(0);
  cu.fill(0);
  const cells = [];
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { ru[y]++; cu[x]++; cells.push(y * W + x); }
    }
  }
  cells.sort((a, b) => {
    const sa = ru[(a / W) | 0] + cu[a % W];
    const sb = ru[(b / W) | 0] + cu[b % W];
    return sa - sb || a - b;
  });
  return cells;
}

// Full probing: every unknown cell tried filled and empty, on copies. A value
// whose trial contradicts is ruled out (the other trial's whole grid is
// adopted); cells both trials agree on are forced. Repeats passes until one
// moves nothing. Returns 1 solved, 0 stuck, -1 contradiction.
function probe(S, grid) {
  const { W, H } = S;
  let r = propagate(S, grid, null);
  if (r !== 0) return r;
  for (let pass = 0; ; pass++) {
    if (S.work >= S.probeBudget) return 0;
    const cells = unknownCells(S, grid);
    if (cells.length === 0) return 1;
    let moved = false;
    for (const cell of cells) {
      if (grid[cell] !== UNKNOWN) continue;
      if (S.work >= S.probeBudget) return 0;
      const y = (cell / W) | 0, x = cell % W;
      const gA = S.gA;
      gA.set(grid);
      gA[cell] = FILLED;
      const rA = propagate(S, gA, [y, H + x]);
      if (rA === 1) { grid.set(gA); return 1; }
      S.chA.set(S.changed.subarray(0, S.changedN));
      S.chAn = S.changedN;
      const gB = S.gB;
      gB.set(grid);
      gB[cell] = EMPTY;
      const rB = propagate(S, gB, [y, H + x]);
      if (rB === 1) { grid.set(gB); return 1; }
      S.chB.set(S.changed.subarray(0, S.changedN));
      S.chBn = S.changedN;
      if (rA === -1 && rB === -1) return -1;
      if (rA === -1) { grid.set(gB); moved = true; continue; }
      if (rB === -1) { grid.set(gA); moved = true; continue; }
      // Agreement: cells both trials fixed to the same value.
      let agreed = false;
      for (let i = 0; i < S.chAn; i++) {
        const c = S.chA[i];
        if (grid[c] === UNKNOWN && gB[c] === gA[c]) { grid[c] = gA[c]; agreed = true; }
      }
      for (let i = 0; i < S.chBn; i++) {
        const c = S.chB[i];
        if (grid[c] === UNKNOWN && gA[c] === gB[c]) { grid[c] = gA[c]; agreed = true; }
      }
      if (agreed) {
        const r2 = propagate(S, grid, null);
        if (r2 !== 0) return r2;
        moved = true;
      }
    }
    if (!moved) return 0;
  }
}

// The unknown cell in the most constrained line (fewest unknowns in its row
// plus its column), lowest index on ties.
function pickBranch(S, grid) {
  const { W, H } = S;
  const ru = S.ru, cu = S.cu;
  ru.fill(0);
  cu.fill(0);
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] === UNKNOWN) { ru[y]++; cu[x]++; }
    }
  }
  let best = -1, bestScore = Infinity;
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) {
      if (grid[y * W + x] !== UNKNOWN) continue;
      const s = ru[y] + cu[x];
      if (s < bestScore) { bestScore = s; best = y * W + x; }
    }
  }
  return best;
}

function search(S, grid, depth, init) {
  const r = propagate(S, grid, init);
  if (r === -1) return false;
  if (r === 1) return true;
  if (S.work >= S.budget || depth >= MAX_DEPTH) return false;
  const cell = pickBranch(S, grid);
  if (cell < 0) return true;
  S.nodes++;
  const { W, H } = S;
  const y = (cell / W) | 0, x = cell % W;
  let sum = 0;
  for (const c of S.rows[y]) sum += c;
  const first = sum * 2 >= W ? FILLED : EMPTY;
  for (let t = 0; t < 2; t++) {
    const v = t === 0 ? first : 1 - first;
    const g2 = grid.slice();
    g2[cell] = v;
    if (search(S, g2, depth + 1, [y, H + x])) { grid.set(g2); return true; }
    if (S.work >= S.budget) return false;
  }
  return false;
}

function solvePuzzle(S) {
  const { W, H } = S;
  const grid = new Int8Array(W * H).fill(UNKNOWN);
  S.work = 0;
  const r = probe(S, grid);
  if (r === 1) return grid;
  if (r === 0) {
    if (search(S, grid, 0, null)) return grid;
  }
  // Unsolved within budget: a valid-format answer that earns nothing.
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) grid[i] = EMPTY;
  return grid;
}

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
  const lines = readFileSync(join(I, id, 'puzzle.txt'), 'utf8').trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(/\s+/).map(Number));
  const rows = lines.slice(1, 1 + H).map(clue);
  const cols = lines.slice(1 + H, 1 + H + W).map(clue);
  const S = makeSolver(W, H, rows, cols);
  const grid = solvePuzzle(S);
  const out = [];
  for (let y = 0; y < H; y++) {
    let row = '';
    for (let x = 0; x < W; x++) row += grid[y * W + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
