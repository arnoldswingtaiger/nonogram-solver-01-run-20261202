// Nonogram solver for the make.fun "Build the best nonogram solver" bounty.
//
// Approach, in brief:
//   1. A line solver works out, for one row or column, which cells are the
//      same in every placement of its clue that fits what is already known.
//      It does this with two small dynamic programs (one reading the line
//      from the left, one from the right) instead of listing placements, so
//      even a 70-cell line with many blocks stays cheap.
//   2. A propagator runs that line solver over every row and column until
//      nothing changes any more. The generator guarantees this alone never
//      finishes a puzzle, so:
//   3. A backtracking search branches on the undecided line with the fewest
//      unknown cells, trying each of its placements in turn (or, when a line
//      has very many placements, trying both values of one of its cells,
//      majority value first), re-propagating after every choice and undoing
//      the choice on a contradiction. Any grid that satisfies every clue
//      counts, so the search stops at the first complete grid it finds.
//      If the first dive spends its budget without an answer, the search
//      restarts from the probed grid with the choices shuffled by a fixed
//      deterministic seed, since a puzzle whose first dive goes wrong can
//      still fall quickly to a different dive.
//   4. The search is bounded by a fixed amount of work (counted in search
//      nodes and in line solves, never by the clock), so two runs always
//      write the same bytes. Puzzles are attempted smallest first, so the
//      cheap points are banked before the big 60-70 puzzles take the bulk
//      of the effort. A puzzle whose budget runs out still gets a
//      well-formed answer file (unknown cells written as empty), so the
//      entry always passes the "every instance answered" gate.
//
// Plain JavaScript in a .ts file: Node 22 runs it as-is.

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

// Work accounting: every line solve, anywhere in the run, counts one unit
// of work. The whole set shares one cap, so the program always finishes
// well inside the 60-second wall even on a slower machine and a harder
// set. The count depends only on the computation itself, never on the
// clock, so two runs still write identical bytes.
let workUsed = 0;
const WORK_CAP = 250000;

// Cell states.
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line solving
//
// For one line of length n with block clues clue[0..k-1], and the cells
// already known, work out for every cell whether it can be filled and
// whether it can be empty in some placement of the blocks that fits.
//
// Four small tables are built, each in O(k * n) with a running "or":
//   G[j][i] -- the first j blocks sit inside cells [0, i) and end cleanly:
//              the cell just before i can be empty, so another block could
//              still follow after a one-cell gap.
//   H[j][i] -- the last j blocks sit inside cells [i, n) and start cleanly:
//              the cell at i can be empty, so a block could still precede
//              them after a one-cell gap.
// The loose fits (blocks merely inside a stretch, with no promise about
// how the edge block ends) follow from these two: a loose fit either ends
// cleanly or its edge block ends exactly at the stretch's edge.
// The clean tables are what make the one-cell gap between neighbouring
// blocks real: a table that only says "the blocks fit somewhere in this
// stretch" cannot tell whether two blocks ended up touching. A cell can be
// filled when some block can cover it (G before it, H after it); it can be
// empty when some split of the blocks fits on either side of it (loose
// fits before and after it). A cell that can only be one way is forced; a
// cell that can be neither means contradiction.
// ---------------------------------------------------------------------------

class LineWork {
  constructor(maxLen, maxBlocks) {
    this.stride = maxLen + 1;
    const rows = maxBlocks + 1;
    this.G = new Uint8Array(rows * this.stride);
    this.H = new Uint8Array(rows * this.stride);
    // Prefix counts, kept from the last solve() so enumerate() can reuse them.
    this.filledPref = new Int16Array(maxLen + 1);
    this.emptyPref = new Int16Array(maxLen + 1);
    this.diff = new Int16Array(maxLen + 1);
    this.changed = new Int16Array(maxLen);
    this.changedCount = 0;
    this.lastClue = null;
    this.lastN = 0;
  }

  // Solve one line in place. `cells` is an Int8Array-like of length n holding
  // UNKNOWN / FILLED / EMPTY. Returns -1 on contradiction, otherwise the
  // number of cells this call newly forced (their indexes land in
  // this.changed, this.changedCount of them).
  solve(clue, cells, n) {
    workUsed++;
    const k = clue.length;
    const { G, H, stride } = this;
    const fp = this.filledPref;
    const ep = this.emptyPref;
    this.changedCount = 0;
    fp[0] = 0;
    ep[0] = 0;
    for (let i = 0; i < n; i++) {
      fp[i + 1] = fp[i] + (cells[i] === FILLED ? 1 : 0);
      ep[i + 1] = ep[i] + (cells[i] === EMPTY ? 1 : 0);
    }
    const fillable = (a, b) => ep[b] - ep[a] === 0; // no EMPTY cell in [a, b)

    // G[0][i]: no blocks yet, so every cell before i must be able to be empty.
    for (let i = 0; i <= n; i++) G[i] = fp[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const b = clue[j - 1];
      const row = j * stride;
      const prev = (j - 1) * stride;
      let run = 0;
      for (let i = 0; i <= n; i++) {
        G[row + i] = run;
        if (i < n) {
          // A member that needed cell i empty drops out once it is filled.
          if (cells[i] === FILLED) run = 0;
          else {
            // New member: block j-1 starts at i-b and must end before i,
            // leaving cell i-1... the block ends at i-1 and the clean end
            // is the cell at i being empty, which the check above gives.
            const s = i - b;
            if (s >= 0 && G[prev + s] && fillable(s, s + b)) run = 1;
          }
        }
      }
    }

    // H[0][i]: no blocks left, so every cell from i on must be able to be empty.
    for (let i = 0; i <= n; i++) H[i] = fp[n] - fp[i] === 0 ? 1 : 0;
    for (let j = 1; j <= k; j++) {
      const b = clue[k - j];
      const row = j * stride;
      const prev = (j - 1) * stride;
      let run = 0;
      for (let i = n; i >= 0; i--) {
        H[row + i] = run;
        if (i > 0) {
          // A member that needed cell i-1 empty drops out once it is filled.
          if (cells[i - 1] === FILLED) run = 0;
          else {
            // New member: block k-j starts at i, after the clean-start cell.
            const s = i;
            if (s + b <= n && fillable(s, s + b) && H[prev + s + b]) run = 1;
          }
        }
      }
    }

    // The line is solvable when all k blocks fit in it. That is the
    // "loose" fit of the first k blocks, which follows from the clean
    // table G: either they end cleanly (G[k][n]), or the last block ends
    // exactly at n (G[k-1][n-b] with its cells fillable).
    {
      let solvable = false;
      if (k === 0) {
        solvable = G[n] === 1;
      } else {
        const b = clue[k - 1];
        solvable =
          G[k * stride + n] === 1 ||
          (n - b >= 0 && G[(k - 1) * stride + n - b] === 1 && fillable(n - b, n));
      }
      if (!solvable) return -1;
    }

    // Where can a block sit? Mark every cell a placeable block covers.
    // A block at [s, s+b) needs the blocks before it to end cleanly at s
    // and the blocks after it to start cleanly at s+b.
    const diff = this.diff;
    diff.fill(0, 0, n + 1);
    for (let j = 0; j < k; j++) {
      const b = clue[j];
      const gRow = j * stride;
      const hRow = (k - j - 1) * stride;
      for (let s = 0; s + b <= n; s++) {
        if (G[gRow + s] && fillable(s, s + b) && H[hRow + s + b]) {
          diff[s]++;
          diff[s + b]--;
        }
      }
    }

    let forced = 0;
    let covered = 0;
    for (let c = 0; c < n; c++) {
      covered += diff[c];
      const canFill = covered > 0;
      let canEmpty = false;
      if (cells[c] !== FILLED) {
        // Cell c can be empty when some split of the blocks fits on either
        // side of it. The loose fits follow from the clean tables: the
        // first j blocks fit loosely before c when they end cleanly
        // (G[j][c]) or their last block ends exactly at c; the last k-j
        // blocks fit loosely after c when they start cleanly (H[k-j][c+1])
        // or their first block starts exactly at c+1.
        for (let j = 0; j <= k; j++) {
          let leftOk;
          if (j === 0) {
            leftOk = G[c] === 1;
          } else {
            const b = clue[j - 1];
            leftOk =
              G[j * stride + c] === 1 ||
              (c - b >= 0 && G[(j - 1) * stride + c - b] === 1 && ep[c] - ep[c - b] === 0);
          }
          if (!leftOk) continue;
          const jj = k - j;
          let rightOk;
          if (jj === 0) {
            rightOk = H[c + 1] === 1;
          } else {
            const b = clue[j];
            const i = c + 1;
            rightOk =
              H[jj * stride + i] === 1 ||
              (i + b <= n && ep[i + b] - ep[i] === 0 && H[(jj - 1) * stride + i + b] === 1);
          }
          if (rightOk) {
            canEmpty = true;
            break;
          }
        }
      }
      if (!canFill && !canEmpty) return -1;
      if (cells[c] === UNKNOWN) {
        if (canFill && !canEmpty) {
          cells[c] = FILLED;
          this.changed[this.changedCount++] = c;
          forced++;
        } else if (canEmpty && !canFill) {
          cells[c] = EMPTY;
          this.changed[this.changedCount++] = c;
          forced++;
        }
      }
    }
    this.lastClue = clue;
    this.lastN = n;
    return forced;
  }

  // List the placements of the line solve() just worked on (same clue and
  // cells, untouched since). Each placement is an array of block start
  // positions. Stops early and returns more than `cap` entries when there
  // are more placements than the caller wants to consider. The blocks
  // already fixed by the recursion are checked directly: the gap before a
  // block must hold no filled cell (a filled cell there would belong to no
  // block), and the same holds past the last block.
  enumerate(cap) {
    const clue = this.lastClue;
    const n = this.lastN;
    const k = clue.length;
    const { H, stride } = this;
    const ep = this.emptyPref;
    const fp = this.filledPref;
    const out = [];
    const starts = new Int16Array(k);
    const rec = (j, prevEnd) => {
      if (out.length > cap) return;
      if (j === k) {
        if (fp[n] - fp[prevEnd] === 0) out.push(Array.from(starts));
        return;
      }
      const b = clue[j];
      const first = j === 0 ? 0 : prevEnd + 1;
      for (let s = first; s + b <= n; s++) {
        if (fp[s] - fp[prevEnd] !== 0) break; // a filled cell in the gap
        if (ep[s + b] - ep[s] !== 0) continue; // block over an empty cell
        if (!H[(k - j - 1) * stride + s + b]) continue; // rest cannot fit
        starts[j] = s;
        rec(j + 1, s + b);
        if (out.length > cap) return;
      }
    };
    rec(0, 0);
    return out;
  }
}

// ---------------------------------------------------------------------------
// Whole-puzzle solver: propagation to a fixed point, then backtracking.
// ---------------------------------------------------------------------------

class PuzzleSolver {
  constructor(width, height, rowClues, colClues) {
    this.w = width;
    this.h = height;
    this.rowClues = rowClues;
    this.colClues = colClues;
    let maxBlocks = 0;
    for (const c of rowClues) maxBlocks = Math.max(maxBlocks, c.length);
    for (const c of colClues) maxBlocks = Math.max(maxBlocks, c.length);
    this.line = new LineWork(Math.max(width, height), maxBlocks);
    this.colBuf = new Int8Array(height);
    this.rowBuf = new Int8Array(width);
    this.nodes = 0;
    this.exhausted = false;
    // Deterministic pseudo-random source for restart attempts (a fixed
    // seed sequence, never the clock or Math.random, so two runs agree).
    this.rngState = 0;
    this.randomize = false;
  }

  // mulberry32: a small deterministic generator. Returns a number in [0, 1).
  nextRandom() {
    let t = (this.rngState += 0x6d2b79f5);
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  }

  // Run the line solver over rows and columns until nothing changes.
  // `grid` is an Int8Array of w*h cells, mutated in place. `seed` is the
  // list of line ids (rows 0..h-1, columns h..h+w-1) that start dirty, or
  // null to start with every line dirty (a fresh grid). Only lines that
  // touch a changed cell are ever re-solved, which keeps each search step
  // cheap. Returns false on contradiction, true at a fixed point.
  propagate(grid, seed) {
    const { w, h } = this;
    const rowDirty = new Uint8Array(h);
    const colDirty = new Uint8Array(w);
    // Work stack of line ids: rows 0..h-1, columns h..h+w-1.
    const stack = [];
    if (seed === null) {
      for (let r = 0; r < h; r++) {
        rowDirty[r] = 1;
        stack.push(r);
      }
      for (let c = 0; c < w; c++) {
        colDirty[c] = 1;
        stack.push(h + c);
      }
    } else {
      for (const id of seed) {
        if (id < h) {
          if (!rowDirty[id]) {
            rowDirty[id] = 1;
            stack.push(id);
          }
        } else if (!colDirty[id - h]) {
          colDirty[id - h] = 1;
          stack.push(id);
        }
      }
    }
    while (stack.length > 0) {
      const id = stack.pop();
      if (id < h) {
        rowDirty[id] = 0;
        const off = id * w;
        const cells = grid.subarray(off, off + w);
        const res = this.line.solve(this.rowClues[id], cells, w);
        if (res < 0) return false;
        if (res > 0) {
          for (let t = 0; t < this.line.changedCount; t++) {
            const c = this.line.changed[t];
            if (!colDirty[c]) {
              colDirty[c] = 1;
              stack.push(h + c);
            }
          }
        }
      } else {
        const c = id - h;
        colDirty[c] = 0;
        for (let r = 0; r < h; r++) this.colBuf[r] = grid[r * w + c];
        const res = this.line.solve(this.colClues[c], this.colBuf, h);
        if (res < 0) return false;
        if (res > 0) {
          for (let t = 0; t < this.line.changedCount; t++) {
            const r = this.line.changed[t];
            grid[r * w + c] = this.colBuf[r];
            if (!rowDirty[r]) {
              rowDirty[r] = 1;
              stack.push(r);
            }
          }
        }
      }
    }
    return true;
  }

  isComplete(grid) {
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return false;
    return true;
  }

  // Depth-first search with a fixed node budget. `seed` is the list of line
  // ids that start dirty for this node's propagation (null = all lines).
  // Returns a solved grid, or null when the puzzle is unsolvable under the
  // budget (this.exhausted says whether the budget ran out, as opposed to
  // a genuine contradiction).
  search(grid, nodeBudget, seed) {
    this.nodes++;
    if (this.nodes > nodeBudget || workUsed >= WORK_CAP || workUsed >= this.workLimit) {
      this.exhausted = true;
      return null;
    }
    if (!this.propagate(grid, seed)) return null;
    if (this.isComplete(grid)) return grid;

    // Branch on the undecided line with the fewest unknown cells: its
    // placements are the most constrained, so the search fans out least.
    // Only that one line's placements are listed, keeping each node cheap.
    const { w, h } = this;
    let bestIsRow = true;
    let bestIdx = -1;
    let bestUnknown = Infinity;
    for (let r = 0; r < h; r++) {
      let u = 0;
      const off = r * w;
      for (let c = 0; c < w; c++) if (grid[off + c] === UNKNOWN) u++;
      if (u > 0 && u < bestUnknown) {
        bestUnknown = u;
        bestIsRow = true;
        bestIdx = r;
      }
    }
    for (let c = 0; c < w; c++) {
      let u = 0;
      for (let r = 0; r < h; r++) if (grid[r * w + c] === UNKNOWN) u++;
      if (u > 0 && u < bestUnknown) {
        bestUnknown = u;
        bestIsRow = false;
        bestIdx = c;
      }
    }
    if (bestIdx < 0) return grid; // no unknowns left

    // A line with only a few placements is worth committing to whole: each
    // placement fixes the entire line. Otherwise branch on a single cell
    // of the line, trying first the value most of the line's placements
    // agree on: the majority value is the best single guess, and the cell
    // whose placements disagree least is the most informative one to test.
    let placements;
    if (bestIsRow) {
      for (let c = 0; c < w; c++) this.rowBuf[c] = grid[bestIdx * w + c];
      if (this.line.solve(this.rowClues[bestIdx], this.rowBuf, w) < 0) return null;
      placements = this.line.enumerate(64);
    } else {
      for (let r = 0; r < h; r++) this.colBuf[r] = grid[r * w + bestIdx];
      if (this.line.solve(this.colClues[bestIdx], this.colBuf, h) < 0) return null;
      placements = this.line.enumerate(64);
    }
    if (placements.length === 0) return null; // no placement fits
    if (placements.length <= 4) {
      // On a randomized attempt the placements are tried in a shuffled
      // order, so a fresh attempt dives down a different path.
      if (this.randomize) {
        for (let i = placements.length - 1; i > 0; i--) {
          const j = Math.floor(this.nextRandom() * (i + 1));
          const tmp = placements[i];
          placements[i] = placements[j];
          placements[j] = tmp;
        }
      }
      if (bestIsRow) {
        const clue = this.rowClues[bestIdx];
        for (const starts of placements) {
          const applied = this.applyPlacement(grid, true, bestIdx, starts, clue);
          if (!applied) continue;
          const found = this.search(applied.next, nodeBudget, applied.seed);
          if (found) return found;
          if (this.exhausted) return null;
        }
        return null;
      }
      const clue = this.colClues[bestIdx];
      for (const starts of placements) {
        const applied = this.applyPlacement(grid, false, bestIdx, starts, clue);
        if (!applied) continue;
        const found = this.search(applied.next, nodeBudget, applied.seed);
        if (found) return found;
        if (this.exhausted) return null;
      }
      return null;
    }
    if (placements.length > 64) {
      // Too many placements to count: branch on the first unknown cell.
      return this.branchOnCell(grid, bestIsRow ? bestIdx : -1, bestIsRow ? -1 : bestIdx, nodeBudget);
    }
    // Count, for each cell of the line, in how many placements it is filled.
    const n = bestIsRow ? w : h;
    const clue = bestIsRow ? this.rowClues[bestIdx] : this.colClues[bestIdx];
    const counts = new Int16Array(n);
    for (const starts of placements) {
      for (let j = 0; j < clue.length; j++) {
        for (let t = 0; t < clue[j]; t++) counts[starts[j] + t]++;
      }
    }
    const total = placements.length;
    let cellPos = -1;
    let cellValue = FILLED;
    let cellScore = -1;
    for (let p = 0; p < n; p++) {
      const known = bestIsRow ? grid[bestIdx * w + p] : grid[p * w + bestIdx];
      if (known !== UNKNOWN) continue;
      const filled = counts[p];
      const score = Math.max(filled, total - filled);
      if (score > cellScore) {
        cellScore = score;
        cellPos = p;
        cellValue = filled * 2 >= total ? FILLED : EMPTY;
      }
    }
    if (cellPos < 0) return grid; // no unknowns left (should not happen here)
    if (bestIsRow) return this.branchOnCellAt(grid, bestIdx, cellPos, cellValue, nodeBudget);
    return this.branchOnCellAt(grid, cellPos, bestIdx, cellValue, nodeBudget);
  }

  // The value a placement (block starts) gives the cell at position p.
  placementCell(starts, clue, p) {
    for (let j = 0; j < clue.length; j++) {
      if (p >= starts[j] && p < starts[j] + clue[j]) return FILLED;
    }
    return EMPTY;
  }

  // Copy `grid`, set one line to a placement, and return the copy plus the
  // perpendicular lines its changed cells touch (for seeding propagation).
  // Returns null when the placement fights a cell the grid already knows.
  applyPlacement(grid, isRow, idx, starts, clue) {
    const { w, h } = this;
    const next = grid.slice();
    const seed = [];
    if (isRow) {
      const off = idx * w;
      for (let c = 0; c < w; c++) {
        const v = this.placementCell(starts, clue, c);
        if (next[off + c] !== UNKNOWN && next[off + c] !== v) return null;
        if (next[off + c] !== v) {
          next[off + c] = v;
          seed.push(h + c);
        }
      }
    } else {
      for (let r = 0; r < h; r++) {
        const v = this.placementCell(starts, clue, r);
        if (next[r * w + idx] !== UNKNOWN && next[r * w + idx] !== v) return null;
        if (next[r * w + idx] !== v) {
          next[r * w + idx] = v;
          seed.push(r);
        }
      }
    }
    return { next, seed };
  }

  // Probe one line: try each of its placements, propagate after each, and
  // keep whatever every surviving trial agrees on. A placement whose trial
  // contradicts is impossible; if none survives, the grid is contradictory.
  // Returns -1 on contradiction, 0 for no progress, 1 when cells were
  // forced, 2 when the trial budget ran out (stop probing).
  probeLine(grid, isRow, idx, placements, clue) {
    let common = null;
    let survivors = 0;
    for (const starts of placements) {
      if (this.trials >= this.trialBudget || workUsed >= WORK_CAP || workUsed >= this.workLimit) return 2;
      this.trials++;
      const applied = this.applyPlacement(grid, isRow, idx, starts, clue);
      if (!applied) continue; // fights a cell the grid already knows
      if (!this.propagate(applied.next, applied.seed)) continue; // impossible
      survivors++;
      if (common === null) {
        common = applied.next.slice();
      } else {
        for (let i = 0; i < common.length; i++) {
          if (common[i] !== applied.next[i]) common[i] = UNKNOWN;
        }
      }
    }
    if (survivors === 0) return -1;
    let progress = 0;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i] === UNKNOWN && common[i] !== UNKNOWN) {
        grid[i] = common[i];
        progress++;
      }
    }
    return progress > 0 ? 1 : 0;
  }

  // Probe rounds: propagate, then probe the most constrained undecided
  // lines (fewest placements first), keeping what all surviving trials
  // agree on. Repeats while a round forces anything. Returns false on
  // contradiction, true otherwise (the grid may still be unfinished).
  probe(grid, rounds, trialBudget) {
    const { w, h } = this;
    this.trialBudget = trialBudget;
    this.trials = 0;
    for (let round = 0; round < rounds; round++) {
      if (workUsed >= WORK_CAP || workUsed >= this.workLimit) return true;
      if (!this.propagate(grid, null)) return false;
      if (this.isComplete(grid)) return true;
      const cands = [];
      for (let r = 0; r < h; r++) {
        let u = 0;
        const off = r * w;
        for (let c = 0; c < w; c++) if (grid[off + c] === UNKNOWN) u++;
        if (u === 0) continue;
        for (let c = 0; c < w; c++) this.rowBuf[c] = grid[off + c];
        if (this.line.solve(this.rowClues[r], this.rowBuf, w) < 0) return false;
        const placements = this.line.enumerate(8);
        if (placements.length === 0) return false;
        // enumerate() returns cap+1 entries when there are more placements
        // than the cap: such a list is truncated, not exhaustive, so a line
        // with more than 8 placements is skipped, never probed on a partial
        // list (a placement left untried could be the only surviving one).
        if (placements.length > 1 && placements.length <= 8) cands.push({ isRow: true, idx: r, placements, clue: this.rowClues[r] });
      }
      for (let c = 0; c < w; c++) {
        let u = 0;
        for (let r = 0; r < h; r++) if (grid[r * w + c] === UNKNOWN) u++;
        if (u === 0) continue;
        for (let r = 0; r < h; r++) this.colBuf[r] = grid[r * w + c];
        if (this.line.solve(this.colClues[c], this.colBuf, h) < 0) return false;
        const placements = this.line.enumerate(8);
        if (placements.length === 0) return false;
        if (placements.length > 1 && placements.length <= 8) cands.push({ isRow: false, idx: c, placements, clue: this.colClues[c] });
      }
      cands.sort((a, b) => a.placements.length - b.placements.length);
      let progress = false;
      for (const cand of cands) {
        const res = this.probeLine(grid, cand.isRow, cand.idx, cand.placements, cand.clue);
        if (res === -1) return false;
        if (res === 2) return true; // trial budget spent; search takes over
        if (res === 1) progress = true;
      }
      if (!progress) break;
    }
    return true;
  }

  // Try one undecided cell of the chosen line filled, then empty.
  // `row` >= 0 branches on a cell in that row, `col` >= 0 on a cell in
  // that column; exactly one of them is >= 0.
  branchOnCell(grid, row, col, nodeBudget) {
    const { w, h } = this;
    let r = -1;
    let c = -1;
    if (row >= 0) {
      const off = row * w;
      for (let i = 0; i < w; i++) {
        if (grid[off + i] === UNKNOWN) {
          r = row;
          c = i;
          break;
        }
      }
    } else {
      for (let i = 0; i < h; i++) {
        if (grid[i * w + col] === UNKNOWN) {
          r = i;
          c = col;
          break;
        }
      }
    }
    if (r < 0 || c < 0) return null;
    return this.branchOnCellAt(grid, r, c, FILLED, nodeBudget);
  }

  // Try one cell, `first` value first, then the other value. On a
  // randomized attempt the order is flipped by a coin toss, so a fresh
  // attempt explores a different part of the tree.
  branchOnCellAt(grid, r, c, first, nodeBudget) {
    const { w, h } = this;
    const idx = r * w + c;
    const second = first === FILLED ? EMPTY : FILLED;
    const order =
      this.randomize && this.nextRandom() < 0.5 ? [second, first] : [first, second];
    for (const value of order) {
      const next = grid.slice();
      next[idx] = value;
      const found = this.search(next, nodeBudget, [r, h + c]);
      if (found) return found;
      if (this.exhausted) return null;
    }
    return null;
  }

  // Solve one puzzle: probe first (trying each placement of the most
  // constrained lines and keeping what every surviving trial agrees on),
  // then backtrack with restarts. The first attempt runs in the plain
  // deterministic order; if it spends its budget without an answer, fresh
  // attempts retry with shuffled choices, since a puzzle whose first dive
  // goes wrong can still fall quickly to a different dive. Each attempt
  // starts from the probed grid, and the budgets grow geometrically, so
  // the total work stays bounded by the puzzle's budget and the run's
  // work cap. The puzzle also has its own work limit, so one hard puzzle
  // cannot eat the whole run's budget before the later puzzles get a
  // turn. Always returns a grid (possibly the partial grid with unknowns
  // left over, which the caller writes as empty cells).
  solve(nodeBudget, trialBudget, puzzleWorkCap) {
    const grid = new Int8Array(this.w * this.h);
    this.nodes = 0;
    this.exhausted = false;
    this.workLimit = workUsed + puzzleWorkCap;
    if (!this.probe(grid, 4, trialBudget)) return grid;
    if (this.isComplete(grid)) return grid;
    if (workUsed >= WORK_CAP || workUsed >= this.workLimit) return grid;
    const base = grid.slice();
    let spent = 0;
    let attemptBudget = 2000;
    let attempt = 0;
    while (spent < nodeBudget && workUsed < WORK_CAP && workUsed < this.workLimit) {
      const budget = Math.min(attemptBudget, nodeBudget - spent);
      this.rngState = (1234567 + attempt * 2654435761) >>> 0;
      this.randomize = attempt > 0;
      this.nodes = 0;
      this.exhausted = false;
      const solved = this.search(base.slice(), budget, null);
      spent += this.nodes;
      if (solved) return solved;
      // A search that finished its whole tree without an answer means
      // this grid has no solution at all: retrying cannot help.
      if (!this.exhausted) return base;
      attempt++;
      attemptBudget *= 3;
    }
    return base;
  }
}

// ---------------------------------------------------------------------------
// Driver: read every instance under /input, solve, write /output/<id>/solution.txt
// ---------------------------------------------------------------------------

function parsePuzzle(text) {
  const lines = text.split('\n').map((l) => l.trim()).filter((l) => l.length > 0);
  const [width, height] = lines[0].split(/\s+/).map(Number);
  const parseClue = (line) => {
    const nums = line.split(/\s+/).map(Number);
    if (nums.length === 1 && nums[0] === 0) return [];
    return nums;
  };
  const rowClues = [];
  for (let r = 0; r < height; r++) rowClues.push(parseClue(lines[1 + r]));
  const colClues = [];
  for (let c = 0; c < width; c++) colClues.push(parseClue(lines[1 + height + c]));
  return { width, height, rowClues, colClues };
}

function gridToText(grid, width, height) {
  const out = [];
  for (let r = 0; r < height; r++) {
    let line = '';
    const off = r * width;
    for (let c = 0; c < width; c++) line += grid[off + c] === FILLED ? '#' : '.';
    out.push(line);
  }
  return out.join('\n') + '\n';
}

// Work budget per puzzle, counted in search nodes, probe trials and line
// solves: the big 60-70 puzzles are 4 of the 10 and the hardest, so they
// get the most, but the small ones are always attempted first and cheaply,
// since every unanswered puzzle costs 100,000 points. The per-puzzle work
// limit keeps one hard puzzle from eating the whole run's budget before
// the later puzzles get a turn. No clock is read anywhere: the same work
// always gives the same answer.
function budgetsFor(width, height) {
  const area = width * height;
  if (area <= 625) return { nodes: 3000, trials: 200, work: 20000 };
  if (area <= 2500) return { nodes: 30000, trials: 1000, work: 80000 };
  return { nodes: 300000, trials: 4000, work: 60000 };
}

function main() {
  const ids = readdirSync(INPUT_DIR).sort();
  // Smallest puzzles first: bank the cheap points before the big ones.
  const jobs = [];
  for (const id of ids) {
    const puzzle = parsePuzzle(readFileSync(join(INPUT_DIR, id, 'puzzle.txt'), 'utf8'));
    jobs.push({ id, ...puzzle });
  }
  jobs.sort((a, b) => a.width * a.height - b.width * b.height);
  for (const job of jobs) {
    const solver = new PuzzleSolver(job.width, job.height, job.rowClues, job.colClues);
    const budgets = budgetsFor(job.width, job.height);
    const grid = solver.solve(budgets.nodes, budgets.trials, budgets.work);
    mkdirSync(join(OUTPUT_DIR, job.id), { recursive: true });
    writeFileSync(join(OUTPUT_DIR, job.id, 'solution.txt'), gridToText(grid, job.width, job.height));
  }
}

main();
