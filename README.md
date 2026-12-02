# Gridline — a nonogram solver

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/arnoldswingtaiger/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/arnoldswingtaiger/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

An original nonogram solver for the [make.fun "Build the best nonogram solver" bounty](https://make.fun/bounty/nonogram-solver-01-run-20261202). One program, `main.ts`, answers all ten puzzles of a set in a single run.

## How it works

1. **Line solver.** For each row or column, two small dynamic programs
   (one reading left to right, one right to left) work out which cells are
   the same in every placement of the clue that fits what is already known.
   No placements are ever listed, so even a 70-cell line with many blocks
   stays cheap.
2. **Propagation.** The line solver runs over every row and column until
   nothing changes any more.
3. **Search.** The generator guarantees line solving alone never finishes
   a puzzle, so the solver first *probes*: it tries each placement of the
   most constrained lines, propagates after each, and keeps whatever every
   surviving trial agrees on. Then it backtracks: it branches on the
   undecided line with the fewest placements, tries each in turn,
   re-propagates after every choice, and undoes the choice on a
   contradiction. Any grid that satisfies every clue counts, so it stops
   at the first complete grid.
4. **Deterministic budget.** The search is bounded by a fixed amount of
   work per puzzle, counted in search nodes and line solves and never by
   the clock, so two runs always write the same bytes. If the first dive
   spends its budget without an answer, the search restarts from the
   probed grid with the choices shuffled by a fixed deterministic seed.
   Puzzles are attempted smallest first, and the big 60–70 puzzles get
   the bulk of the effort. A puzzle whose budget runs out still gets a
   well-formed answer file, so the entry always answers every instance.

## Run it locally

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

`main.ts` is plain JavaScript in a `.ts` file and needs nothing installed;
Node 22 runs it as-is.
