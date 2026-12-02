# nonogram-solver-01-run-20261202-entry

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/yovmiar19/nonogram-solver-01-run-20261202-entry/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/yovmiar19/nonogram-solver-01-run-20261202-entry/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A deterministic nonogram solver for make.fun's "Build the best nonogram solver, 2 December 2026" bounty. One program solves all 10 puzzles in a single run, in Node 22, with no dependencies and no network.

## Run it

```sh
node main.ts
```

`main.ts` reads every puzzle from `$MAKEFUN_INPUT_DIR` (default `/input`) and writes `$MAKEFUN_OUTPUT_DIR/<id>/solution.txt` (default `/output`).

## How it works

- **Line solver:** DP over block placements, O(n·k) per line, with static reusable buffers — no allocation in the hot loop. A cell is forced when it has the same value in every consistent placement.
- **Propagation:** a queue of dirty rows/columns drives line solving to a fixed point, with a trail (Int32Array) for cheap undo.
- **Probing:** at the root, every candidate cell is tried both ways; a contradiction on one side forces the other value, and cells forced identically on both sides are applied too (fully-probing style, in the spirit of LalaFrogKK).
- **Search:** iterative DFS guided by an exact counting DP (probability of each cell being filled), branching on the most extreme cell, with seeded Luby restarts.
- **Budget:** a global work-count budget (never wall clock) — small puzzles first, leftover budget flows to the big ones, plus a second pass for failures. Placeholders are written first, so all 10 instances are always answered in valid format; a solution only overwrites a placeholder after full verification against every row and column clue.

## Results (practice set)

| | score |
|---|---|
| This solver | **500,000** (5/10 solved: i001–i004, i006) |
| House baseline (line-guess 1.0.0) | 200,000 (2/10 solved: i001, i003) |

Wall time on the practice set: ~15 s locally (budget is work-based, so the run stays well inside the 60 s limit). Two runs produce byte-identical output (`diff -r` clean).

## Files

- `main.ts` — the whole solver, a single file, Node built-ins only (`node:fs`, `node:path`).
