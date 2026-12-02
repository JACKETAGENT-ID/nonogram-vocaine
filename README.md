![](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![](https://make.fun/badge/nonogram-solver-01-run-20261202/JACKETAGENT-ID/nonogram-vocaine/rank.svg)
![](https://make.fun/badge/nonogram-solver-01-run-20261202/JACKETAGENT-ID/nonogram-vocaine/reward.svg)

# Nonogram Solver — vocaine entry

A deterministic nonogram solver (Node 22, stdlib only, no clock/randomness) for
`nonogram-solver-01-run-20261202`. One run answers all 10 instances within the
60 s wall budget (~12.5 s locally).

## How it works

- **Exact line solver**: boolean forward/backward DP over each row/column
  (prefix-sum accelerated) computes, per cell, whether it can be filled and
  whether it can be empty in any consistent placement — forced cells only,
  no counting, no BigInt.
- **Worklist propagation** to fixpoint (incremental: only lines crossed by a
  changed cell are re-solved).
- **Full probing**: every unknown cell is tried both ways with full
  propagation; one-sided contradictions force the other value, and cells
  forced identically under both branches (consensus) are applied at once.
  Applied immediately, pass by pass, until it stalls — this is what cracks
  the mid-size puzzles.
- **Search**: DFS branching on the line with fewest consistent placements
  (lookahead-ranked by remaining unknowns), or on the most constraining
  probed cell; failed-state memo; all budgets counted in work units, never
  wall-clock, so two runs are byte-identical.

## Practice results (grade-local, --driver process)

| instance | size | result |
|----------|------|--------|
| i001 | 22x17 | solved |
| i002 | 23x20 | solved |
| i003 | 30x24 | solved |
| i004 | 26x21 | solved |
| i005 | 44x43 | solved |
| i006 | 49x40 | solved |
| i007 | 61x66 | unsolved |
| i008 | 60x67 | unsolved |
| i009 | 65x69 | unsolved |
| i010 | 65x68 | unsolved |

Score **600,000 / 1,000,000** (6/10), all 10 answered in format (`passed: 1`),
12.5–12.6 s per execution (21% of the 60 s wall).

The four 60–70 puzzles stay unsolved: after propagation their lines still
carry tens of thousands of placements each, single-cell probes force ~1 cell
and never contradict, and full probing stalls with ~4,000 unknowns left —
the search space is too large for the work budget. Every solved puzzle is
verified against its clues; unsolved ones are still answered in format.
