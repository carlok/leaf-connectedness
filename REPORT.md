# Report

*Example* means a graph with P(3) (3-leaf-connected) and without P(2) (Hamilton-connected).
State of 2026-12-26. "Verified" is used only where two independent checks agree.

**The smallest order of an example is 20.** The upper bound is the paper's graph. The lower bound rests on
Theorem 3.1 in PROOFS.md, which is not peer reviewed, and on a computer search whose clauses and
proofs were checked by separate programs.

## Upper bound: 20

The graph of de Azevedo, Colucci and Wakabayashi (arXiv:2612.38278, Appendix A), G = H ∨ K₂ with H on
18 vertices, is `data/paper.g6`. Both checkers confirm P(3), and that exactly one pair of vertices,
the two join vertices, has no Hamiltonian path. No smaller example was found.

## Lower bound for all graphs: 20

| order | method | graphs or shapes | examples | status |
|---|---|---|---|---|
| ≤ 6 | the paper: P(3) implies P(2) when n ≤ 6 | | 0 | cited |
| 7, 8 | both checkers on all graphs | 1,044 and 12,346 | 0 | verified |
| 9 to 11 | enumeration, minimum degree ≥ 4 | 15,471; 1,249,972; 187,095,836 | 0 | counts equal to OEIS A380127; also excluded by the search below |
| 12 to 19 | skeleton search | 19, 25, 34, 44, 57, 74, 95, 120 shapes | 0 | verified: clauses re-derived, DRAT proofs checked |

So no graph of order 19 or less is an example. For order 19 the re-check covered 41,751,503 clauses
and 764,651,282 lemmas, in 153 pieces.

**How the search works.** Theorem 3.1 in PROOFS.md: if G has P(3), and x, y have no Hamiltonian path
between them, then either n ≥ 20 or G has a spanning subgraph made of an x–y path and disjoint
cycles. So for n ≤ 19 we fix such a skeleton, with as few cycles and then as short a path as
possible, and ask a SAT solver for the remaining edges. There is one run per *shape* (order of the path,
lengths of the cycles). Clauses are added when a candidate has a Hamiltonian x–y path,
a smaller skeleton, or a triple that is not a leaf set. Each run ended in UNSAT.

The theorem also explains the number 20: it is the least order at which the obstruction
used by the paper's graph can occur.

## Lower bound for joins H ∨ K₂

| order of H | 2-connected H | non-traceable | examples |
|---|---|---|---|
| 5 | 10 | 0 | 0 |
| 6 | 56 | 2 | 0 |
| 7 | 468 | 8 | 0 |
| 8 | 7,123 | 114 | 0 |
| 9 | 194,066 | 1,455 | 0 |
| 10 | 9,743,542 | 36,076 | 0 |
| 11 | 900,969,091 | 21,936 of the 5,469,768 that pass the degree filter | 0 |

Counts equal OEIS A002218. The degree filter (PROOFS.md, 1.4) keeps every edge-maximal
non-traceable graph, which is enough by 2.3. This excludes joins of order up to 13 by enumeration
alone. The general bound above is stronger and covers joins too.

## Heuristic search

Simulated annealing over H of order 9 to 15 and over G of order 11 to 13 found no example. It
missed near misses that enumeration finds, so this is not evidence.

## Literature

Searched on 2026-12-24. No published answer was found, and no earlier bound besides 20.
Closest work: J. Goedgebeur, J. Renders, G. Wiener and C. T. Zamfirescu, "Network fault costs based on minimum leaf
spanning trees" (arXiv:2502.10213), on *k-leaf-guaranteed* graphs. The H of Prop. A.2 are
3-leaf-guaranteed, but the converse is not clear, and the part of that paper read here gives no
smallest order for k = 3. One thesis on maximal non-traceable graphs could not be downloaded and was not read.

## Runs

Apple M3 Pro, 11 cores, up to 10 used. nauty 2.9.3, CaDiCaL 3.1.1, Rust 1.96.0, Python 3.14.11, cdclkit 0.2.2 (18c84fb),
dratify 0.1.11 (f241cb4).

| run | command | time |
|---|---|---|
| G of order 11 | `./scan.sh g 11 90 9` | 45 s |
| H of order 11 | `./scan.sh hmax 11 180 9` | about 1 min |
| search, order 16 | `./cegar.sh 16 9 100` | 180 s of CPU |
| search, order 17 | `./cegar.sh 17 8 3000` | 1,476 s of CPU, 4 min 22 s elapsed |
| search, order 18 | `./cegar.sh 18 8 100000` | 18,638 s (sum over shapes), 52 min elapsed |
| re-check, order 17 | `./certify.sh 17 3` | 40 min elapsed, beside other runs |
| search, order 19 | `./cegar.sh 19 8 1000000` | about 15 h elapsed, beside the order 18 re-check; the logged times of 10,9 and 9,10 include a pause of 14 h |
| re-check, order 18 | `./certify.sh 18 3` | about 15 h elapsed, beside the order 19 search |
| re-check, order 19 | `./certify.sh 19 9` | 17 h 16 min elapsed; 120 h of solving and 8 h of proof checking, summed over pieces; largest proof 18 GB; 10,9 and 9,10 were not split, as their logged times include the pause |

Logs are in `data/search/`: one line per shape with iterations, clause counts and verdict, and one
line per certificate. The clause files and proofs are too large to commit; `make search`
and `make certify` rebuild them.
