# Report

*Example* means a graph with P(3) (3-leaf-connected) and without P(2) (Hamilton-connected).
State of 2026-12-29. "Verified" is used only where two independent checks agree.

**The smallest order of an example is 20.** The upper bound is the paper's graph. The lower bound rests on
Theorem 3.1 in PROOFS.md and on a computer search whose clauses and proofs were checked by separate programs.
The theorem, the upper bound, and the reduction of the lower bound to the outcome of the search are proved
in Lean (`lean/`). The outcome of the search is proved there for the orders up to 12, not for 13 to 19.

## Upper bound: 20

The graph of de Azevedo, Colucci and Wakabayashi (arXiv:2612.38278, Appendix A), G = H ∨ K₂ with H on
18 vertices, is `data/paper.g6`. Both checkers confirm P(3), and that exactly one pair of vertices,
the two join vertices, has no Hamiltonian path. No smaller example was found.

There is a second example of order 20 with 61 edges, `data/second.g6`. The paper's H comes from K₄: its edges are subdivided and its
vertices replaced by triangles. The second H comes in the same way from the ring with two double edges, the only other
connected cubic multigraph without a bridge on four vertices. Both checkers give the same counts for the two graphs: 61
edges, one pair without a Hamiltonian path, no triple that fails. They are not isomorphic.

The examples of order 20 in which some pair of vertices has no cover (Theorem 3.1) are known completely. They arise from these two
graphs by deleting, possibly, the edge between the two join vertices, and at each of the 12 vertices in triangles at most one of the two
edges to the join vertices (Theorems 5.5 and 5.6; for k = 3 proved in Lean). Up to isomorphism these are 22,974 + 41,782 = 64,756 graphs with 48 to 61
edges. As a control, both checkers confirm P(3) for the 350 smallest ones, from which it follows for the others (`checks/order20.py`). Examples of
order 20 in which all pairs have a cover are not excluded; the search was not run for this order.

## Lower bound for all graphs: 20

| order | method | graphs or shapes | examples | status |
|---|---|---|---|---|
| ≤ 6 | Gurgel and Wakabayashi 1986, cited in the paper: P(k) implies P(k−1) for k ≥ n/2 | | 0 | cited; for k = 3 also proved in Lean |
| 7 to 12 | skeleton search, every certificate checked by Lean's kernel | 3, 5, 7, 10, 14, 19 shapes | 0 | proved in Lean |
| 7, 8 | both checkers on all graphs | 1,044 and 12,346 | 0 | verified |
| 9 to 11 | enumeration, minimum degree ≥ 4 | 15,471; 1,249,972; 187,095,836 | 0 | counts equal to OEIS A380127; also excluded by the search below |
| 12 to 19 | skeleton search | 19, 25, 34, 44, 57, 74, 95, 120 shapes | 0 | verified: clauses re-derived, DRAT proofs checked |

So no graph of order 19 or less is an example. Up to order 12 this is a theorem in Lean, without any hypothesis. For order 19
the re-check covered 41,751,503 clauses and 764,651,282 lemmas, in 153 pieces.

**How the search works.** Theorem 3.1 in PROOFS.md: if G has P(3), and x, y have no Hamiltonian path
between them, then either n ≥ 20 or G has a spanning subgraph made of an x–y path and disjoint
cycles. So for n ≤ 19 we fix such a skeleton, with as few cycles and then as short a path as
possible, and ask a SAT solver for the remaining edges. There is one run per *shape* (order of the path,
lengths of the cycles). Clauses are added when a candidate has a Hamiltonian x–y path,
a smaller skeleton, or a triple that is not a leaf set. Each run ended in UNSAT.

The theorem also explains the number 20: it is the least order at which the obstruction
used by the paper's graph can occur.

## All k

Theorem 3.1 holds for every k ≥ 3 with 10(k−1) in place of 20. In detail (PROOFS.md, Sections 3 and 5; proved in Lean, except for
one statement that is marked):

- In a graph with P(k) and fewer than 10(k−1) vertices, any two vertices have a cover, i.e. a path between them and
  disjoint cycles that together contain every vertex.
- The number is best possible for every k ≥ 3, by the construction in Appendix A of the paper. Proposition A.1 there gives, for each k,
  one graph on 10(k−1) vertices with P(k) and without P(k−1). The graphs with P(k) on 10(k−1) vertices in which some pair has no cover are
  known: they are spanning subgraphs of the graphs that come from the connected cubic multigraphs without a bridge on 2(k−1)
  vertices. There are 2 of these multigraphs for k = 3 and 5 for k = 4 (`checks/multigraphs.py`). Only edges at the k−1 join vertices
  can be missing: those between them, and at most one at each vertex of a triangle (Theorem 5.5). Conversely, all graphs of this
  kind have P(k) (Theorem 5.6), so this is a complete description. For k = 3 the converse is proved in Lean. For k ≥ 4 the proof is
  in PROOFS.md and *not in Lean*; its construction was tested by a program (`checks/extremal_trees.py`).
- If a graph with P(k) has a pair without a cover, it has P(l) for no l with 2 ≤ l < k.
- Below 10(k−1) vertices, the degree conditions for a spanning tree with a given leaf set of size l can be met for every l with
  2 ≤ l < k (Theorem 3.7).

**Open.** Is 10(k−1) the smallest order of a graph with P(k) and without P(k−1) for every k ≥ 4, too? It is at most 10(k−1) (Corollary A.3
of the paper) and more than 2k (Gurgel and Wakabayashi). The theorem only covers graphs with a pair that has no cover.
For k = 3 the other graphs are excluded by the search; for k ≥ 4 nothing was computed.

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

## Lean

About 7,700 lines in `lean/`, besides the 1,700 lines of the proof of Tutte's f-factor theorem by J. P. Traverso Gianini. The main theorems
use only Lean's three standard axioms and were also checked with nanoda, which is independent of Lean's kernel. The statements to read are listed in
[lean/README.md](lean/README.md). Some results of the paper are included: the relations between leaf-connectedness and weak
leaf-connectedness (5.1, 5.2), spanning trees with at most ⌈k/2⌉ leaves (6.2), and that graphs with P(3) are homogeneously traceable and
graphs with P(4) traceable. Their Lean proofs were written from the statements, before the full text was read. For 5.1 and 6.2 they
use the same exchange as the paper.

For the orders 7 to 12 the outcome of the search is proved, too. `checks/lean_certificates.py` writes a certificate for each of the 58
shapes, with 8,881 clauses and 4,858 lemmas in all (650 kB). Lean derives each clause from a short description, such as a smaller cover or a
vertex cut, and checks each lemma by unit propagation; its kernel needs about 15 seconds. The proofs for order 13 are more
than four times as long as those for order 12, and nine of their clauses (shape 10,3) have no such description: there, a graph without
some 3-leaf tree is not explained by a vertex cut. This was not pursued.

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
| list of order 20, checker A | `python3 checks/order20.py g6 \| target/release/lc g` | 2 min (2 cores of another machine) |
| list of order 20, checker B | `python3 checks/order20.py check` | 12 min (same) |
| construction for Theorem 5.6, k = 4 to 9 | `python3 checks/extremal_trees.py` | 40 s (same) |

Logs are in `data/search/`: one line per shape with iterations, clause counts and verdict, and one
line per certificate. The clause files and proofs are too large to commit; `make search`
and `make certify` rebuild them.
