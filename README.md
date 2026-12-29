# leaf-connectedness

What is the smallest order of a graph that is 3-leaf-connected but not Hamilton-connected?

A graph is *k-leaf-connected* if it has more than k vertices and every set of k vertices is exactly
the leaf set of some spanning tree. For k = 2 this is Hamilton-connectedness. In 1986 Gurgel and Wakabayashi left open
whether k-leaf-connected implies (k−1)-leaf-connected. Gabriel de Azevedo, Lucas Colucci
and Yoshiko Wakabayashi ([arXiv:2612.38278](https://arxiv.org/abs/2612.38278), "the paper") showed that it does not, for any
k ≥ 3, with examples on 10(k−1) vertices. For k = 3 these are 20 vertices. They
do not claim that this is the smallest order. This repository shows that it is, for k = 3.

**Answer: 20.** At most 20 is their example. At least 20 is shown here, by a theorem
proved in Lean and a computer search with checked proofs. The example is not unique: 64,756 examples on 20 vertices
are known. They come from two graphs, theirs and a second one, by leaving out edges.

## A structure theorem

> Let k ≥ 3, let G be k-leaf-connected with fewer than 10(k−1) vertices, and let x and y be two vertices.
> Then G has a spanning subgraph that consists of an x–y path and cycles (possibly none), all disjoint.

For k = 3 the bound is 20. So below 20 vertices, counting degrees can never be the reason why a Hamiltonian path is
missing: there is always a path together with cycles. The proof uses Tutte's f-factor theorem.

- **The bound is sharp for every k ≥ 3**, by the construction in Appendix A of the paper. Take a connected cubic multigraph without a
  bridge on 2(k−1) vertices, subdivide its edges, replace its vertices by triangles, and add k−1 vertices adjacent to everything.
  The paper shows for one cubic graph of each order that the result, on 10(k−1) vertices, is k-leaf-connected and not
  (k−1)-leaf-connected. Here this is proved for all these multigraphs, and also that two of the added vertices have no such path with
  cycles. For k = 3, K₄ gives the paper's graph on 20 vertices; the ring with two double edges gives a second example.
- **There are no others.** Every k-leaf-connected graph on 10(k−1) vertices with such a pair x, y is a spanning subgraph of one of
  these. Only edges at the k−1 added vertices can be missing: those between them, and at most one at each vertex of a triangle. All
  graphs of this kind are k-leaf-connected. For k = 3 there are 64,756 of them up to isomorphism, the smallest with 48 edges.
- **They fail completely.** If a k-leaf-connected graph has such a pair x, y, then it is not l-leaf-connected for any l with 2 ≤ l < k.
- **More leaves.** With fewer than 10(k−1) vertices, G also has, for every set L of l vertices with 2 ≤ l < k, a spanning subgraph with
  the degrees of a tree with leaf set L: at most n−1 edges, degree 1 on L, and at least 2 elsewhere. So counting degrees is
  never the reason why G is not l-leaf-connected.

Proofs are in [PROOFS.md](PROOFS.md), results in [REPORT.md](REPORT.md), checks and
failures in [CONTROLS.md](CONTROLS.md), and the Lean files in [lean/](lean/).

## Claims and their trust level

| Claim | Trust level |
|---|---|
| The paper's 20-vertex graph is an example, and so is a second one that is not isomorphic to it | proved in Lean; also verified by two independent checkers |
| The structure theorem, its sharpness, and which graphs can attain the bound | proved in Lean |
| All these graphs are k-leaf-connected | k = 3: proved in Lean; k ≥ 4: proof in PROOFS.md, its construction tested by a program |
| The examples on 20 vertices in which some pair has no path with cycles are exactly those described above | proved in Lean; only their number 64,756 is not (Burnside's lemma, by program) |
| No example of order ≤ 12 | proved in Lean, whose kernel checks a certificate for each of the 58 shapes of order 7 to 12; up to order 11 also by exhaustive enumeration, graph counts equal to OEIS |
| If no graph satisfies the constraints of the search for orders 13 to 19, then the answer is 20 | proved in Lean |
| No example H ∨ K₂ with H of order ≤ 11 | exhaustive enumeration, graph counts equal to OEIS |
| No example of order 13 to 19 | structure theorem and SAT; every clause re-derived by separate code, every DRAT proof checked by dratify; not checked in Lean |

So one step of the answer is outside Lean: the outcome of the SAT search for the orders 13 to 19. In Lean it is a hypothesis
(`SearchResult`), which is proved to be equivalent to the lower bound.

## Layout

- `src/`: Rust. `dp.rs` checker A, `bin/scan.rs` exhaustive scans, `bin/cegar.rs` the skeleton search, `bin/anneal.rs` heuristic search, `bin/shapes_true.rs` ground truth for a control
- `checks/`: Python. `independent.py` checker B, `certify.py` re-check of the skeleton search, `known.py` the two examples on 20 vertices, `order20.py` the list of all examples of this kind, `extremal_trees.py` the construction in the proof of Theorem 5.6, `lean_certificates.py` writes the certificates that Lean checks
- `lean/`: Lean 4 with Mathlib. Its [README](lean/README.md) says which statements to read
- `data/`: the two examples and the logs of all runs
- `tests/`: gates

## Reproduce

```bash
make setup
```

```bash
make test
```

Needs rustup, uv, and CaDiCaL with its static library (Homebrew's `cadical`, or set
`CADICAL_LIB`). `make scan`, `make search` and `make certify` repeat the long runs.

The Lean files need [elan](https://github.com/leanprover/elan):

```bash
cd lean && lake exe cache get && lake build && sh check.sh
```

## License and credit

Apache-2.0, see `LICENSE` and `NOTICE`. The question goes back to Gurgel and Wakabayashi (J. Combin. Theory Ser. B 41, 1986).
The 20-vertex example, the construction for every k, and weak leaf-connectedness are due to de Azevedo, Colucci and
Wakabayashi. The Lean proof of Tutte's f-factor theorem is by Juan Pablo Traverso Gianini.

AI use: code, proofs and documents were written with Claude (Anthropic) under the author's
direction.
