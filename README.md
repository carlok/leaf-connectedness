# leaf-connectedness

What is the smallest order of a graph that is 3-leaf-connected but not Hamilton-connected?

A graph is *k-leaf-connected* if it has more than k vertices and every set of k vertices is exactly
the leaf set of some spanning tree. For k = 2 this is Hamilton-connectedness. Gabriel de Azevedo, Lucas Colucci
and Yoshiko Wakabayashi ([arXiv:2612.38278](https://arxiv.org/abs/2612.38278)) showed that
3-leaf-connected does not imply Hamilton-connected, with an example on 20 vertices. They
do not claim that it is the smallest. This repository shows that it is.

**Answer: 20.** At most 20 is their example. At least 20 is shown here, by a theorem
proved in Lean and a computer search with checked proofs. The example is not unique: there is a second
one on 20 vertices.

## A structure theorem

> Let k ≥ 3, let G be k-leaf-connected with fewer than 10(k−1) vertices, and let x and y be two vertices.
> Then G has a spanning subgraph that consists of an x–y path and cycles (possibly none), all disjoint.

For k = 3 the bound is 20. So below 20 vertices, counting degrees can never be the reason why a Hamiltonian path is
missing: there is always a path together with cycles. The proof uses Tutte's f-factor theorem.

- **The bound is sharp for every k ≥ 3.** Take a connected cubic multigraph without a bridge on 2(k−1) vertices, subdivide
  its edges, replace its vertices by triangles, and add k−1 vertices adjacent to everything. The result is k-leaf-connected,
  has 10(k−1) vertices, and two of the added vertices have no such path with cycles. For k = 3 and K₄ this
  is the graph of the paper; the ring with two double edges gives the second example.
- **There are no others.** Every k-leaf-connected graph on 10(k−1) vertices with such a pair x, y is a spanning subgraph of one of these.
- **They fail completely.** If a k-leaf-connected graph has such a pair x, y, then it is not l-leaf-connected for any l with 2 ≤ l < k.
- **More leaves.** With fewer than 10(k−1) vertices, G also has, for every set L of l vertices with 2 ≤ l < k, a spanning subgraph with
  the degrees of a tree with leaf set L: at most n−1 edges, degree 1 on L, and at least 2 elsewhere. So counting degrees is
  never the reason why G is not l-leaf-connected.

Proofs are in [PROOFS.md](PROOFS.md), results in [REPORT.md](REPORT.md), checks and
failures in [CONTROLS.md](CONTROLS.md), and the Lean files in [lean/](lean/).

## Claims and their trust level

| Claim | Trust level |
|---|---|
| The paper's 20-vertex graph is an example | proved in Lean; also verified by two independent checkers |
| There is a second example on 20 vertices, not isomorphic to it | proved in Lean; also verified by one of the checkers |
| The structure theorem, its sharpness, and the description of the graphs that attain the bound | proved in Lean |
| No example of order ≤ 12 | proved in Lean, whose kernel checks a certificate for each of the 58 shapes of order 7 to 12; up to order 11 also by exhaustive enumeration, graph counts equal to OEIS |
| If no graph satisfies the constraints of the search for orders 13 to 19, then the answer is 20 | proved in Lean |
| No example H ∨ K₂ with H of order ≤ 11 | exhaustive enumeration, graph counts equal to OEIS |
| No example of order 13 to 19 | structure theorem and SAT; every clause re-derived by separate code, every DRAT proof checked by dratify; not checked in Lean |

So one step of the answer is outside Lean: the outcome of the SAT search for the orders 13 to 19. In Lean it is a hypothesis
(`SearchResult`), which is proved to be equivalent to the lower bound.

## Layout

- `src/`: Rust. `dp.rs` checker A, `bin/scan.rs` exhaustive scans, `bin/cegar.rs` the skeleton search, `bin/anneal.rs` heuristic search, `bin/shapes_true.rs` ground truth for a control
- `checks/`: Python. `independent.py` checker B, `certify.py` re-check of the skeleton search, `known.py` the two examples on 20 vertices, `lean_certificates.py` writes the certificates that Lean checks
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

Apache-2.0, see `LICENSE` and `NOTICE`. The problem, the definitions, the 20-vertex example and its construction
are due to de Azevedo, Colucci and Wakabayashi. The Lean proof of Tutte's f-factor theorem is by
Juan Pablo Traverso Gianini.

AI use: code, proofs and documents were written with Claude (Anthropic) under the author's
direction.
