# leaf-connectedness

What is the smallest order of a graph that is 3-leaf-connected but not Hamilton-connected?

A graph is *k-leaf-connected* if every set of k vertices is exactly the leaf set of some
spanning tree. For k = 2 this is Hamilton-connectedness. Gabriel de Azevedo, Lucas Colucci
and Yoshiko Wakabayashi ([arXiv:2612.38278](https://arxiv.org/abs/2612.38278)) showed that
3-leaf-connected does not imply Hamilton-connected, with an example on 20 vertices. They
do not claim that it is the smallest. This repository looks for smaller examples and proves
lower bounds.

**Status: the smallest order is at most 20 (their example) and at least 17 (verified here).**
A search that has not been re-checked yet also excludes order 17. Orders 18 and 19 are
open and being computed. No smaller example was found.

## A structure theorem

> Let G be 3-leaf-connected, and let x and y be two vertices with no Hamiltonian path between
> them. If G has fewer than 20 vertices, then G has a spanning subgraph that consists of
> an x–y path and at least one cycle, all disjoint.

So below 20 vertices, counting degrees can never be the reason why the Hamiltonian path is missing. The bound is
sharp: the 20-vertex example has no such subgraph. The proof uses Tutte's f-factor
theorem and no computer ([PROOFS.md](PROOFS.md), Theorem 3.1). It has not been peer reviewed. The
lower bounds from order 12 up rest on it.

Details are in [REPORT.md](REPORT.md), proofs in [PROOFS.md](PROOFS.md), checks and
failures in [CONTROLS.md](CONTROLS.md).

## Claims and their trust level

| Claim | Trust level |
|---|---|
| The paper's 20-vertex graph is an example | verified by two independent checkers |
| No example of order ≤ 11 | exhaustive enumeration, graph counts equal to OEIS |
| No example H ∨ K₂ with H of order ≤ 11 | exhaustive enumeration, graph counts equal to OEIS |
| An example of order < 20 contains a spanning x–y path plus disjoint cycles | proof in PROOFS.md (Theorem 3.1), not peer reviewed |
| No example of order 12 to 16 | Theorem 3.1 and SAT; every clause re-derived by separate code, every DRAT proof checked by dratify |
| No example of order 17 | the same search; independent re-check not finished, so not verified |
| Orders 18 and 19 | open |

## Layout

- `src/`: Rust. `dp.rs` checker A, `bin/scan.rs` exhaustive scans, `bin/cegar.rs` the skeleton search, `bin/anneal.rs` heuristic search, `bin/shapes_true.rs` ground truth for a control
- `checks/`: Python. `independent.py` checker B, `certify.py` re-check of the skeleton search
- `data/`: the paper's graph and the logs of all runs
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

## License and credit

Apache-2.0, see `LICENSE` and `NOTICE`. The problem, the definitions and the 20-vertex example
are due to de Azevedo, Colucci and Wakabayashi.

AI use: code, proofs and documents were written with Claude (Anthropic) under the author's
direction.
