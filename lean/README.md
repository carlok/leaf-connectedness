# Lean files

Lean v4.37.1 with Mathlib v4.37.1. There is no `sorry`, and every theorem uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`. Lean checks the proofs; whether the statements say what they should is for the reader
to judge.

## What to read

- `LeafConnectedness/Statements.lean`: five main theorems in Mathlib's own terms, without any definition of this library.
- `LeafConnectedness/Defs.lean`: `LeafConnected G k` and `HamiltonConnected G`.
- `LeafConnectedness/Cover.lean`: `IsCover` and `HasCover`, a path from x to y and disjoint cycles.
- `LeafConnectedness/Search.lean`: `Admissible`, the constraints of the SAT search.
- `LeafConnectedness/Main.lean`: the answer for k = 3, and its only hypothesis, `SearchResult`.

## Statements

n is the number of vertices. *The paper* is [arXiv:2612.38278](https://arxiv.org/abs/2612.38278).

| Statement | Lean |
|---|---|
| Hamilton-connected means 2-leaf-connected (n ≥ 3) | `hamiltonConnected_iff` |
| **k = 3** | |
| A 3-leaf-connected graph with n < 20 has, for any x and y without a Hamiltonian path, an x–y path and at least one cycle, all disjoint, that contain every vertex | `structure_theorem` |
| Given `SearchResult`, 20 is the smallest order of a graph that is 3-leaf-connected and not Hamilton-connected | `smallest_order` |
| `SearchResult` is equivalent to the lower bound | `searchResult_iff` |
| A 3-leaf-connected graph with n ≤ 12 is Hamilton-connected, without any hypothesis | `LeafConnected.hamiltonConnected_of_card_le_twelve` |
| An example on 5 to 19 vertices gives a graph that satisfies the constraints of the search | `exists_admissible` |
| Each family of clauses of the search holds in such a graph | `Admissible.clause_S_path`, `Admissible.clause_S_cycle`, `Admissible.clause_S_ends`, `Admissible.clause_D`, `Admissible.clause_HC`, `Admissible.clause_B_rotate`, `Admissible.clause_B_reverse`, `Admissible.clause_N` |
| The graph of the paper is an example; its first part is the graph in `data/paper.g6` | `paperGraph_example`, `inflate_tetra_adj` |
| There are two examples on 20 vertices that are not isomorphic | `two_examples` |
| The 3-leaf-connected graphs with 20 vertices in which some two vertices have no cover are exactly those that arise from one of these two by deleting, possibly, the edge between the two hubs, and at each port at most one edge to a hub | `twenty_iff` |
| A connected cubic multigraph without a bridge on four vertices is K₄ or the ring with two double edges | `tetra_or_ring` |
| **k ≥ 3** | |
| In a k-leaf-connected graph with n < 10(k−1), any two vertices have a cover | `LeafConnected.hasCover` |
| 10(k−1) is the least order of a k-leaf-connected graph in which some two vertices have no cover | `least_order_without_cover` |
| Two vertices have no cover if and only if there is an obstruction | `LeafConnected.not_hasCover_iff` |
| If two vertices have no cover, the graph is not l-leaf-connected for any l < k | `LeafConnected.not_leafConnected_of_not_hasCover` |
| Connected cubic multigraphs without a bridge give graphs that attain the bound. The construction is the paper's; Proposition A.1 there is the case of Moon graphs, without the part about covers | `inflate_extremal` |
| With k+2 ≤ n < 10(k−1) and 2 ≤ l < k, every set L of l vertices has a spanning subgraph with at most n−1 edges, degree 1 on L and at least 2 elsewhere; for n = 10(k−1) this can fail for every l at once | `LeafConnected.exists_leaf_degrees`, `Obstruction.not_hasLeafDegrees`, `exists_graph_without_leaf_degrees` |
| With n = 10(k−1), some two vertices have no cover if and only if the graph is a spanning subgraph of one of these | `LeafConnected.extremal_iff` |
| In such a graph only edges at the k−1 vertices adjacent to everything can be missing: those between them, and at most one at each vertex of a triangle | `LeafConnected.exists_core`, `Obstruction.adj_of_card_eq` |
| There is a graph on 10(k−1) vertices that is k-leaf-connected and not l-leaf-connected for any l < k; in particular it is not Hamilton-connected (the paper for l = k−1) | `exists_leafConnected_only`, `exists_not_hamiltonConnected` |
| **Results of the paper, by de Azevedo, Colucci and Wakabayashi** | |
| k-leaf-connected implies weakly (k−1)-leaf-connected (k ≥ 3), and weakly (k+1)-leaf-connected (n ≥ k+2) (5.1, 5.2) | `LeafConnected.weaklyLeafConnected_pred`, `LeafConnected.weaklyLeafConnected_succ` |
| In a 3-leaf-connected graph every vertex is an end of a Hamiltonian path (5.1) | `LeafConnected.homogeneouslyTraceable` |
| A k-leaf-connected graph, k ≥ 3, has a spanning tree with at most ⌈k/2⌉ leaves; a 4-leaf-connected graph has a Hamiltonian path (6.2, 6.3) | `LeafConnected.exists_few_leaves`, `LeafConnected.traceable` |
| **In Mathlib's own terms** | `exists_graph_leaf_sets`, `exists_path_and_cycles`, `exists_graph_without_path_and_cycles`, `exists_graph_twenty`, `exists_isHamiltonian_of_card_le_twelve` |

## The hypothesis

`SearchResult` says that no graph satisfies the constraints `Admissible` for a shape of order 13 to 19. This is what the SAT
search found and `checks/certify.py` re-checked, outside Lean. Two links are not in Lean: that `certify.py` accepts only
clauses of the families in `Clauses.lean`, and that these clauses are unsatisfiable for every shape.

For the orders 7 to 12 both links are in Lean. `Certificates/` has a certificate for each of the 58 shapes, written by
`checks/lean_certificates.py`: descriptions of clauses, and lemmas with hints from an LRAT proof by CaDiCaL. `check` derives every
clause from its description and checks every lemma. `not_admissible_of_check` says that no graph satisfies the constraints
if the result is `true`, and `mem_shapes` that no shape is missing. Lean's kernel evaluates `check`; no compiled code is trusted
(`decide +kernel`, not `native_decide`). In these numbers the last hexadecimal digits come first: the family, then vertices and lengths.

`Certificates/Order20.lean`, written by `checks/lean_order20.py`, belongs to `leafConnected_tetra` and `leafConnected_ring`. It has a spanning tree for
every set of three vertices.

## Files

| File | Content |
|---|---|
| `Defs`, `Count`, `Tree` | definitions; numbers of neighbours; separating sets and degrees in a k-leaf-connected graph |
| `Deficiency`, `Structure` | the identity (1), obstructions, and the structure theorem (PROOFS.md, Section 3) |
| `Cover` | covers as explicit paths and cycles, and as degrees |
| `Rooted`, `Cone` | spanning trees given by parents; adding vertices adjacent to everything |
| `Cubic`, `Extremal` | inflated cubic multigraphs and their spanning trees; the obstruction, a ring for every size, K₄ |
| `General`, `Degrees`, `Classification` | the theorems for all k ≥ 3; leaf sets of any size below k; all graphs that attain the bound |
| `Search`, `Clauses`, `Small`, `Main` | completeness of the search (PROOFS.md, Section 4); the clauses; orders up to 6; the answer for k = 3 |
| `Tough`, `ListCover`, `Sources` | clauses from short descriptions: vertex cuts, covers given by lists, and the others |
| `Rup`, `Checker`, `Shapes`, `Certificates/`, `UpToTwelve` | unit propagation; the check of a certificate; all shapes of an order; the certificates; orders up to 12 |
| `Order20`, `TwentyList`, `FourVertices` | checking spanning trees of graphs on 20 vertices; all graphs of order 20 that attain the bound |
| `TwoExamples`, `Weak`, `Statements` | two examples on 20 vertices; weak leaf-connectedness and traceability; the statements in Mathlib's terms |
| `FFactor/` | Tutte's f-factor theorem, by Juan Pablo Traverso Gianini |

`FFactor/` is [tutte-f-factor](https://github.com/jtraverso/tutte-f-factor) (Apache-2.0) in the form in which
[LeanPool](https://github.com/LeanPool/lean-pool) carries it. Only the module names in the imports are changed.

## Check

```bash
lake exe cache get
```

```bash
lake build
```

```bash
sh check.sh
```

The last command prints the axioms of the theorems above. With `sh check.sh nanoda` it also exports them, with everything
they depend on, and has them checked by [nanoda](https://github.com/ammkrn/nanoda_lib), which is independent of Lean's kernel.
Exporter and checker come with the Lean toolchain. This takes less than a minute after the build.
