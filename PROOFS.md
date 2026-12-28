# Proofs

Everything the computations rely on, proved here. Graphs are finite and simple; n is the
order of G. *P(k)*: n > k, and every k-set is the leaf set of a spanning tree. *P(2)*: every two
vertices are joined by a Hamiltonian path (for n ≥ 3). *Example*: a graph with P(3) and without P(2).
A tree with exactly three leaves has one vertex of degree 3 (the *branch vertex*) and all
other non-leaves have degree 2. c(F) is the number of components of F.

Sections 3 to 5 are also proved in Lean, in `lean/`. The names of the Lean theorems are given
in brackets; [lean/README.md](lean/README.md) lists them.

## 1. Basic facts

**1.1.** *If G has P(3) and n ≥ 5, then G is 4-connected; in particular its minimum degree
is at least 4.* (Also stated in the paper.)
Deleting three leaves from a tree leaves a tree, so G−X is connected for every 3-set X.
If a set X with |X| ≤ 2 separated G, we could move vertices from the components into X,
keeping two components non-empty, until |X| = 3 (possible since n−3 ≥ 2). Contradiction.

**1.2.** *Let G have P(3). If |S| = 3 then G−S is connected. If |S| ≥ 4 then
c(G−S) ≤ |S|−1.*
Take a spanning tree T with three leaves in S. Deleting S from T leaves
1 + Σ_{s∈S}(d_T(s)−1) − e_T(S) components, where e_T(S) counts tree edges inside S. Three
vertices of S contribute 0 to the sum, the others at most 1 each, plus 1 more if the branch
vertex is in S, which is impossible if |S| = 3.

**1.3.** *Fix x, y in an example G with no Hamiltonian x–y path. Adding an edge keeps P(3).
So we may add edges as long as no Hamiltonian x–y path appears; in particular we may assume
that xy is an edge* (for n ≥ 3 no Hamiltonian x–y path uses xy).

**1.4.** *Let G have no Hamiltonian x–y path, and let u, v be non-adjacent with
d(u)+d(v) ≥ n+1. Then G+uv has no Hamiltonian x–y path either.* (Bondy–Chvátal closure.)
Suppose p₁…p_n is one, with p₁=x, p_n=y, u=p_i, v=p_{i+1}. Let
A = {j ≤ n−1 : u ~ p_j} and B = {j ≤ n−1 : v ~ p_{j+1}}, adjacency in G. Neither contains
i, |A| ≥ d(u)−1 and |B| ≥ d(v)−1, so |A|+|B| ≥ n−1 > n−2 and some j lies in both.
If j < i, then p₁…p_j p_i p_{i−1}…p_{j+1} p_{i+1}…p_n is a Hamiltonian x–y path of G; if
j > i, then p₁…p_i p_j p_{j−1}…p_{i+1} p_{j+1}…p_n is one. Contradiction.
*Hence an edge-maximal example satisfies d(u)+d(v) ≤ n for all non-adjacent u, v.*
Applied to H ∨ K₂: an edge-maximal non-traceable H satisfies d_H(u)+d_H(v) ≤ |H|−2.

## 2. Join factors

Let G = H ∨ K₂ be an example, H connected with at least 4 vertices. By Prop. A.2 of the
paper, H is non-traceable and every vertex is a leaf of a spanning tree with 3 leaves.

**2.1.** *H is 2-connected:* if v is a leaf of a spanning tree, H−v is connected.
**2.2.** *c(H−S) ≤ |S|+1 for every non-empty S:* choose the tree with a leaf in S and count as
in 1.2.
**2.3.** *Adding an edge to H keeps the property as long as H stays non-traceable:* the
trees survive.

## 3. Covers

A *cover* of (G,x,y) is a spanning subgraph consisting of an x–y path and any number of disjoint
cycles (each of length ≥ 3). Without cycles it is a Hamiltonian x–y path.

**Theorem 3.1.** *Let k ≥ 3, let G have P(k), and let x ≠ y be two vertices such that (G,x,y) has no
cover. Then n ≥ 10(k−1).* [`LeafConnected.hasCover`]

For k = 3 this says n ≥ 20. The bound is attained for every k (Section 5).

**Corollary 3.2.** *An example of order n ≤ 19 has a cover with at least one cycle for each pair x, y
without a Hamiltonian x–y path.* [`structure_theorem`]

### What prevents a cover

Let S, T be disjoint sets of vertices. From here on, *component* means component of G−S−T, and q is
the number of components. For a set C of vertices, e(C,T) is the number of edges between C and T. The pair
(S,T) is an *obstruction* if

- (a) every t ∈ T has at least two neighbours outside S;
- (b) every vertex of a component has at most one neighbour in T;
- (c) for every component C, e(C,T) is odd and at least 3;
- (d) D + 2|S| ≤ 2|T| + q, where D = Σ_{t∈T} d_{G−S}(t).

**Theorem 3.3.** *Let k ≥ 3, let G have P(k), and let x ≠ y. Then (G,x,y) has no cover if and only if there is an
obstruction (S,T) with |S| = k−1 and x, y ∈ S.* [`LeafConnected.not_hasCover_iff`]

**Lemma 3.4.** *If (S,T) is an obstruction, then n ≥ 10|S|. If n = 10|S|, then |T| = 3|S|, no two vertices of
T are adjacent, each has exactly two neighbours outside S, and there are 2|S| components, with
three vertices each, each of which has exactly one neighbour in T.* [`Obstruction.ten_mul_le`,
`Obstruction.of_card_eq`]

*Proof.* By (b) and (c) every component has at least three vertices. Also D ≥ 3q by (c), and D ≥ 2|T| by (a).
With (d), 2|T| ≥ D − q + 2|S| ≥ 2q + 2|S| and q ≥ D − 2|T| + 2|S| ≥ 2|S|. So |T| ≥ q + |S| ≥ 3|S|, and
n ≥ |S| + |T| + 3q ≥ 10|S|. If n = 10|S|, all these are equalities. ∎

Theorem 3.1 follows from 3.3 and 3.4.

### An identity

Let f(x) = f(y) = 1 and f(v) = 2 otherwise, and f(A) = Σ_{v∈A} f(v). Let R be a spanning subgraph, L a
set of vertices, and b: V → ℕ a function with

  d_R(v) + [v ∈ L] = f(v) + b(v) for all v.

Let S, T be disjoint. A component C is *odd* if f(C) + e(C,T) is odd, and q_f is the number of odd components.
Then there are integers m_C ≥ 0, one for each component, and r ≥ 0 with

  (1) f(S) + D + |L| + b(V) = f(T) + q_f + 2(Σ_C m_C + r + |S∩L|),
  (2) e_R(C,S) + u(C,T) + |C∩L| + b(C) = [C is odd] + 2m_C for every component C,

where e_R counts edges of R and u counts edges of G that are not in R. [`main_identity`]

*Proof.* Adding up degrees in C, f(C) + b(C) − |C∩L| = 2e_R(C) + e_R(C,S) + e(C,T) − u(C,T). So the left side
of (2) has the parity of f(C) + e(C,T), which defines m_C. Adding up degrees in S and in T,

  d_R(S) − d_R(T) + D = 2e_R(S) + 2u(T) + Σ_C (e_R(C,S) + u(C,T)).

Insert d_R = f + b − [· ∈ L] and (2). This gives (1) with r = e_R(S) + u(T) + b(T). ∎

There are two uses. A cover is a spanning subgraph with degrees f, so (1) holds for it with L = ∅ and b = 0.
(Conversely, a spanning subgraph with degrees f is a cover: x and y are its only odd vertices, so they lie
in one component, a path.) And let R be a spanning tree with leaf set {x,y} ∪ L, where x, y ∉ L. Then (1)
holds with b(v) = d_R(v) − 2 for inner vertices and b(v) = 0 for leaves. The numbers d_R(v) − 2 add up to −2, so
b(V) = |L|, and the left side of (1) is f(S) + D + 2|L|.

### Proof of Theorem 3.3

*An obstruction with x, y ∈ S excludes a cover.* By (c), and since f = 2 outside S, all components are
odd. If there were a cover, (1) would give f(S) + D ≥ f(T) + q, i.e. 2|S| − 2 + D ≥ 2|T| + q, against (d).

*Without a cover there is an obstruction.* If n = k+1, then G is complete: the tree whose leaves are all vertices
except u is a star with centre u. A complete graph has Hamiltonian paths. So n ≥ k+2. Then deleting at most k
vertices leaves G connected: if a set X with |X| ≤ k separated G, we could move vertices into X, keeping
two components non-empty, until |X| = k; but deleting the leaves of a tree leaves a tree. So every
separating set has at least k+1 elements, and every degree is at least k+1.

Tutte's f-factor theorem: a spanning subgraph with degrees f exists if and only if f(S) + D ≥ f(T) + q_f for
all disjoint S, T. So there are S, T with f(S) + D < f(T) + q_f. Both sides have the same parity, by (1) for any
tree, so

  (∗) f(S) + D + 2 ≤ f(T) + q_f.

*Step 1: S contains at most k−3 vertices besides x and y.* Otherwise there is a set L ⊆ S∖{x,y} with
|L| = k−2, and (1) for a tree with leaves {x,y} ∪ L gives f(S) + D ≥ f(T) + q_f.

*Step 2: |S| = k−1 and x, y ∈ S.* Write s = |S|. By Step 1, s ≤ k−1, with equality only if x, y ∈ S. Suppose
s ≤ k−2. Every degree is at least k+1, so D ≥ (k+1−s)|T| ≥ 3|T|. By (∗),

  q ≥ q_f ≥ f(S) + D + 2 − f(T) ≥ D + 2 − 2|T| ≥ D/3 + 2.

In particular there are two components, so S ∪ T separates each of them from another one, and each has at least k+1
neighbours in S ∪ T. So e(C,T) ≥ k+1−s ≥ 3 for every C, and D ≥ 3q ≥ D + 6. Contradiction.

*Step 3.* Now f = 2 outside S. A vertex of T has at least k+1−|S| = 2 neighbours outside S, which is (a). So D ≥ 2|T|, and
(∗) gives q ≥ f(S) + 2 = 2(k−1). As in Step 2, e(C,T) ≥ k+1−|S| = 2 for every component C.

*Step 4.* Let v be a vertex of a component C. Take a tree R with the leaves S ∪ {v}, i.e. L = (S∖{x,y}) ∪ {v}, with
|L| = k−2 and |S∩L| = k−3. By (1) and (∗), Σ_C m_C + r = 0. So the left side of (2) is at most 1, and since
v ∈ C∩L, it is exactly 1: C is odd, and e_R(C,S) = u(C,T) = 0. So all edges between C and T
belong to R. As v is a leaf of R, it has at most one neighbour in T. This is (b), and e(C,T) is odd, hence at
least 3. This is (c). Finally (∗) with f(S) = 2|S| − 2, f(T) = 2|T| and q_f = q is (d). ∎

### Trees

**Lemma 3.5.** *If (S,T) is an obstruction, then every spanning tree of G has a leaf outside S. So G does not
have P(l) for any 2 ≤ l ≤ |S|.* [`Obstruction.exists_leaf`]

*Proof.* Suppose all leaves of the spanning tree R are in S. Let x, y be two of them and L the others. Then
|S∩L| = |L| in (1), so f(S) + D ≥ f(T) + q, against (d). ∎

**Corollary 3.6.** *Let k ≥ 3, let G have P(k), and let (G,x,y) have no cover for some x ≠ y. Then G does not have
P(l) for any 2 ≤ l < k.* [`LeafConnected.not_leafConnected_of_not_hasCover`]

### More leaves

A spanning tree with leaf set L has n−1 edges, degree 1 at the vertices of L, and degree at least 2 at all others.

**Theorem 3.7.** *Let k ≥ 3, let G have P(k) and k+2 ≤ n < 10(k−1), and let L be a set of l vertices, 2 ≤ l < k. Then
G has a spanning subgraph with at most n−1 edges, with degree 1 at the vertices of L and degree at least 2 at all others.*
[`LeafConnected.exists_leaf_degrees`]

So below 10(k−1) vertices, counting degrees is never the reason why a graph with P(k) does not have P(l). (For n = k+1 the
graph is complete.) With 10(k−1) vertices it can be the reason, for all l at once: if (S,T) is an obstruction, there is no such subgraph for any
L ⊆ S with |L| ≥ 2. [`Obstruction.not_hasLeafDegrees`, `exists_graph_without_leaf_degrees`]

*Proof.* A cover of two vertices x, y ∈ L is such a subgraph for {x,y}. Let F be one for a set L′, let z ∉ L′, and let
|L′| ≤ k−2. We change F into one for L′ ∪ {z}. While z has more than one neighbour in F, remove an edge zu. If u ∉ L′ and u
still has two edges, that is all. Otherwise u has at most one edge left. In G it has at least k+1 neighbours, and at
most k−1 of them are in L′ ∪ {z}. So it has a neighbour w outside L′ ∪ {z} with uw not in F. Add uw.

Now let (S,T) be an obstruction, and F such a subgraph for L ⊆ S. Let x, y ∈ L, let L₀ be the rest of L, and b(v) = d_F(v) − 2
outside L and 0 on L. As F has at most n−1 edges, b(V) ≤ |L₀|. So (1) gives f(S) + D ≥ f(T) + q, against (d). ∎

## 4. Search by skeleton

This section is proved in Lean as `exists_admissible`, with one theorem for each of the clause families below
(`lean/LeafConnectedness/Clauses.lean`).

Suppose an example of order 7 ≤ n ≤ 19 exists. Choose x, y without a Hamiltonian x–y path and
add the edge xy (1.3). By 3.2 there is a cover. Choose a *smallest* one: as few cycles
as possible, and among those a path as short as possible. Its shape is (a; c₁ ≤ … ≤ c_r)
with a ≥ 2, r ≥ 1, c_i ≥ 3 and a + Σc_i = n. Label G so that the path is 0, 2, 3, …, a−1, 1 and the
cycles occupy consecutive blocks. Then all of the following hold, and `cegar` uses nothing else.

- **S** The edges of the skeleton and the edge 01 are present.
- **D** Every vertex has degree ≥ 4 (1.1), so it has a neighbour in every set of n−4 others.
- **H** For every Hamiltonian 0–1 path of the complete graph, some edge of it is absent.
- **C** For every cover smaller than the skeleton (fewer cycles, or as many cycles and a shorter
  path), some edge of it is absent.
- **N** Let F be a graph on the same vertices in which some triple is not the leaf set
  of a spanning tree. Then G is not a subgraph of F: some non-edge of F is an edge of G.

These hold for *every* labelling of G that has the skeleton in place, so any relabelled image of such a
clause that keeps the skeleton in place is again valid, and adding clauses lazily is
sound: each is true in isolation, whenever it was found.

- **B** (symmetry breaking) Among the labellings with the skeleton in place we may choose one.
  Let p₀…p_{a−1} be the path and Z the first cycle. Reversing the path swaps x and y, and all
  conditions are symmetric in x, y. If Z has neighbours on the path, let i₀ be the least i such
  that p_i has a neighbour on Z, and j₀ the least j such that p_{a−1−j} has one; reverse the
  path if necessary so that i₀ ≤ j₀. Then: if p_{a−1−i} has a neighbour on Z, so does one of p₀, …, p_i.
  After that, rotate each cycle Z' separately so that the first path vertex with a neighbour
  on Z' is adjacent to the vertex of Z' with the smallest label. Rotations do not change
  which path vertices have neighbours on which cycle, so the first choice survives. Then: if p_i is adjacent
  to a vertex of Z', either p_i is adjacent to the first vertex of Z' or some earlier p_{i'} has a
  neighbour on Z'.

So if the clauses found for a shape are unsatisfiable, no example has a smallest cover
of that shape; if this holds for all shapes of order n, no example has order n.
For the orders 7 to 12 Lean's kernel has checked that they are unsatisfiable for every shape
[`not_admissible_of_order_le_twelve`]. So up to twelve vertices it is a theorem in Lean that P(3) implies P(2)
[`LeafConnected.hamiltonConnected_of_card_le_twelve`].
Conversely, a satisfying assignment to which no clause can be added is an example.

## 5. The bound is attained

Let M be a cubic multigraph (parallel edges and loops are allowed) on 2m vertices, so with 3m edges. Subdivide every
edge, and replace every vertex by a triangle, so that each of the three edge ends at the vertex gets its own vertex of
the triangle, a *port*. The result H(M) has 6m ports and 3m further vertices, one for each edge of M, which is
adjacent to the two ports at its ends. Let G(M) = H(M) ∨ K_m. It has 10m vertices. For M = K₄ this is the
20-vertex graph of the paper, whose construction this is.

**Theorem 5.1.** *Let M be connected and without a bridge. Then G(M) has P(m+1), it does not have P(l) for any
2 ≤ l ≤ m, and no two vertices of K_m have a cover.* [`inflate_extremal`]

So the bound in 3.1 is attained for every k ≥ 3: 10(k−1) is the least order of a graph with P(k) in which some pair has
no cover. [`least_order_without_cover`]

*The negative part.* Let S be the vertices of K_m, and T the vertices that come from edges of M. The components are the
2m triangles, and (S,T) is an obstruction: each t ∈ T has two neighbours outside S, each port has one neighbour in T,
each triangle has three edges to T, and D + 2|S| = 6m + 2m = 2|T| + q. So two vertices of S have no cover (first part of the
proof of 3.3), and 3.5 applies.

**Lemma 5.2.** *Say that H has property (s,c) if any s vertices of H are leaves of a spanning tree with at most c leaves.
If H has (s,c), s+1 ≤ c and |H| ≥ s+2, then H ∨ K₁ has (s+1,c).* [`LeafGuaranteed.succ`]

*Proof.* Let w be the new vertex and Y a set of s+1 vertices.

*w ∈ Y.* Take a tree of H for Y∖{w}. If it has a leaf that is not in Y, hang w on it. Otherwise it has s leaves; hang w on
any vertex that is not in Y.

*w ∉ Y.* Let y ∈ Y, and take a tree of H for Y∖{y}. If y is not a leaf and there is a leaf l ∉ Y, take l as the root, join w
to l, and give the children of y to w. Now y is a leaf, l and w are not, and all else is as before. In the remaining
cases put w in the place of y, joined to all neighbours of y, and hang y on w. If y was a leaf, the leaves are the same
as before. If not, all leaves were in Y, and they still are, so there are at most |Y| ≤ c. ∎

So if every vertex of H is a leaf of a spanning tree with at most m+1 leaves, then H ∨ K_m has (m+1,m+1), which is
P(m+1).

**Lemma 5.3.** *Let M be connected and without a bridge. Then every vertex of H(M) is a leaf of a spanning tree with exactly
m+1 leaves.* [`leafTree_inflate`]

*Proof.* Let t₀ be an edge of M, and choose one of its ends, at the vertex i₀. As t₀ is not a bridge, M has a spanning
tree Q without t₀. Take i₀ as its root. The head of an edge of Q is its end at the child. The other edges, m+1 of
them, also get heads: at different vertices, and the head of t₀ is the chosen end. This is possible by Hall's
theorem. Every vertex has an edge of Q, so at most two ends of other edges, and i₀ has at most one besides the chosen end
of t₀. So for a set A of other edges without t₀, with N vertices different from i₀ at their ends, 2|A| ≤ 2N + 1, and
|A| ≤ N.

Now join each vertex of T that belongs to an edge of Q to both its ports, and each other one only to the port that is not
its head. In the triangle of a vertex i, at most one port is the head of an edge outside Q; it is not joined to T. If there is
one, join it to the other two ports; if there is none, join the head of the edge of Q at i to the other two. This is a
spanning tree. Its leaves are the m+1 vertices of T that belong to edges outside Q, among them t₀. In this tree the
port p at the chosen end of t₀ is joined exactly to the other two ports of its triangle. Join these two with each other
instead, and join p to t₀. Now p is a leaf, and t₀ is not. ∎

**Theorem 5.4.** *Let k ≥ 3, and let G have P(k) and order 10(k−1). Some pair of vertices of G has no cover if and only if
G is a spanning subgraph of G(M) for a connected cubic multigraph M without a bridge on 2(k−1) vertices.*
[`LeafConnected.extremal_iff`]

*Proof.* If G is such a subgraph, a cover in G would be one in G(M), and 5.1 applies. Conversely, 3.3 gives an obstruction
with |S| = k−1, and 3.4 describes it. Let M have the components as vertices and the elements of T as edges, each
joining the components of its two neighbours outside S. It is cubic, and G is a spanning subgraph of G(M). For t ∈ T the set
S ∪ {t} has k elements, so G−S−t is connected (proof of 3.3), and so is M without the edge t. ∎

For k = 3 there are two connected cubic multigraphs without a bridge on four vertices: K₄, and the ring with two double edges.
Both give examples of order 20, and these are not isomorphic: two parallel edges give an induced cycle of length 6,
and the graph from K₄ has none. So the example of order 20 is not unique. [`two_examples`]
