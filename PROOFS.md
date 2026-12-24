# Proofs

Everything the computations rely on, proved here. Graphs are finite and simple; n is the
order of G. *P(3)*: every 3-set is the leaf set of a spanning tree. *P(2)*: every two
vertices are joined by a Hamiltonian path. *Example*: a graph with P(3) and without P(2).
A tree with exactly three leaves has one vertex of degree 3 (the *branch vertex*) and all
other non-leaves have degree 2. c(F) is the number of components of F.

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

## 3. An example of order below 20 contains a path plus cycles

A *cover* of (G,x,y) is a spanning subgraph consisting of an x–y path and k ≥ 0 disjoint
cycles (each of length ≥ 3). With k = 0 it is a Hamiltonian x–y path.

**Theorem 3.1.** *Let G have P(3) and let x, y be vertices without a Hamiltonian x–y path.
If (G,x,y) has no cover, then n ≥ 20.*

The bound is attained by the paper's graph.

*Proof.* By 1.1 G is 4-connected (n ≤ 4 cannot occur: P(3) with n = 4 forces K₄). Let
f(x) = f(y) = 1 and f(v) = 2 otherwise. A cover is exactly a spanning subgraph with degrees
f: x and y are its only odd vertices, so they lie in one component, a path. For g: V → ℕ
and disjoint S, T ⊆ V put

  δ_g(S,T) = g(S) + Σ_{t∈T} (d_{G−S}(t) − g(t)) − q_g(S,T),

where q_g(S,T) is the number of components C of G−S−T with g(C) + e(C,T) odd ("g-odd"
components). Tutte's f-factor theorem: a spanning subgraph with degrees g exists iff
δ_g(S,T) ≥ 0 for all S, T; moreover δ_g(S,T) ≡ g(V) (mod 2). As f(V) is even and there is
no cover, there are S, T with δ_f(S,T) ≤ −2. Fix them; "component" means component of G−S−T.

*Step 1: S ⊆ {x,y}, and every vertex outside S ∪ T ∪ {x,y} lies in an f-odd component.*
Let v ∉ {x,y}. Let R be a spanning tree with leaves x, y, v, branch vertex d, and degrees g.
Then g = f except g(v) = f(v)−1 and g(d) = f(d)+1, and δ_g(S,T) ≥ 0. So
δ_f − δ_g ≤ −2. The change of v contributes to δ_f − δ_g: +1 if v ∈ S, −1 if v ∈ T, and if v
lies in a component C it switches the parity of C. The change of d contributes −1 if
d ∈ S, +1 if d ∈ T, and a switch of parity otherwise. Each switch changes the count by
±1, and two switches of one component cancel. So the total is at least −2, and −2 needs a
contribution −1 from each of v and d. Hence v ∉ S, which gives S ⊆ {x,y}. And if v lies in a
component C, then d ∉ C, d ∉ S (as S ⊆ {x,y} and x, y are leaves of R), d ∉ T, so d lies in another
component, and C is f-odd (switching it must lower the number of odd components, i.e.
q_g = q_f − 2). Also δ_f(S,T) = −2 and

(∗) δ_g(S,T) = 0.

*Step 2: S = {x,y}.* Write s = |S|, τ = |T|, D = Σ_{t∈T} d_{G−S}(t), q = q_f(S,T). As
f(S) = s, δ_f = −2 reads q = 2 + s + D − f(T). Minimum degree 4 gives D ≥ (4−s)τ, and so,
since f(T) ≤ 2τ, q ≥ 2 + s. Hence S ∪ T separates G, every component C has at least 4
neighbours in S ∪ T, and e(C,T) ≥ 4−s. Summing over components, D ≥ (4−s)q.
 If s = 0: D ≥ 4(2 + D − f(T)), so 3D ≤ 4f(T) − 8 ≤ 8τ − 8, against D ≥ 4τ.
 If s = 1: D ≥ 3(3 + D − f(T)), so 2D ≤ 3f(T) − 9 ≤ 6τ − 9, against D ≥ 3τ.
So s = 2.

*Step 3: τ ≥ 6 and q ≥ 4.* Now f = 2 on T and on all components, so a component is f-odd iff
e(C,T) is odd; with e(C,T) ≥ 2 this gives e(C,T) ≥ 3 for f-odd C. So D ≥ 3q = 3(4 + D − 2τ),
i.e. D ≤ 3τ − 6. With D ≥ 2τ: τ ≥ 6 and q = 4 + D − 2τ ≥ 4.

*Step 4: every f-odd component C has at least 3 vertices.* Let v ∈ C and take R, g as in
Step 1. Write e_R for numbers of edges of R, and u(·) for numbers of edges of G−R. For a
component K, g(K) = 2e_R(K) + e_R(K,S) + e_R(K,T), and
Σ_{t∈T}(d_{G−S}(t) − g(t)) = 2u(T) + Σ_K u(K,T) − e_R(S,T). Therefore

  δ_g(S,T) = 2e_R(S) + 2u(T) + Σ_K [e_R(K,S) + u(K,T)] − q_g(S,T).

For a g-odd K, e_R(K,S) + u(K,T) ≡ g(K) + e(K,T) is odd, hence ≥ 1. So (∗) forces
e_R(K,S) = u(K,T) = 0 for every K that is not g-odd. By Step 1, C is such a component. So all
edges between C and T belong to R, and R has no edge between C and S. Counting degrees of
R in C: e(C,T) + 2e_R(C) = 2|C| − 1.
 If |C| = 1, then e(C,T) = 1, but e(C,T) ≥ 3.
 If |C| = 2, then e(C,T) = 3 and e_R(C) = 0, so v, a leaf of R, has exactly one neighbour in T and
the other vertex of C has two. The same argument with the other vertex in the role of v says
the opposite. Contradiction.

*Conclusion.* n ≥ |S| + |T| + 3q ≥ 2 + 6 + 12 = 20. ∎

**Corollary 3.2.** *An example of order n ≤ 19 has a cover with k ≥ 1 cycles for each pair x, y
without a Hamiltonian x–y path.*

## 4. Search by skeleton

Suppose an example of order 7 ≤ n ≤ 19 exists. Choose x, y without a Hamiltonian x–y path and
add the edge xy (1.3). By 3.2 there is a cover. Choose a *smallest* one: as few cycles
as possible, and among those a path as short as possible. Its shape is (a; c₁ ≤ … ≤ c_k)
with a ≥ 2, k ≥ 1, c_i ≥ 3 and a + Σc_i = n. Label G so that the path is 0, 2, 3, …, a−1, 1 and the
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
Conversely, a satisfying assignment to which no clause can be added is an example.
