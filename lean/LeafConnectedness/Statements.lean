module

public import LeafConnectedness.Main

/-!
# Main theorems in Mathlib's own terms

The same statements with the definitions of this library unfolded: only notions of Mathlib appear. A set `X`
of vertices is the leaf set of a tree `T` if `X` consists of the vertices with exactly one neighbour in `T`.
-/

@[expose] public section

namespace LeafConnectedness

/-- For every `k ≥ 3` there is a graph on `10 * (k - 1)` vertices in which every set of `k` vertices is the
leaf set of a spanning tree, but for no `l < k` every set of `l` vertices. -/
theorem exists_graph_leaf_sets {k : ℕ} (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (10 * (k - 1))),
      (∀ X : Finset (Fin (10 * (k - 1))), X.card = k →
        ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ X ↔ ∃! w, T.Adj v w) ∧
      ∀ l < k, ∃ X : Finset (Fin (10 * (k - 1))), X.card = l ∧
        ¬ ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ X ↔ ∃! w, T.Adj v w := by
  obtain ⟨G, hG, hG'⟩ := exists_leafConnected_only hk
  refine ⟨G, hG.2, fun l hl ↦ ?_⟩
  by_contra hno
  push Not at hno
  refine hG' l hl ⟨hl.trans hG.1, fun X hX ↦ ?_⟩
  exact hno X hX

/-- Let `k ≥ 3`, and let `G` be a graph with more than `k` and fewer than `10 * (k - 1)` vertices, in which
every set of `k` vertices is the leaf set of a spanning tree. Then for any two vertices `x` and `y` there is a
spanning subgraph with degree 1 at `x` and `y` and degree 2 at all other vertices: a path from `x` to `y` and
disjoint cycles. -/
theorem exists_path_and_cycles {k : ℕ} (hk : 3 ≤ k) {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hV : k < Fintype.card V) (hV' : Fintype.card V < 10 * (k - 1))
    (h : ∀ X : Finset V, X.card = k → ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ X ↔ ∃! w, T.Adj v w)
    {x y : V} (hxy : x ≠ y) :
    ∃ F ≤ G, (F.neighborSet x).ncard = 1 ∧ (F.neighborSet y).ncard = 1 ∧
      ∀ v, v ≠ x → v ≠ y → (F.neighborSet v).ncard = 2 := by
  classical
  obtain ⟨F, hF, hdeg⟩ := (hasCover_iff hxy).1 (LeafConnected.hasCover hk ⟨hV, h⟩ hV' hxy)
  simp only [nb_univ_eq_ncard] at hdeg
  exact ⟨F, hF, by rw [hdeg]; simp [coverDeg], by rw [hdeg]; simp [coverDeg],
    fun v h1 h2 ↦ by rw [hdeg, coverDeg_of_ne h1 h2]⟩

/-- The number `10 * (k - 1)` cannot be replaced by a larger one: for every `k ≥ 3` there is a graph with
that many vertices in which every set of `k` vertices is the leaf set of a spanning tree, and two vertices
`x` and `y` of it without such a subgraph. -/
theorem exists_graph_without_path_and_cycles {k : ℕ} (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (10 * (k - 1))),
      (∀ X : Finset (Fin (10 * (k - 1))), X.card = k →
        ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ X ↔ ∃! w, T.Adj v w) ∧
      ∃ x y, x ≠ y ∧ ¬ ∃ F ≤ G, (F.neighborSet x).ncard = 1 ∧ (F.neighborSet y).ncard = 1 ∧
        ∀ v, v ≠ x → v ≠ y → (F.neighborSet v).ncard = 2 := by
  obtain ⟨G, hG, -, x, y, hxy, hno⟩ := exists_graph hk
  refine ⟨G, hG.2, x, y, hxy, ?_⟩
  rintro ⟨F, hF, hx, hy, hv⟩
  refine hno ((hasCover_iff hxy).2 ⟨F, hF, fun v ↦ ?_⟩)
  rw [nb_univ_eq_ncard]
  by_cases h1 : v = x
  · rw [h1, hx]
    simp [coverDeg]
  · by_cases h2 : v = y
    · rw [h2, hy]
      simp [coverDeg]
    · rw [hv v h1 h2, coverDeg_of_ne h1 h2]

/-- Let `G` be a graph with 4 to 12 vertices in which every set of three vertices is the leaf set of a spanning
tree. Then any two vertices are joined by a Hamiltonian path. -/
theorem exists_isHamiltonian_of_card_le_twelve {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hV : 3 < Fintype.card V) (hV' : Fintype.card V ≤ 12)
    (h : ∀ X : Finset V, X.card = 3 → ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ X ↔ ∃! w, T.Adj v w)
    {x y : V} (hxy : x ≠ y) : ∃ p : G.Walk x y, p.IsHamiltonian :=
  LeafConnected.hamiltonConnected_of_card_le_twelve ⟨hV, h⟩ hV' x y hxy

/-- There is a graph on 20 vertices in which every set of three vertices is the leaf set of a spanning tree,
and two vertices that are not joined by a Hamiltonian path. -/
theorem exists_graph_twenty : ∃ G : SimpleGraph (Fin 20),
    (∀ X : Finset (Fin 20), X.card = 3 → ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ X ↔ ∃! w, T.Adj v w) ∧
      ∃ x y, x ≠ y ∧ ¬ ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨G, hG, hG'⟩ := exists_not_hamiltonConnected (k := 3) le_rfl
  refine ⟨G, hG.2, ?_⟩
  by_contra hno
  push Not at hno
  exact hG' hno

end LeafConnectedness
