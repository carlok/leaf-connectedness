module

public import LeafConnectedness.Cubic
public import LeafConnectedness.Structure

/-!
# The extremal graphs

Let `e` be a connected cubic multigraph without a bridge, with `2 * m` vertices. The graph
`join (inflate e) m` has `10 * m` vertices: the `6 * m` ports, the `3 * m` edges, and `m` vertices ("hubs")
adjacent to everything.

* It is `(m + 1)`-leaf-connected (`leafConnected_inflate`).
* The hubs and the edges form an obstruction (`obstruction_inflate`). So two hubs have no cover, and the
  graph is not `l`-leaf-connected for any `l ≤ m`.

The construction is due to de Azevedo, Colucci and Wakabayashi (arXiv:2612.38278, Appendix A). They take one
simple cubic graph of each order, the Moon graph, and show that the result is `(m + 1)`-leaf-connected and not
`m`-leaf-connected.

Two examples: `ring N` with `2 * (N + 1)` vertices, for every `N`; and `tetra`, the complete graph on four
vertices, which gives their 20-vertex graph.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {ι τ : Type*} [Fintype ι] [Fintype τ] {e : ι × Fin 3 ≃ τ × Bool} {m : ℕ}

/-- **The construction.** For `k = m + 1`: a connected cubic multigraph without a bridge on `2 * (k - 1)`
vertices gives a `k`-leaf-connected graph. -/
theorem leafConnected_inflate (hbr : ∀ t, (withoutEdge e t).Connected) (hι : Fintype.card ι = 2 * m)
    (hm : 1 ≤ m) : LeafConnected (join (inflate e) m) (m + 1) := by
  have h1 := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  have h2 : Fintype.card τ + 1 - Fintype.card ι = m + 1 := by omega
  refine leafConnected_join (fun u ↦ ?_) ?_
  · have h3 := leafTree_inflate hbr (by omega) u
    rwa [h2] at h3
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    omega

/-- The hubs. -/
def hubs (U : Type*) (m : ℕ) : Finset (U ⊕ Fin m) := univ.map .inr

/-- The vertices that come from the edges of the multigraph. -/
def edgeVertices (ι τ : Type*) [Fintype τ] (m : ℕ) : Finset (((ι × Fin 3) ⊕ τ) ⊕ Fin m) :=
  univ.map (Function.Embedding.inr.trans .inl)

omit [Fintype ι] in
theorem mem_hubs {U : Type*} {p : U ⊕ Fin m} : p ∈ hubs U m ↔ ∃ j, p = .inr j := by
  simp [hubs, eq_comm]

omit [Fintype ι] in
theorem mem_edgeVertices {p : ((ι × Fin 3) ⊕ τ) ⊕ Fin m} :
    p ∈ edgeVertices ι τ m ↔ ∃ t, p = .inl (.inr t) := by
  simp [edgeVertices, eq_comm]

/-- The hubs and the edges of the multigraph form an obstruction. -/
theorem obstruction_inflate [DecidableEq ι] [DecidableEq τ] (hι : Fintype.card ι = 2 * m) :
    Obstruction (join (inflate e) m) (hubs _ m) (edgeVertices ι τ m) := by
  classical
  set G := join (inflate e) m with hG
  set S := hubs ((ι × Fin 3) ⊕ τ) m with hS
  set T := edgeVertices ι τ m with hT
  have hadj : ∀ a b : (ι × Fin 3) ⊕ τ, G.Adj (.inl a) (.inl b) ↔ (inflate e).Adj a b := by
    intro a b
    refine ⟨fun h ↦ h.2 a b rfl rfl, fun h ↦ ⟨fun h1 ↦ h.ne (Sum.inl.inj h1), ?_⟩⟩
    rintro a' b' h1 h2
    rwa [← Sum.inl.inj h1, ← Sum.inl.inj h2]
  have hST : ∀ p, p ∉ S ∪ T ↔ ∃ q : ι × Fin 3, p = .inl (.inl q) := by
    intro p
    rw [mem_union, mem_hubs, mem_edgeVertices]
    rcases p with (q | t) | j <;> simp
  -- the neighbours of an edge of the multigraph
  have h1 : ∀ t, nb G (.inl (.inr t)) T = 0 := by
    intro t
    rw [nb_eq_zero]
    intro p hp
    obtain ⟨s, rfl⟩ := mem_edgeVertices.1 hp
    rw [hadj]
    exact id
  have h2 : ∀ t, nb G (.inl (.inr t)) (S ∪ T)ᶜ = 2 := by
    intro t
    have h3 : ({u ∈ (S ∪ T)ᶜ | G.Adj (.inl (.inr t)) u} : Finset _) =
        {.inl (.inl (e.symm (t, false))), .inl (.inl (e.symm (t, true)))} := by
      ext p
      rw [mem_filter, mem_compl, hST, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨q, rfl⟩, h4⟩
        have h5 : (e q).1 = t := (hadj _ _).1 h4
        have h6 : q = e.symm (t, (e q).2) := by rw [Equiv.eq_symm_apply, ← h5]
        cases h7 : (e q).2
        · left
          rw [h7] at h6
          rw [h6]
        · right
          rw [h7] at h6
          rw [h6]
      · rintro (rfl | rfl)
        · refine ⟨⟨_, rfl⟩, (hadj _ _).2 ?_⟩
          change (e (e.symm (t, false))).1 = t
          rw [Equiv.apply_symm_apply]
        · refine ⟨⟨_, rfl⟩, (hadj _ _).2 ?_⟩
          change (e (e.symm (t, true))).1 = t
          rw [Equiv.apply_symm_apply]
    rw [nb_def, h3, card_pair]
    simp
  -- a port has one neighbour among the edges
  have h3 : ∀ q : ι × Fin 3, nb G (.inl (.inl q)) T = 1 := by
    intro q
    rw [nb_def, card_eq_one]
    refine ⟨.inl (.inr (e q).1), ?_⟩
    ext p
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hp, h4⟩
      obtain ⟨t, rfl⟩ := mem_edgeVertices.1 hp
      have h5 : (e q).1 = t := (hadj _ _).1 h4
      rw [h5]
    · rintro rfl
      exact ⟨mem_edgeVertices.2 ⟨_, rfl⟩, (hadj _ _).2 rfl⟩
  -- the components are the triangles
  have h4 : ∀ (c : Comp G S T) (p q : ι × Fin 3), .inl (.inl p) ∈ cs c → .inl (.inl q) ∈ cs c →
      p.1 = q.1 := by
    intro c p q hp hq
    obtain ⟨hp1, hp2⟩ := mem_cs.1 hp
    obtain ⟨hq1, hq2⟩ := mem_cs.1 hq
    obtain ⟨w⟩ := ConnectedComponent.exact (hp2.trans hq2.symm)
    have key : ∀ (u v : (((S ∪ T : Finset _) : Set (((ι × Fin 3) ⊕ τ) ⊕ Fin m))ᶜ : Set _))
        (_ : (G.induce ((S ∪ T : Finset _) : Set _)ᶜ).Walk u v) (p q : ι × Fin 3),
        u.1 = .inl (.inl p) → v.1 = .inl (.inl q) → p.1 = q.1 := by
      intro u v w
      induction w with
      | nil =>
        intro p q h5 h6
        rw [Sum.inl.inj (Sum.inl.inj (h5.symm.trans h6))]
      | @cons u u' v huv _ ih =>
        intro p q h5 h6
        obtain ⟨r, hr⟩ := (hST u'.1).1 (by simpa using u'.2)
        have h7 : G.Adj u.1 u'.1 := huv
        rw [h5, hr, hadj] at h7
        exact h7.1.trans (ih r q hr h6)
    exact key _ _ w p q rfl rfl
  have h5 : ∀ c : Comp G S T, ∃ i, cs c = univ.image fun a : Fin 3 ↦ .inl (.inl (i, a)) := by
    intro c
    obtain ⟨u, hu⟩ := exists_mem_cs c
    obtain ⟨⟨i, a⟩, rfl⟩ := (hST u).1 (notMem_of_mem_cs hu)
    refine ⟨i, ?_⟩
    ext w
    rw [mem_image]
    constructor
    · intro hw
      obtain ⟨⟨j, b⟩, rfl⟩ := (hST w).1 (notMem_of_mem_cs hw)
      obtain rfl : i = j := h4 c _ _ hu hw
      exact ⟨b, mem_univ _, rfl⟩
    · rintro ⟨b, -, rfl⟩
      by_cases hab : a = b
      · rwa [← hab]
      · exact mem_cs_of_adj hu ((hadj _ _).2 ⟨rfl, hab⟩) ((hST _).2 ⟨_, rfl⟩)
  have h6 : ∀ c : Comp G S T, ∑ u ∈ cs c, nb G u T = 3 := by
    intro c
    obtain ⟨i, hi⟩ := h5 c
    rw [hi, sum_image (fun a _ b _ h ↦ by simpa using h), sum_congr rfl fun a _ ↦ h3 (i, a)]
    simp
  have h7 : 2 * m ≤ Fintype.card (Comp G S T) := by
    have h8 : ∀ i : ι, ∃ c : Comp G S T, .inl (.inl (i, 0)) ∈ cs c := fun i ↦
      exists_cs ((hST _).2 ⟨_, rfl⟩)
    choose f hf using h8
    rw [← hι]
    exact Fintype.card_le_of_injective f fun i j hij ↦ h4 (f i) _ _ (hf i) (by rw [hij]; exact hf j)
  have hTsum : ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) = 2 * #T := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp ↦ ?_
    obtain ⟨t, rfl⟩ := mem_edgeVertices.1 hp
    rw [h1, h2]
  refine ⟨?_, fun p hp ↦ ?_, fun c u hu ↦ ?_, fun c ↦ ?_, fun c ↦ (h6 c).ge, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨j, rfl⟩ := mem_hubs.1 hp
    obtain ⟨t, ht⟩ := mem_edgeVertices.1 hp'
    exact Sum.inr_ne_inl ht
  · obtain ⟨t, rfl⟩ := mem_edgeVertices.1 hp
    rw [h1, h2]
  · obtain ⟨q, rfl⟩ := (hST u).1 (notMem_of_mem_cs hu)
    exact (h3 q).le
  · rw [h6]
    decide
  · have h8 : #S = m := by simp [hS, hubs]
    rw [hTsum, h8]
    omega

/-! ### A ring for every size -/

/-- A ring of `N + 1` double edges, joined by single edges. The vertices are `(j, false)` and `(j, true)`; the
edges `(j, 0)` and `(j, 1)` join them, and `(j, 2)` joins `(j, true)` to `(j + 1, false)`. -/
def ring (N : ℕ) : (Fin (N + 1) × Bool) × Fin 3 ≃ (Fin (N + 1) × Fin 3) × Bool where
  toFun p := if p.2 = 2 then (if p.1.2 then ((p.1.1, 2), false) else ((p.1.1 - 1, 2), true))
    else ((p.1.1, p.2), p.1.2)
  invFun q := if q.1.2 = 2 then (if q.2 then ((q.1.1 + 1, false), 2) else ((q.1.1, true), 2))
    else ((q.1.1, q.2), q.1.2)
  left_inv := by
    rintro ⟨⟨j, b⟩, a⟩
    by_cases ha : a = 2
    · subst ha
      cases b <;> simp
    · simp [ha]
  right_inv := by
    rintro ⟨⟨j, a⟩, x⟩
    by_cases ha : a = 2
    · subst ha
      cases x <;> simp
    · simp [ha]

/-- The ring is connected and has no bridge. -/
theorem ring_connected (N : ℕ) (t : Fin (N + 1) × Fin 3) : (withoutEdge (ring N) t).Connected := by
  obtain ⟨j₀, a₀⟩ := t
  have h1 : ∀ j, (withoutEdge (ring N) (j₀, a₀)).Reachable (j, false) (j, true) := by
    intro j
    obtain ⟨a, ha, ha'⟩ : ∃ a : Fin 3, a ≠ 2 ∧ a ≠ a₀ := by revert a₀; decide
    refine Adj.reachable ⟨by simp, (j, a), by simp [ha'], false, ?_, ?_⟩ <;> simp [ring, ha]
  have h2 : ∀ j, j ≠ j₀ → (withoutEdge (ring N) (j₀, a₀)).Reachable (j, true) (j + 1, false) := by
    intro j hj
    refine Adj.reachable ⟨by simp, (j, 2), by simp [hj], false, ?_, ?_⟩ <;> simp [ring]
  have h3 : ∀ n, ∀ j : Fin (N + 1), (j - (j₀ + 1)).val = n →
      (withoutEdge (ring N) (j₀, a₀)).Reachable (j₀ + 1, false) (j, false) := by
    intro n
    induction n with
    | zero =>
      intro j hj
      obtain rfl : j = j₀ + 1 := sub_eq_zero.1 (Fin.ext hj)
      exact Reachable.refl _
    | succ n ih =>
      intro j hj
      have h4 : j - (j₀ + 1) ≠ 0 := fun h ↦ by rw [h] at hj; simp at hj
      have h5 : j - 1 ≠ j₀ := fun h ↦ h4 (by rw [← h, sub_add_cancel, sub_self])
      have h6 := ih (j - 1) (by rw [sub_right_comm, Fin.val_sub_one_of_ne_zero h4, hj, Nat.add_sub_cancel])
      have h7 := h2 (j - 1) h5
      rw [sub_add_cancel] at h7
      exact (h6.trans (h1 _)).trans h7
  have h4 : ∀ v, (withoutEdge (ring N) (j₀, a₀)).Reachable (j₀ + 1, false) v := by
    rintro ⟨j, b⟩
    cases b
    · exact h3 _ j rfl
    · exact (h3 _ j rfl).trans (h1 j)
  exact { preconnected := fun u v ↦ (h4 u).symm.trans (h4 v), nonempty := ⟨(j₀, false)⟩ }

theorem card_ring (N : ℕ) : Fintype.card (Fin (N + 1) × Bool) = 2 * (N + 1) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-! ### The graph of the paper -/

/-- The complete graph on four vertices. The edges `0, …, 5` are `01, 02, 03, 12, 13, 23`; the ports of a
vertex are its edges to the other vertices, in increasing order. -/
def tetra : Fin 4 × Fin 3 ≃ Fin 6 × Bool where
  toFun p := (![![(0, false), (1, false), (2, false)], ![(0, true), (3, false), (4, false)],
    ![(1, true), (3, true), (5, false)], ![(2, true), (4, true), (5, true)]] :
      Fin 4 → Fin 3 → Fin 6 × Bool) p.1 p.2
  invFun q := bif q.2 then
    (![(1, 0), (2, 0), (3, 0), (2, 1), (3, 1), (3, 2)] : Fin 6 → Fin 4 × Fin 3) q.1 else
    (![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)] : Fin 6 → Fin 4 × Fin 3) q.1
  left_inv := by decide
  right_inv := by decide

/-- The complete graph on four vertices is connected and has no bridge. -/
theorem tetra_connected (t : Fin 6) : (withoutEdge tetra t).Connected := by
  have h1 : ∀ t : Fin 6, ∀ v : Fin 4, v ≠ 0 → (∃ s, s ≠ t ∧ ∃ x, (tetra.symm (s, x)).1 = 0 ∧
      (tetra.symm (s, !x)).1 = v) ∨ ∃ w, w ≠ 0 ∧ w ≠ v ∧
        (∃ s, s ≠ t ∧ ∃ x, (tetra.symm (s, x)).1 = 0 ∧ (tetra.symm (s, !x)).1 = w) ∧
        ∃ s, s ≠ t ∧ ∃ x, (tetra.symm (s, x)).1 = w ∧ (tetra.symm (s, !x)).1 = v := by decide
  have h2 : ∀ v, (withoutEdge tetra t).Reachable 0 v := by
    intro v
    by_cases hv : v = 0
    · rw [hv]
    · rcases h1 t v hv with h | ⟨w, hw, hwv, h, h'⟩
      · have h3 : (withoutEdge tetra t).Adj 0 v := ⟨Ne.symm hv, h⟩
        exact h3.reachable
      · have h3 : (withoutEdge tetra t).Adj 0 w := ⟨Ne.symm hw, h⟩
        have h4 : (withoutEdge tetra t).Adj w v := ⟨hwv, h'⟩
        exact h3.reachable.trans h4.reachable
  exact { preconnected := fun u v ↦ (h2 u).symm.trans (h2 v), nonempty := ⟨0⟩ }

/-- The 24 edges of the first graph in `data/paper.g6` (`tests/test_lean.py` compares the two). -/
def paperEdges : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 12), (1, 2), (1, 13), (2, 14), (3, 4), (3, 5),
    (3, 12), (4, 5), (4, 15), (5, 16), (6, 7), (6, 8), (6, 13), (7, 8),
    (7, 15), (8, 17), (9, 10), (9, 11), (9, 14), (10, 11), (10, 16), (11, 17)]

/-- The numbering of the vertices in `data/paper.g6`. -/
def paperNumber : (Fin 4 × Fin 3) ⊕ Fin 6 → ℕ
  | .inl p => 3 * p.1 + p.2
  | .inr t => 12 + t

/-- `inflate tetra` is the graph in `data/paper.g6`. -/
theorem inflate_tetra_adj : ∀ u v, (inflate tetra).Adj u v ↔
    (paperNumber u, paperNumber v) ∈ paperEdges ∨ (paperNumber v, paperNumber u) ∈ paperEdges := by
  have h1 : ∀ p q : Fin 4 × Fin 3, (p.1 = q.1 ∧ p.2 ≠ q.2) ↔
      (paperNumber (.inl p), paperNumber (.inl q)) ∈ paperEdges ∨
        (paperNumber (.inl q), paperNumber (.inl p)) ∈ paperEdges := by decide
  have h2 : ∀ (p : Fin 4 × Fin 3) (t : Fin 6), (tetra p).1 = t ↔
      (paperNumber (.inl p), paperNumber (.inr t)) ∈ paperEdges ∨
        (paperNumber (.inr t), paperNumber (.inl p)) ∈ paperEdges := by decide
  have h3 : ∀ s t : Fin 6, False ↔ (paperNumber (.inr s), paperNumber (.inr t)) ∈ paperEdges ∨
      (paperNumber (.inr t), paperNumber (.inr s)) ∈ paperEdges := by decide
  rintro (p | s) (q | t)
  · exact h1 p q
  · exact h2 p t
  · exact (h2 q s).trans or_comm
  · exact h3 s t

end LeafConnectedness
