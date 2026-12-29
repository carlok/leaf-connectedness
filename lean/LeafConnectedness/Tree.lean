module

public import LeafConnectedness.Count

/-!
# Spanning trees with a given set of leaves

A `k`-leaf-connected graph on at least `k + 2` vertices stays connected when at most `k` vertices are
deleted (`LeafConnected.exists_walk`), so every vertex set with something outside its neighbourhood has
at least `k + 1` neighbours (`LeafConnected.boundary`). For `k = 3` this is Section 1 of `PROOFS.md`. In a
tree with `k` leaves, the degrees of the other vertices exceed 2 by `k - 2` in total
(`tree_degrees`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*}

/-- An inner vertex of a path has two neighbours, so it is not a leaf. -/
theorem not_leaf_of_inner {T : SimpleGraph V} {u w v : V} {p : T.Walk u w} (hp : p.IsPath)
    (hv : v ∈ p.support) (hu : v ≠ u) (hw : v ≠ w) : ¬ ∃! z, T.Adj v z := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hv
  have h0 : i ≠ 0 := by rintro rfl; exact hu p.getVert_zero
  have h1 : i ≠ p.length := by rintro rfl; exact hw p.getVert_length
  rintro ⟨z, -, hz⟩
  have a1 : T.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
  have a2 : T.Adj (p.getVert i) (p.getVert (i - 1)) := by
    have := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at this
    exact this.symm
  have h2 := (hz _ a1).trans (hz _ a2).symm
  have h3 := hp.getVert_injOn (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h2
  omega

/-- Two vertices that are not leaves are joined in the tree by a walk without leaves. -/
theorem exists_walk_avoiding_of_tree {T : SimpleGraph V} (hT : T.IsTree) {X : Finset V}
    (hX : ∀ v, v ∈ X ↔ ∃! w, T.Adj v w) {u w : V} (hu : u ∉ X) (hw : w ∉ X) :
    ∃ p : T.Walk u w, ∀ v ∈ p.support, v ∉ X := by
  obtain ⟨p, hp, -⟩ := hT.existsUnique_path u w
  refine ⟨p, fun v hv hvX ↦ ?_⟩
  by_cases h1 : v = u
  · exact hu (h1 ▸ hvX)
  by_cases h2 : v = w
  · exact hw (h2 ▸ hvX)
  exact not_leaf_of_inner hp hv h1 h2 ((hX v).1 hvX)

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- Deleting at most `k` vertices leaves the graph connected. -/
theorem LeafConnected.exists_walk (h : LeafConnected G k) (hn : k + 2 ≤ Fintype.card V)
    {X : Finset V} (hX : #X ≤ k) {u w : V} (hu : u ∉ X) (hw : w ∉ X) :
    ∃ p : G.Walk u w, ∀ v ∈ p.support, v ∉ X := by
  have h1 : X ⊆ (univ.erase u).erase w := by
    intro v hv
    simp only [mem_erase, mem_univ, and_true]
    exact ⟨fun e ↦ hw (e ▸ hv), fun e ↦ hu (e ▸ hv)⟩
  have h2 : k ≤ #((univ.erase u).erase w) := by
    have a := pred_card_le_card_erase (s := univ.erase u) (a := w)
    have b := card_erase_of_mem (mem_univ u)
    rw [card_univ] at b
    omega
  obtain ⟨Y, hXY, hY, hYk⟩ := exists_subsuperset_card_eq h1 hX h2
  obtain ⟨T, hT, hT1, hT2⟩ := h.2 Y hYk
  have hu' : u ∉ Y := fun e ↦ by simpa using hY e
  have hw' : w ∉ Y := fun e ↦ by simpa using hY e
  obtain ⟨p, hp⟩ := exists_walk_avoiding_of_tree hT1 hT2 hu' hw'
  exact ⟨p.mapLe hT, fun v hv hvX ↦ hp v (by simpa using hv) (hXY hvX)⟩

/-- If `N` contains all neighbours of `C` outside `C`, and there are vertices in `C` and outside
`C ∪ N`, then `N` has at least `k + 1` elements. -/
theorem LeafConnected.boundary (h : LeafConnected G k) (hn : k + 2 ≤ Fintype.card V)
    {C N : Finset V} {v w : V} (hv : v ∈ C) (hw : w ∉ C) (hvN : v ∉ N) (hwN : w ∉ N)
    (hN : ∀ a ∈ C, ∀ b, b ∉ C → G.Adj a b → b ∈ N) : k + 1 ≤ #N := by
  by_contra hlt
  obtain ⟨p, hp⟩ := h.exists_walk hn (X := N) (by omega) hvN hwN
  obtain ⟨d, hd, h1, h2⟩ := p.exists_boundary_dart (C : Set V) (by simpa using hv) (by simpa using hw)
  exact hp d.snd (p.dart_snd_mem_support_of_mem_darts hd)
    (hN _ (by simpa using h1) _ (by simpa using h2) d.adj)

/-- The minimum degree is at least `k + 1`. -/
theorem LeafConnected.le_nb (h : LeafConnected G k) (hn : k + 2 ≤ Fintype.card V) (v : V) :
    k + 1 ≤ nb G v univ := by
  classical
  by_cases hall : ∀ w, w ≠ v → G.Adj v w
  · have h1 : univ.erase v ⊆ ({u ∈ univ | G.Adj v u} : Finset V) := by
      intro w hw
      simpa using hall w (by simpa using hw)
    have h2 := card_le_card h1
    rw [card_erase_of_mem (mem_univ v), card_univ] at h2
    unfold nb
    omega
  · push Not at hall
    obtain ⟨w, hwv, hw⟩ := hall
    exact h.boundary hn (C := {v}) (N := {u ∈ univ | G.Adj v u}) (v := v) (w := w)
      (by simp) (by simpa using hwv) (by simp) (by simpa using hw) (by simp)

omit [DecidableEq V] in
/-- In a tree with leaf set `X`, the other vertices have degree at least 2, and the excess over 2 is
`#X - 2` in total. -/
theorem tree_degrees {T : SimpleGraph V} (hT : T.IsTree) {X : Finset V}
    (hX : ∀ v, v ∈ X ↔ ∃! w, T.Adj v w) (hn : 2 ≤ Fintype.card V) :
    (∀ v ∈ X, nb T v univ = 1) ∧ (∀ v ∉ X, 2 ≤ nb T v univ) ∧
      ∑ v, (nb T v univ - 2) + 2 = #X := by
  classical
  have hs : ∑ v, nb T v univ = 2 * (Fintype.card V - 1) := by
    have h1 := hT.ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card] at h1
    rw [sum_nb_univ]
    omega
  have h1 : ∀ v ∈ X, nb T v univ = 1 := fun v hv ↦ nb_eq_one.2 ((hX v).1 hv)
  have h2 : ∀ v ∉ X, 2 ≤ nb T v univ := by
    intro v hv
    have hne : nb T v univ ≠ 1 := fun e ↦ hv ((hX v).2 (nb_eq_one.1 e))
    have hpos : 0 < nb T v univ := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
      exact nb_pos.2 ⟨w, mem_univ _, hw⟩
    omega
  refine ⟨h1, h2, ?_⟩
  have h3 : ∑ v, nb T v univ + ∑ v, (if v ∈ X then 1 else 0) =
      ∑ v, (nb T v univ - 2) + ∑ _v : V, 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ X
    · rw [h1 v hv, ite_eq_left hv]
    · have := h2 v hv
      rw [ite_eq_right hv]
      omega
  have h4 : ∑ v : V, (if v ∈ X then 1 else 0) = #X := by
    rw [← card_filter]
    congr 1
    ext v
    simp
  rw [hs, h4, sum_const, card_univ, smul_eq_mul] at h3
  omega

end LeafConnectedness
