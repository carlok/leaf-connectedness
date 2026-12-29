module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Rooted spanning trees

A spanning tree can be given by a root `d`, a parent for every other vertex, and a rank that decreases
towards the root (`Rooted.exists_isTree`), and every spanning tree is of this form for every choice of the
root (`exists_rooted`). A vertex other than the root is a leaf if it is nobody's parent; the root is a leaf
if it has exactly one child.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {W : Type*} {G T : SimpleGraph W} {d : W} {par : W → W} {rk : W → ℕ}

/-- Every vertex other than the root `d` has a parent: a neighbour of smaller rank. -/
structure Rooted (G : SimpleGraph W) (d : W) (par : W → W) (rk : W → ℕ) : Prop where
  adj : ∀ v, v ≠ d → G.Adj v (par v)
  lt : ∀ v, v ≠ d → rk (par v) < rk v

/-- `T` is the tree with root `d` and parents `par`. -/
def HasParents (T : SimpleGraph W) (d : W) (par : W → W) : Prop :=
  ∀ u v, T.Adj u v ↔ (u ≠ d ∧ par u = v) ∨ (v ≠ d ∧ par v = u)

/-- Parents describe a spanning tree. -/
theorem Rooted.exists_isTree [Fintype W] (h : Rooted G d par rk) :
    ∃ T ≤ G, T.IsTree ∧ HasParents T d par := by
  classical
  let T : SimpleGraph W :=
    { Adj := fun u v ↦ (u ≠ d ∧ par u = v) ∨ (v ≠ d ∧ par v = u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun u hu ↦ by
        rcases hu with ⟨hu, h1⟩ | ⟨hu, h1⟩ <;>
        · have := h.lt u hu
          rw [h1] at this
          exact lt_irrefl _ this⟩ }
  have hT : HasParents T d par := fun _ _ ↦ Iff.rfl
  have hle : T ≤ G := by
    intro u v h1
    rcases h1 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    · exact h.adj u hu
    · exact (h.adj v hv).symm
  have hreach : ∀ n v, rk v ≤ n → T.Reachable v d := by
    intro n
    induction n with
    | zero =>
      intro v hv
      by_cases hvd : v = d
      · rw [hvd]
      · have := h.lt v hvd
        omega
    | succ n ih =>
      intro v hv
      by_cases hvd : v = d
      · rw [hvd]
      · have h3 := h.lt v hvd
        have h4 : T.Adj v (par v) := Or.inl ⟨hvd, rfl⟩
        exact h4.reachable.trans (ih _ (by omega))
  have hconn : T.Connected :=
    { preconnected := fun u v ↦ (hreach _ u le_rfl).trans (hreach _ v le_rfl).symm
      nonempty := ⟨d⟩ }
  have hcard : T.edgeSet.ncard + 1 ≤ Fintype.card W := by
    have h3 : T.edgeSet ⊆ ((univ.erase d).image fun v ↦ s(v, par v) : Finset (Sym2 W)) := by
      intro e
      induction e using Sym2.ind with
      | _ u v =>
        intro h
        rw [mem_edgeSet, hT u v] at h
        rw [mem_coe, mem_image]
        rcases h with ⟨hu, h⟩ | ⟨hv, h⟩
        · exact ⟨u, by simpa using hu, by rw [h]⟩
        · exact ⟨v, by simpa using hv, by rw [h, Sym2.eq_swap]⟩
    have h4 := Set.ncard_le_ncard h3 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h4
    have h5 := card_image_le (s := univ.erase d) (f := fun v ↦ s(v, par v))
    rw [card_erase_of_mem (mem_univ d), card_univ] at h5
    have h6 : 0 < Fintype.card W := Fintype.card_pos_iff.2 ⟨d⟩
    omega
  refine ⟨T, hle, isTree_iff_connected_and_card.2 ⟨hconn, ?_⟩, hT⟩
  have h3 := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card (α := W)] at h3 ⊢
  have h4 : Nat.card T.edgeSet = T.edgeSet.ncard := rfl
  omega

/-- A vertex other than the root is a leaf if and only if it has no child. -/
theorem HasParents.leaf_iff (hT : HasParents T d par) (h : Rooted G d par rk) {v : W} (hv : v ≠ d) :
    (∃! w, T.Adj v w) ↔ ∀ u, u ≠ d → par u ≠ v := by
  constructor
  · rintro ⟨w, -, hw⟩ u hu huv
    have h3 := (hw u ((hT v u).2 (Or.inr ⟨hu, huv⟩))).trans
      (hw (par v) ((hT _ _).2 (Or.inl ⟨hv, rfl⟩))).symm
    have h4 := h.lt u hu
    have h5 := h.lt v hv
    rw [← h3] at h5
    rw [huv] at h4
    omega
  · intro h1
    refine ⟨par v, (hT _ _).2 (Or.inl ⟨hv, rfl⟩), fun w hw ↦ ?_⟩
    rcases (hT _ _).1 hw with ⟨_, hw⟩ | ⟨hw, hw'⟩
    · exact hw.symm
    · exact absurd hw' (h1 w hw)

/-- The neighbours of the root are its children. -/
theorem HasParents.adj_root (hT : HasParents T d par) {w : W} :
    T.Adj d w ↔ w ≠ d ∧ par w = d := by
  rw [hT]
  exact ⟨fun h ↦ h.resolve_left fun h ↦ h.1 rfl, Or.inr⟩

/-- A root with two children is not a leaf. -/
theorem HasParents.root_not_leaf (hT : HasParents T d par) {a b : W} (hab : a ≠ b) (ha : a ≠ d)
    (hb : b ≠ d) (pa : par a = d) (pb : par b = d) : ¬ ∃! w, T.Adj d w := by
  rintro ⟨w, -, hw⟩
  exact hab ((hw a (hT.adj_root.2 ⟨ha, pa⟩)).trans (hw b (hT.adj_root.2 ⟨hb, pb⟩)).symm)

/-- Every spanning tree can be rooted at every vertex. -/
theorem exists_rooted [Fintype W] (hT : T.IsTree) (d : W) :
    ∃ par rk, Rooted T d par rk ∧ HasParents T d par ∧ rk d = 0 := by
  classical
  have h1 : ∀ v, ∃ w, v ≠ d → T.Adj v w ∧ T.dist w d < T.dist v d := by
    intro v
    by_cases hv : v = d
    · exact ⟨v, fun h ↦ absurd hv h⟩
    · obtain ⟨p, hp⟩ := (hT.connected.preconnected v d).exists_walk_length_eq_dist
      have hnil : ¬ p.Nil := Walk.not_nil_of_ne hv
      refine ⟨p.snd, fun _ ↦ ⟨p.adj_snd hnil, ?_⟩⟩
      have h2 := dist_le p.tail
      have h3 := p.length_tail_add_one hnil
      omega
  choose par hpar using h1
  have hR : Rooted T d par (T.dist · d) := ⟨fun v hv ↦ (hpar v hv).1, fun v hv ↦ (hpar v hv).2⟩
  obtain ⟨T', hle, hT', hp⟩ := hR.exists_isTree
  have hmin := (isTree_iff_minimal_connected.1 hT).2 hT'.connected hle
  obtain rfl : T' = T := le_antisymm hle hmin
  exact ⟨par, _, hR, hp, dist_self⟩

/-! ### Leaves -/

section Leaves

variable [Fintype W]

open Classical in
/-- The leaves of `T`: the vertices with exactly one neighbour. -/
noncomputable def leaves (T : SimpleGraph W) : Finset W := {v | ∃! w, T.Adj v w}

theorem mem_leaves {v : W} : v ∈ leaves T ↔ ∃! w, T.Adj v w := by
  classical
  simp [leaves]

theorem mem_leaves_comap {U : Type*} [Fintype U] (φ : U ≃ W) {v : U} :
    v ∈ leaves (T.comap φ) ↔ φ v ∈ leaves T := by
  rw [mem_leaves, mem_leaves]
  constructor
  · rintro ⟨w, hw, hw'⟩
    refine ⟨φ w, hw, fun u hu ↦ ?_⟩
    rw [← Equiv.symm_apply_eq]
    exact hw' _ (by simpa using hu)
  · rintro ⟨w, hw, hw'⟩
    refine ⟨φ.symm w, by simpa using hw, fun u hu ↦ ?_⟩
    rw [Equiv.eq_symm_apply]
    exact hw' _ hu

theorem card_leaves_comap {U : Type*} [Fintype U] (φ : U ≃ W) :
    #(leaves (T.comap φ)) ≤ #(leaves T) := by
  classical
  rw [← card_map φ.toEmbedding]
  refine card_le_card fun w hw ↦ ?_
  obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
  exact (mem_leaves_comap φ).1 hv

/-- `u` is a leaf of a spanning tree with at most `c` leaves. -/
def LeafTree (G : SimpleGraph W) (c : ℕ) (u : W) : Prop :=
  ∃ T ≤ G, T.IsTree ∧ u ∈ leaves T ∧ #(leaves T) ≤ c

theorem LeafTree.comap {U : Type*} [Fintype U] {c : ℕ} (φ : U ≃ W)
    {u : U} (h : LeafTree G c (φ u)) : LeafTree (G.comap φ) c u := by
  obtain ⟨T, hT, hT1, hT2, hT3⟩ := h
  exact ⟨T.comap φ, fun _ _ huv ↦ hT huv, (Iso.comap φ T).isTree_iff.2 hT1,
    (mem_leaves_comap φ).2 hT2, (card_leaves_comap φ).trans hT3⟩

/-- All leaves are in `S`, if every other vertex has a child, and the root has two. -/
theorem HasParents.leaves_subset (hT : HasParents T d par) (h : Rooted G d par rk) (S : Finset W)
    (hS : ∀ v, v ∉ S → v ≠ d → ∃ u, u ≠ d ∧ par u = v)
    (hd : ∃ a b, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ par a = d ∧ par b = d) : leaves T ⊆ S := by
  intro v hv
  by_contra hvS
  by_cases hvd : v = d
  · subst hvd
    obtain ⟨a, b, hab, ha, hb, pa, pb⟩ := hd
    exact hT.root_not_leaf hab ha hb pa pb (mem_leaves.1 hv)
  · obtain ⟨u, hu, hu'⟩ := hS v hvS hvd
    exact (hT.leaf_iff h hvd).1 (mem_leaves.1 hv) u hu hu'

/-- **Making the root a leaf.** Suppose that the root `d` has exactly the children `b` and `c`, which are
adjacent, and that `d` is adjacent to a leaf `q`. Join `b` and `c`, and hang `d` on `q`. Then `d` is a leaf
instead of `q`. -/
theorem Rooted.slide (h : Rooted G d par rk) (S : Finset W)
    (hS : ∀ v, v ∉ S → v ≠ d → ∃ u, u ≠ d ∧ par u = v) {b c q : W} (hb : b ≠ d) (hc : c ≠ d)
    (hbc : b ≠ c) (pb : par b = d) (pc : par c = d) (hd : ∀ v, v ≠ d → par v = d → v = b ∨ v = c)
    (hG : G.Adj b c) (hq : G.Adj d q) (hqb : q ≠ b) (hbS : b ∉ S) (hqS : q ∈ S) :
    LeafTree G (#S) d := by
  classical
  have hqd : q ≠ d := hq.ne'
  let par' : W → W := fun v ↦ if v = d then q else if v = c then b else par v
  let rk' : W → ℕ := fun v ↦ if v = b then 0 else if v = d then rk q + 2 else rk v + 1
  have hR : Rooted G b par' rk' := by
    constructor
    · intro v hvb
      by_cases hvd : v = d
      · simp only [par', hvd, ite_true]
        exact hq
      · by_cases hvc : v = c
        · simp only [par', hvc, hc, ite_true, ite_false]
          exact hG.symm
        · simp only [par', hvd, hvc, ite_false]
          exact h.adj v hvd
    · intro v hvb
      by_cases hvd : v = d
      · simp only [par', rk', hvd, hb.symm, hqb, hqd, ite_true, ite_false]
        omega
      · by_cases hvc : v = c
        · simp only [par', rk', hvc, hc, hbc.symm, ite_true, ite_false]
          omega
        · have h1 : par v ≠ d := fun h2 ↦ (hd v hvd h2).elim hvb hvc
          have h2 := h.lt v hvd
          simp only [par', rk', hvd, hvc, hvb, h1, ite_false]
          split_ifs <;> omega
  obtain ⟨T', hT', hT1', hp'⟩ := hR.exists_isTree
  have hchild : ∀ v, v ∉ S → v ≠ d → ∃ u, u ≠ b ∧ u ≠ c ∧ par' u = v := by
    intro v hvS hvd
    obtain ⟨u, hu, huv⟩ := hS v hvS hvd
    have h1 : u ≠ b := fun e ↦ hvd (by rw [← huv, e, pb])
    have h2 : u ≠ c := fun e ↦ hvd (by rw [← huv, e, pc])
    exact ⟨u, h1, h2, by simp only [par', hu, h2, ite_false, huv]⟩
  refine ⟨T', hT', hT1', mem_leaves.2 ((hp'.leaf_iff hR hb.symm).2 fun u hu ↦ ?_), ?_⟩
  · simp only [par']
    split_ifs with h1 h2
    · exact hqd
    · exact hb
    · exact fun h3 ↦ (hd u h1 h3).elim hu h2
  · have h1 : leaves T' ⊆ insert d (S.erase q) := by
      refine hp'.leaves_subset hR _ (fun v hv hvb ↦ ?_) ?_
      · rw [mem_insert, mem_erase, not_or, not_and] at hv
        by_cases hvq : v = q
        · exact ⟨d, hb.symm, by simp only [par', ite_true, hvq]⟩
        · obtain ⟨u, hu, -, hu'⟩ := hchild v (hv.2 hvq) hv.1
          exact ⟨u, hu, hu'⟩
      · obtain ⟨u, hu, hu', hu2⟩ := hchild b hbS hb
        exact ⟨c, u, hu'.symm, hbc.symm, hu, by simp only [par', hc, ite_true, ite_false], hu2⟩
    refine (card_le_card h1).trans ((card_insert_le _ _).trans ?_)
    rw [card_erase_add_one hqS]

end Leaves

end LeafConnectedness
