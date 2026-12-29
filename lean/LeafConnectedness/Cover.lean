module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import LeafConnectedness.Structure

/-!
# Covers

A cover of `(G, x, y)` is an `x`–`y` path together with disjoint cycles, which contain every vertex once.
`IsCover G x y σ φ` says that `φ` places a cover of shape `σ` in `G`. A spanning subgraph with degree 1 at
`x` and `y` and degree 2 elsewhere is a cover (`exists_isCover`), and conversely the edges of a cover form
such a subgraph (`hasCover_iff`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

theorem nb_univ_eq_ncard {V : Type*} [Fintype V] (H : SimpleGraph V) (v : V) :
    nb H v univ = (H.neighborSet v).ncard := by
  classical
  rw [nb, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp

/-- The edges of a Hamiltonian path form a cover. -/
theorem cover_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hxy : x ≠ y) {p : G.Walk x y} (hp : p.IsHamiltonian) :
    ∃ F ≤ G, ∀ v, nb F v univ = coverDeg x y v := by
  refine ⟨p.toSubgraph.spanningCoe, p.toSubgraph.spanningCoe_le, fun v ↦ ?_⟩
  have h0 : ∀ v, (p.toSubgraph.spanningCoe).neighborSet v = p.toSubgraph.neighborSet v := by
    intro v
    ext u
    simp
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne hxy
  rw [nb_univ_eq_ncard, h0]
  by_cases hvx : v = x
  · subst hvx
    rw [hp.isPath.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
    simp [coverDeg]
  by_cases hvy : v = y
  · subst hvy
    rw [hp.isPath.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
    simp [coverDeg]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 (hp.mem_support v)
  rw [coverDeg_of_ne hvx hvy]
  refine hp.isPath.ncard_neighborSet_toSubgraph_internal_eq_two ?_ ?_
  · rintro rfl
    exact hvx p.getVert_zero
  · refine lt_of_le_of_ne hi ?_
    rintro rfl
    exact hvy p.getVert_length

/-- The shape of a cover: the path has `a + 2` vertices, and there are `k` cycles; the `i`-th has
`c i + 3` vertices. -/
structure Shape where
  /-- The path has `a + 2` vertices. -/
  a : ℕ
  /-- The number of cycles. -/
  k : ℕ
  /-- The `i`-th cycle has `c i + 3` vertices. -/
  c : Fin k → ℕ

/-- The positions in a cover: first the path, then the cycles. -/
abbrev Shape.Pos (σ : Shape) : Type := Fin (σ.a + 2) ⊕ (Σ i : Fin σ.k, Fin (σ.c i + 3))

/-- The number of vertices. -/
def Shape.order (σ : Shape) : ℕ := (σ.a + 2) + ∑ i, (σ.c i + 3)

theorem Shape.card_pos (σ : Shape) : Fintype.card σ.Pos = σ.order := by
  simp [Shape.order]

/-- `φ` places a cover of shape `σ` in `G`: an `x`–`y` path and disjoint cycles that together contain
every vertex once. In a cycle, `j + 1` is computed modulo its length. -/
structure IsCover {V : Type*} (G : SimpleGraph V) (x y : V) (σ : Shape) (φ : σ.Pos ≃ V) : Prop where
  first : φ (.inl 0) = x
  last : φ (.inl (Fin.last _)) = y
  path : ∀ i : Fin (σ.a + 1), G.Adj (φ (.inl i.castSucc)) (φ (.inl i.succ))
  cycle : ∀ (i : Fin σ.k) (j : Fin (σ.c i + 3)), G.Adj (φ (.inr ⟨i, j⟩)) (φ (.inr ⟨i, j + 1⟩))

variable {V : Type*} [Fintype V] [DecidableEq V] {F G : SimpleGraph V} {x y : V}

omit [Fintype V] in
/-- The degrees in a path. -/
theorem ncard_neighborSet_path (hxy : x ≠ y) {p : G.Walk x y} (hp : p.IsPath) {v : V}
    (hv : v ∈ p.support) : (p.toSubgraph.neighborSet v).ncard = coverDeg x y v := by
  have hnil : ¬ p.Nil := Walk.not_nil_of_ne hxy
  by_cases hvx : v = x
  · subst hvx
    rw [hp.neighborSet_toSubgraph_startpoint hnil, Set.ncard_singleton]
    simp [coverDeg]
  by_cases hvy : v = y
  · subst hvy
    rw [hp.neighborSet_toSubgraph_endpoint hnil, Set.ncard_singleton]
    simp [coverDeg]
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hv
  rw [coverDeg_of_ne hvx hvy]
  refine hp.ncard_neighborSet_toSubgraph_internal_eq_two ?_ ?_
  · rintro rfl
    exact hvx p.getVert_zero
  · refine lt_of_le_of_ne hi ?_
    rintro rfl
    exact hvy p.getVert_length

/-- In a graph with the degrees of a cover, `y` is in the component of `x`: the degree sum of a
component is even. -/
theorem reachable_of_deg (hxy : x ≠ y) (hdeg : ∀ v, nb F v univ = coverDeg x y v) :
    F.Reachable x y := by
  classical
  by_contra hno
  let A : Finset V := {v | F.Reachable x v}
  have h1 : ∀ a ∈ A, nb F a A = coverDeg x y a := by
    intro a ha
    rw [← hdeg a]
    refine nb_congr F a fun u hu ↦ ?_
    simp only [A, mem_filter, mem_univ, true_and, iff_true] at ha ⊢
    exact ha.trans hu.reachable
  obtain ⟨r, hr⟩ := even_sum_nb F A
  rw [sum_congr rfl h1] at hr
  change ∑ a ∈ A, coverDeg x y a = r + r at hr
  have h2 : ∑ a ∈ A, coverDeg x y a + ∑ a ∈ A, (if a = x then 1 else 0) +
      ∑ a ∈ A, (if a = y then 1 else 0) = 2 * #A := by
    rw [← sum_add_distrib, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun a _ ↦ ?_
    unfold coverDeg
    by_cases h3 : a = x
    · subst h3
      simp [hxy]
    · by_cases h4 : a = y
      · subst h4
        simp [h3]
      · simp [h3, h4]
  rw [sum_ite_mem, sum_ite_mem, ite_eq_left (by simp [A]), ite_eq_right (by simpa [A] using hno)] at h2
  omega

/-- In a graph with the degrees of a cover, a path from `x` to `y` is closed under adjacency. -/
theorem mem_support_of_adj (hxy : x ≠ y) (hdeg : ∀ v, nb F v univ = coverDeg x y v) {w : F.Walk x y}
    (hw : w.IsPath) {u v : V} (hv : v ∈ w.support) (hu : F.Adj v u) : u ∈ w.support := by
  have h1 : w.toSubgraph.neighborSet v = F.neighborSet v :=
    Set.eq_of_subset_of_ncard_le (w.toSubgraph.neighborSet_subset v)
      (by rw [← nb_univ_eq_ncard, hdeg, ncard_neighborSet_path hxy hw hv]) (Set.toFinite _)
  have h2 : u ∈ w.toSubgraph.neighborSet v := by rw [h1]; exact hu
  have h3 : w.toSubgraph.Adj v u := h2
  exact w.mem_verts_toSubgraph.1 (w.toSubgraph.edge_vert h3.symm)

/-- A spanning subgraph with degree 1 at `x` and `y` and degree 2 elsewhere consists of an `x`–`y` path
and disjoint cycles. -/
theorem exists_isCover (hxy : x ≠ y) (hdeg : ∀ v, nb F v univ = coverDeg x y v) :
    ∃ σ φ, IsCover F x y σ φ := by
  classical
  have hdeg' : ∀ v, (F.neighborSet v).ncard = coverDeg x y v := fun v ↦ by
    rw [← nb_univ_eq_ncard, hdeg]
  obtain ⟨w, hw⟩ := (reachable_of_deg hxy hdeg).exists_isPath
  have hclosed : ∀ v ∈ w.support, ∀ u, F.Adj v u → u ∈ w.support :=
    fun v hv u hu ↦ mem_support_of_adj hxy hdeg hw hv hu
  -- the rest of the graph
  let F' : SimpleGraph V :=
    { Adj := fun u v ↦ F.Adj u v ∧ u ∉ w.support ∧ v ∉ w.support
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h ↦ F.loopless.irrefl u h.1⟩ }
  have hN : ∀ v, v ∉ w.support → F'.neighborSet v = F.neighborSet v := by
    intro v hv
    ext u
    simp only [mem_neighborSet]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hv, fun hu ↦ hv (hclosed u hu v h.symm)⟩⟩
  have hN2 : ∀ v, v ∉ w.support → (F'.neighborSet v).ncard = 2 := by
    intro v hv
    rw [hN v hv, hdeg', coverDeg_of_ne]
    · rintro rfl
      exact hv w.start_mem_support
    · rintro rfl
      exact hv w.end_mem_support
  have hcyc : F'.IsCycles := by
    rintro v ⟨u, hu⟩
    exact hN2 v hu.2.1
  -- one cycle for each component off the path
  let K := {c : F'.ConnectedComponent // ∃ v, v ∉ w.support ∧ F'.connectedComponentMk v = c}
  have hK : ∀ c : K, ∃ v, ∃ p : F'.Walk v v, p.IsCycle ∧
      ∀ u, u ∈ p.support ↔ F'.connectedComponentMk u = c.1 := by
    rintro ⟨c, v, hv, rfl⟩
    have hne : (F'.neighborSet v).Nonempty := by
      rw [← Set.ncard_pos (Set.toFinite _), hN2 v hv]
      exact two_pos
    obtain ⟨p, hp, hp'⟩ := hcyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp
      (c := F'.connectedComponentMk v) (by simp) hne
    refine ⟨v, p, hp, fun u ↦ ?_⟩
    rw [← p.mem_verts_toSubgraph, hp', ConnectedComponent.mem_supp_iff]
  choose s p hp hps using hK
  let _ : Fintype K := Fintype.ofFinite K
  let e := (Fintype.equivFin K).symm
  have hlen : ∀ c, (p c).length - 3 + 3 = (p c).length := fun c ↦
    Nat.sub_add_cancel (hp c).three_le_length
  have hwlen : w.length - 1 + 1 = w.length := by
    have : w.length ≠ 0 := fun h ↦ hxy (Walk.eq_of_length_eq_zero h)
    omega
  let σ : Shape := ⟨w.length - 1, Fintype.card K, fun i ↦ (p (e i)).length - 3⟩
  let f : σ.Pos → V := Sum.elim (fun i ↦ w.getVert i) (fun ij ↦ (p (e ij.1)).getVert ij.2)
  have hoff : ∀ (c : K) (j : ℕ), (p c).getVert j ∉ w.support := by
    intro c j
    obtain ⟨v, hv, hvc⟩ := c.2
    have h1 := (hps c _).1 ((p c).getVert_mem_support j)
    rw [← hvc] at h1
    obtain ⟨q⟩ := ConnectedComponent.exact h1
    cases q with
    | nil => exact hv
    | cons h _ => exact h.2.1
  have hinj : Function.Injective f := by
    rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) h
    · have h1 := hw.getVert_injOn (Set.mem_Iic.2 (by have := i.2; simp only [σ] at this; omega))
        (Set.mem_Iic.2 (by have := i'.2; simp only [σ] at this; omega)) h
      rw [Fin.ext h1]
    · have h1 : w.getVert i = (p (e i')).getVert j' := h
      exact absurd (h1 ▸ w.getVert_mem_support i) (hoff _ _)
    · have h1 : (p (e i)).getVert j = w.getVert i' := h
      exact absurd (h1 ▸ w.getVert_mem_support i') (hoff _ _)
    · have h1 : (p (e i)).getVert j = (p (e i')).getVert j' := h
      have h2 := (hps (e i) _).1 ((p (e i)).getVert_mem_support j)
      have h3 := (hps (e i') _).1 ((p (e i')).getVert_mem_support j')
      rw [h1] at h2
      obtain rfl : i = i' := e.injective (Subtype.ext (h2.symm.trans h3))
      have hj : j.val < (p (e i)).length := (hlen (e i)) ▸ j.2
      have hj' : j'.val < (p (e i)).length := (hlen (e i)) ▸ j'.2
      have h5 := (hp (e i)).getVert_injOn' (Set.mem_Iio.2 hj) (Set.mem_Iio.2 hj') h1
      rw [Fin.ext h5]
  have hsurj : Function.Surjective f := by
    intro v
    by_cases hv : v ∈ w.support
    · obtain ⟨i, hi, hi'⟩ := Walk.mem_support_iff_exists_getVert.1 hv
      exact ⟨.inl ⟨i, by simp only [σ]; omega⟩, hi⟩
    · let c : K := ⟨F'.connectedComponentMk v, v, hv, rfl⟩
      have h1 : v ∈ (p c).support := (hps c v).2 rfl
      obtain ⟨j, hj, hj'⟩ := Walk.mem_support_iff_exists_getVert.1 h1
      have hc : e (e.symm c) = c := e.apply_symm_apply c
      have h3 := (hp c).three_le_length
      by_cases hjl : j = (p c).length
      · refine ⟨.inr ⟨e.symm c, ⟨0, by omega⟩⟩, ?_⟩
        change (p (e (e.symm c))).getVert 0 = v
        rw [hc, Walk.getVert_zero, ← hj, hjl, Walk.getVert_length]
      · refine ⟨.inr ⟨e.symm c, ⟨j, ?_⟩⟩, ?_⟩
        · change j < (p (e (e.symm c))).length - 3 + 3
          rw [hc]
          omega
        · change (p (e (e.symm c))).getVert j = v
          rw [hc, hj]
  refine ⟨σ, Equiv.ofBijective f ⟨hinj, hsurj⟩, ?_, ?_, ?_, ?_⟩
  · change w.getVert 0 = x
    exact w.getVert_zero
  · change w.getVert (w.length - 1 + 1) = y
    rw [hwlen, w.getVert_length]
  · intro i
    change F.Adj (w.getVert i) (w.getVert (i + 1))
    exact w.adj_getVert_succ (by have := i.2; simp only [σ] at this; omega)
  · intro i j
    have h1 : ∀ m, m < (p (e i)).length → F.Adj ((p (e i)).getVert m) ((p (e i)).getVert (m + 1)) :=
      fun m hm ↦ ((p (e i)).adj_getVert_succ hm).1
    change F.Adj ((p (e i)).getVert j) ((p (e i)).getVert (j + 1 : Fin _))
    have h2 := hlen (e i)
    have hj := j.2
    simp only [σ] at hj
    by_cases hj1 : j.val + 1 = (p (e i)).length - 3 + 3
    · have h3 : ((j + 1 : Fin _) : ℕ) = 0 := by
        rw [Fin.val_add, Fin.val_one, hj1, Nat.mod_self]
      rw [h3, Walk.getVert_zero]
      have h4 := h1 j (by omega)
      rwa [show j.val + 1 = (p (e i)).length by omega, Walk.getVert_length] at h4
    · have h3 : ((j + 1 : Fin _) : ℕ) = j + 1 := by
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt]
        simp only [σ]
        omega
      rw [h3]
      exact h1 j (by omega)

/-! ### The converse -/

/-- `q` comes directly after `p` on the path or on a cycle. -/
def Shape.Next (σ : Shape) : σ.Pos → σ.Pos → Prop
  | .inl i, .inl j => j.val = i.val + 1
  | .inr p, .inr q => q = ⟨p.1, p.2 + 1⟩
  | _, _ => False

/-- The edges of a cover form a spanning subgraph with degree 1 at `x` and `y` and degree 2 elsewhere. -/
theorem IsCover.exists_deg {σ : Shape} {φ : σ.Pos ≃ V} (h : IsCover G x y σ φ) :
    ∃ F ≤ G, ∀ v, nb F v univ = coverDeg x y v := by
  classical
  have hne : ∀ p, ¬ σ.Next p p := by
    rintro (i | ⟨i, j⟩) h1
    · simp [Shape.Next] at h1
    · simp [Shape.Next] at h1
  let F : SimpleGraph V :=
    { Adj := fun u v ↦ σ.Next (φ.symm u) (φ.symm v) ∨ σ.Next (φ.symm v) (φ.symm u)
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ h.elim (hne _) (hne _)⟩ }
  have hG : ∀ p q, σ.Next p q → G.Adj (φ p) (φ q) := by
    rintro (i | ⟨i, j⟩) (i' | q) h1
    · have h2 : i'.val = i.val + 1 := h1
      have h3 := h.path ⟨i.val, by omega⟩
      have h4 : (⟨i.val, by omega⟩ : Fin (σ.a + 1)).castSucc = i := rfl
      have h5 : (⟨i.val, by omega⟩ : Fin (σ.a + 1)).succ = i' := Fin.ext h2.symm
      rwa [h4, h5] at h3
    · exact h1.elim
    · exact h1.elim
    · obtain rfl : q = ⟨i, j + 1⟩ := h1
      exact h.cycle i j
  refine ⟨F, fun u v huv ↦ ?_, fun v ↦ ?_⟩
  · rcases huv with h1 | h1
    · simpa using hG _ _ h1
    · simpa using (hG _ _ h1).symm
  · have key : ∀ p (S : Finset σ.Pos), (∀ q, (σ.Next p q ∨ σ.Next q p) ↔ q ∈ S) →
        nb F (φ p) univ = #S := by
      intro p S hS
      rw [nb_def, ← card_map φ.toEmbedding]
      congr 1
      ext v
      rw [mem_filter, mem_map_equiv, ← hS]
      simp [F]
    obtain ⟨p, rfl⟩ := φ.surjective v
    rcases p with i | ⟨i, j⟩
    · by_cases h0 : i = 0
      · subst h0
        rw [key _ {.inl 1}, card_singleton, h.first]
        · simp [coverDeg]
        · rintro (j | q)
          · change (j.val = 0 + 1 ∨ 0 = j.val + 1) ↔ _
            rw [mem_singleton, Sum.inl.injEq, Fin.ext_iff, Fin.val_one]
            omega
          · simp [Shape.Next]
      by_cases h1 : i = Fin.last _
      · subst h1
        rw [key _ {.inl ⟨σ.a, by omega⟩}, card_singleton, h.last]
        · simp [coverDeg]
        · rintro (j | q)
          · have := j.2
            change (j.val = (Fin.last (σ.a + 1)).val + 1 ∨ (Fin.last (σ.a + 1)).val = j.val + 1) ↔ _
            rw [mem_singleton, Sum.inl.injEq, Fin.ext_iff, Fin.val_last]
            change _ ↔ j.val = σ.a
            omega
          · simp [Shape.Next]
      have h0' : i.val ≠ 0 := fun e ↦ h0 (Fin.ext e)
      have h1' : i.val ≠ σ.a + 1 := fun e ↦ h1 (Fin.ext e)
      rw [key _ {.inl ⟨i.val - 1, by omega⟩, .inl ⟨i.val + 1, by omega⟩}, card_pair, coverDeg_of_ne]
      · rw [← h.first]
        exact fun e ↦ h0 (by simpa using e)
      · rw [← h.last]
        exact fun e ↦ h1 (by simpa using e)
      · simp only [ne_eq, Sum.inl.injEq, Fin.ext_iff]
        omega
      · rintro (j | q)
        · simp only [Shape.Next, mem_insert, mem_singleton, Sum.inl.injEq, Fin.ext_iff]
          omega
        · simp [Shape.Next]
    · rw [key _ {.inr ⟨i, j + 1⟩, .inr ⟨i, j - 1⟩}, card_pair, coverDeg_of_ne]
      · rw [← h.first]
        simp
      · rw [← h.last]
        simp
      · simp only [ne_eq, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
        intro e
        have h2 : (1 : Fin (σ.c i + 3)) + 1 = 0 := by
          have h3 : j + 1 + 1 = j := by rw [e, sub_add_cancel]
          rwa [add_assoc, add_eq_left] at h3
        have h3 := congrArg Fin.val h2
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)] at h3
        simp at h3
      · rintro (i' | ⟨i', j'⟩)
        · simp [Shape.Next]
        · simp only [Shape.Next, mem_insert, mem_singleton, Sum.inr.injEq]
          refine or_congr_right ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
          · obtain ⟨rfl, h2⟩ := Sigma.mk.injEq _ _ _ _ ▸ h1
            rw [eq_of_heq h2, add_sub_cancel_right]
          · obtain ⟨rfl, h2⟩ := Sigma.mk.injEq _ _ _ _ ▸ h1
            rw [eq_of_heq h2, sub_add_cancel]

/-- `G` contains an `x`–`y` path and disjoint cycles (possibly none) that together contain every vertex. -/
def HasCover {V : Type*} (G : SimpleGraph V) (x y : V) : Prop := ∃ σ φ, IsCover G x y σ φ

/-- `HasCover` in terms of degrees. -/
theorem hasCover_iff (hxy : x ≠ y) :
    HasCover G x y ↔ ∃ F ≤ G, ∀ v, nb F v univ = coverDeg x y v := by
  constructor
  · rintro ⟨σ, φ, h⟩
    exact h.exists_deg
  · rintro ⟨F, hF, hdeg⟩
    obtain ⟨σ, φ, h⟩ := exists_isCover hxy hdeg
    exact ⟨σ, φ, h.first, h.last, fun i ↦ hF (h.path i), fun i j ↦ hF (h.cycle i j)⟩

end LeafConnectedness
