module

public import LeafConnectedness.General

/-!
# The graphs that attain the bound

Let `k ≥ 3`. A `k`-leaf-connected graph on `10 * (k - 1)` vertices has two vertices without a cover if and
only if it is a spanning subgraph of a graph as in `inflate_extremal`: a connected cubic multigraph without a
bridge on `2 * (k - 1)` vertices, with its edges subdivided and its vertices replaced by triangles, joined to
`k - 1` vertices that are adjacent to everything (`LeafConnected.extremal_iff`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-- An obstruction in a graph on `10 * m` vertices, `m = #S`, comes from a cubic multigraph. If any two
vertices outside `S` and a further vertex are joined by a path that avoids these, then the multigraph is
connected and has no bridge. -/
theorem Obstruction.exists_multigraph {S T : Finset V} {m : ℕ} (h : Obstruction G S T) (hS : #S = m)
    (hV : Fintype.card V = 10 * m)
    (hconn : ∀ t ∈ T, ∀ u w, u ∉ insert t S → w ∉ insert t S →
      ∃ p : G.Walk u w, ∀ z ∈ p.support, z ∉ insert t S) :
    ∃ (e : Fin (2 * m) × Fin 3 ≃ Fin (3 * m) × Bool)
      (φ : V ≃ ((Fin (2 * m) × Fin 3) ⊕ Fin (3 * m)) ⊕ Fin m),
      (∀ t, (withoutEdge e t).Connected) ∧ (∀ v, v ∈ S ↔ ∃ j, φ v = .inr j) ∧
      ∀ u v, G.Adj u v → (join (inflate e) m).Adj (φ u) (φ v) := by
  classical
  obtain ⟨hT, hT2, hW⟩ := h.of_card_eq (by rw [hV, hS])
  rw [hS] at hT
  have hcomp : Fintype.card (Comp G S T) = 2 * m := by
    have h1 := h.card_add
    have h2 := sum_card_cs (G := G) (S := S) (T := T)
    rw [sum_congr rfl fun c _ ↦ (hW c).1, sum_const, smul_eq_mul, card_univ] at h2
    omega
  -- numbers for the components, for the vertices in each, and for the vertices of `T` and of `S`
  let eC : Fin (2 * m) ≃ Comp G S T := (Fintype.equivFinOfCardEq hcomp).symm
  let eW : ∀ c : Comp G S T, Fin 3 ≃ cs c := fun c ↦ ((cs c).equivFinOfCardEq (hW c).1).symm
  let eT : Fin (3 * m) ≃ T := (T.equivFinOfCardEq hT).symm
  let eS : Fin m ≃ S := (S.equivFinOfCardEq hS).symm
  let pt : Fin (2 * m) × Fin 3 → V := fun p ↦ (eW (eC p.1) p.2).1
  have hpt : ∀ p, pt p ∈ cs (eC p.1) := fun p ↦ (eW (eC p.1) p.2).2
  have hptST : ∀ p, pt p ∉ S ∪ T := fun p ↦ notMem_of_mem_cs (hpt p)
  have hpt1 : ∀ p q : Fin (2 * m) × Fin 3, pt p ∈ cs (eC q.1) → p.1 = q.1 := fun p q hpq ↦
    eC.injective (eq_of_mem_cs (hpt p) hpq)
  have hptinj : Function.Injective pt := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hij
    obtain rfl : i = j := hpt1 (i, a) (j, b) (by rw [hij]; exact hpt _)
    have h1 : eW (eC i) a = eW (eC i) b := Subtype.ext hij
    rw [(eW (eC i)).injective h1]
  let ψ : ((Fin (2 * m) × Fin 3) ⊕ Fin (3 * m)) ⊕ Fin m → V :=
    Sum.elim (Sum.elim pt fun t ↦ (eT t).1) fun j ↦ (eS j).1
  have hTS : ∀ t, (eT t).1 ∉ S := fun t ↦ Finset.disjoint_right.1 h.disjoint (eT t).2
  have hψ : ψ.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card ψ).2 ⟨?_, ?_⟩
    · rintro ((p | t) | j) ((q | s) | l) h1
      · rw [hptinj h1]
      · have h2 : pt p = (eT s).1 := h1
        exact absurd (mem_union_right S (by rw [h2]; exact (eT s).2)) (hptST p)
      · have h2 : pt p = (eS l).1 := h1
        exact absurd (mem_union_left T (by rw [h2]; exact (eS l).2)) (hptST p)
      · have h2 : (eT t).1 = pt q := h1
        exact absurd (mem_union_right S (by rw [← h2]; exact (eT t).2)) (hptST q)
      · rw [eT.injective (Subtype.ext h1)]
      · have h2 : (eT t).1 = (eS l).1 := h1
        exact absurd (by rw [h2]; exact (eS l).2) (hTS t)
      · have h2 : (eS j).1 = pt q := h1
        exact absurd (mem_union_left T (by rw [← h2]; exact (eS j).2)) (hptST q)
      · have h2 : (eS j).1 = (eT s).1 := h1
        exact absurd (by rw [← h2]; exact (eS j).2) (hTS s)
      · rw [eS.injective (Subtype.ext h1)]
    · rw [hV, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin]
      omega
  -- the neighbour in `T` of a vertex of a component
  have htn : ∀ p, ∃ t, G.Adj (pt p) (eT t).1 ∧ ∀ s, G.Adj (pt p) (eT s).1 → s = t := by
    intro p
    have h1 := (hW _).2 _ (hpt p)
    rw [nb_def, card_eq_one] at h1
    obtain ⟨t, ht⟩ := h1
    have h2 : t ∈ T ∧ G.Adj (pt p) t := by
      have h3 : t ∈ ({t} : Finset V) := mem_singleton_self t
      rw [← ht] at h3
      exact mem_filter.1 h3
    refine ⟨eT.symm ⟨t, h2.1⟩, by rw [Equiv.apply_symm_apply]; exact h2.2, fun s hs ↦ ?_⟩
    have h3 : (eT s).1 ∈ ({t} : Finset V) := by
      rw [← ht]
      exact mem_filter.2 ⟨(eT s).2, hs⟩
    rw [Equiv.eq_symm_apply]
    exact Subtype.ext (mem_singleton.1 h3)
  choose tn htn htn' using htn
  -- the two neighbours of a vertex of `T`
  have hends : ∀ t, ∃ u, ∀ p q, tn p = t → tn q = t → (pt p = u ↔ pt q = u) → p = q := by
    intro t
    have h1 := (hT2 _ (eT t).2).2
    rw [nb_def, card_eq_two] at h1
    obtain ⟨u, w, huw, h1⟩ := h1
    refine ⟨u, fun p q hp hq hpq ↦ ?_⟩
    have h2 : ∀ p, tn p = t → pt p = u ∨ pt p = w := by
      intro p hp
      have h3 : pt p ∈ ({u, w} : Finset V) := by
        rw [← h1]
        exact mem_filter.2 ⟨mem_compl.2 (hptST p), hp ▸ (htn p).symm⟩
      simpa using h3
    apply hptinj
    rcases h2 p hp with h3 | h3 <;> rcases h2 q hq with h4 | h4
    · rw [h3, h4]
    · exact absurd ((hpq.1 h3).symm.trans h4) huw
    · exact absurd ((hpq.2 h4).symm.trans h3) huw
    · rw [h3, h4]
  choose u₀ hu₀ using hends
  let f : Fin (2 * m) × Fin 3 → Fin (3 * m) × Bool := fun p ↦ (tn p, decide (pt p = u₀ (tn p)))
  have hf : f.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨fun p q hpq ↦ ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.mk.injEq _ _ _ _ ▸ hpq
      refine hu₀ (tn p) p q rfl h1.symm ?_
      rw [← h1] at h2
      exact decide_eq_decide.1 h2
    · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_bool]
      omega
  let e := Equiv.ofBijective f hf
  have he : ∀ p, (e p).1 = tn p := fun _ ↦ rfl
  -- the edges of `G`
  have hadj1 : ∀ p q, G.Adj (pt p) (pt q) → p.1 = q.1 := fun p q hpq ↦
    hpt1 p q (mem_cs_of_adj (hpt q) hpq.symm (hptST p))
  have hadj2 : ∀ t s, ¬ G.Adj (eT t).1 (eT s).1 := fun t s ↦
    nb_eq_zero.1 (hT2 _ (eT t).2).1 _ (eT s).2
  refine ⟨e, (Equiv.ofBijective ψ hψ).symm, fun t ↦ ?_, fun v ↦ ?_, fun u v huv ↦ ?_⟩
  · -- the multigraph is connected without `t`
    have hends' : ∀ s, s ≠ t → ∀ x y,
        (withoutEdge e t).Reachable (e.symm (s, x)).1 (e.symm (s, y)).1 := by
      intro s hs x y
      by_cases h1 : (e.symm (s, x)).1 = (e.symm (s, y)).1
      · rw [h1]
      · have h2 : y = !x := by
          have h3 : ∀ x y : Bool, x ≠ y → y = !x := by decide
          exact h3 x y fun h4 ↦ h1 (by rw [h4])
        have h3 : (withoutEdge e t).Adj (e.symm (s, x)).1 (e.symm (s, y)).1 :=
          ⟨h1, s, hs, x, rfl, by rw [h2]⟩
        exact h3.reachable
    have key : ∀ (j : Fin (2 * m)) (u w : V) (p : G.Walk u w), (∀ z ∈ p.support, z ∉ insert (eT t).1 S) →
        (∃ q, w = pt q ∧ q.1 = j) →
        (∃ q, u = pt q ∧ (withoutEdge e t).Reachable q.1 j) ∨
          ∃ s, s ≠ t ∧ u = (eT s).1 ∧ ∀ x, (withoutEdge e t).Reachable (e.symm (s, x)).1 j := by
      intro j u w p
      induction p with
      | nil =>
        rintro - ⟨q, hq, rfl⟩
        exact Or.inl ⟨q, hq, Reachable.refl _⟩
      | @cons u u' w huu' p ih =>
        intro hsupp hw
        have h1 := ih (fun z hz ↦ hsupp z (by rw [Walk.support_cons]; exact List.mem_cons_of_mem _ hz)) hw
        have h2 : u ∉ insert (eT t).1 S := hsupp u (by simp)
        rw [mem_insert, not_or] at h2
        obtain ⟨a, rfl⟩ := hψ.surjective u
        rcases a with (q | s) | l
        · refine Or.inl ⟨q, rfl, ?_⟩
          rcases h1 with ⟨q', rfl, h3⟩ | ⟨s, hs, rfl, h3⟩
          · rw [hadj1 q q' huu']
            exact h3
          · have h4 : (e q).1 = s := (htn' q s huu').symm
            have h5 := h3 (e q).2
            rwa [← h4, Prod.mk.eta, Equiv.symm_apply_apply] at h5
        · have hs : s ≠ t := fun h3 ↦ h2.1 (by rw [← h3]; rfl)
          refine Or.inr ⟨s, hs, rfl, fun x ↦ ?_⟩
          rcases h1 with ⟨q', rfl, h3⟩ | ⟨s', -, rfl, -⟩
          · have h4 : (e q').1 = s := (htn' q' s huu'.symm).symm
            have h5 := hends' s hs x (e q').2
            rw [← h4, Prod.mk.eta, Equiv.symm_apply_apply] at h5
            rw [← h4]
            exact h5.trans h3
          · exact absurd huu' (hadj2 s s')
        · exact absurd (eS l).2 h2.2
    have hnot : ∀ p, pt p ∉ insert (eT t).1 S := by
      intro p hp
      rcases mem_insert.1 hp with h1 | h1
      · exact hptST p (mem_union_right _ (h1 ▸ (eT t).2))
      · exact hptST p (mem_union_left _ h1)
    have hreach : ∀ i j, (withoutEdge e t).Reachable i j := by
      intro i j
      obtain ⟨p, hp⟩ := hconn _ (eT t).2 (pt (i, 0)) (pt (j, 0)) (hnot _) (hnot _)
      rcases key j _ _ p hp ⟨(j, 0), rfl, rfl⟩ with ⟨q, hq, h1⟩ | ⟨s, -, hs, -⟩
      · rwa [← hptinj hq] at h1
      · exact absurd (mem_union_right S (hs ▸ (eT s).2)) (hptST _)
    exact { preconnected := hreach, nonempty := ⟨(e.symm (t, false)).1⟩ }
  · constructor
    · intro hv
      refine ⟨eS.symm ⟨v, hv⟩, ?_⟩
      rw [Equiv.symm_apply_eq]
      change v = (eS (eS.symm ⟨v, hv⟩)).1
      rw [Equiv.apply_symm_apply]
    · rintro ⟨j, hj⟩
      rw [Equiv.symm_apply_eq] at hj
      rw [hj]
      exact (eS j).2
  · obtain ⟨a, rfl⟩ := hψ.surjective u
    obtain ⟨b, rfl⟩ := hψ.surjective v
    have h1 : ∀ a, (Equiv.ofBijective ψ hψ).symm (ψ a) = a := fun a ↦
      (Equiv.ofBijective ψ hψ).symm_apply_apply a
    rw [h1, h1]
    refine ⟨fun h2 ↦ huv.ne (by rw [h2]), ?_⟩
    rintro (p | t) (q | s) rfl rfl
    · have h2 := hadj1 p q huv
      exact ⟨h2, fun h3 ↦ huv.ne (by rw [Prod.ext h2 h3])⟩
    · exact (htn' p s huv).symm
    · exact (htn' q t huv.symm).symm
    · exact absurd huv (hadj2 t s)

/-- **The extremal graphs.** Let `k ≥ 3`, and let `G` be `k`-leaf-connected with `10 * (k - 1)` vertices. Two
vertices of `G` have no cover if and only if there are a connected cubic multigraph without a bridge on
`2 * (k - 1)` vertices and a numbering of the vertices of `G` that makes `G` a spanning subgraph of the graph
of `inflate_extremal`. -/
theorem LeafConnected.extremal_iff (hk : 3 ≤ k) (h : LeafConnected G k)
    (hV : Fintype.card V = 10 * (k - 1)) : (∃ x y, x ≠ y ∧ ¬ HasCover G x y) ↔
      ∃ (e : Fin (2 * (k - 1)) × Fin 3 ≃ Fin (3 * (k - 1)) × Bool)
        (φ : V ≃ ((Fin (2 * (k - 1)) × Fin 3) ⊕ Fin (3 * (k - 1))) ⊕ Fin (k - 1)),
        (∀ t, (withoutEdge e t).Connected) ∧
          ∀ u v, G.Adj u v → (join (inflate e) (k - 1)).Adj (φ u) (φ v) := by
  constructor
  · rintro ⟨x, y, hxy, hno⟩
    obtain ⟨S, T, hST, hS, -⟩ := (h.not_hasCover_iff hk hxy).1 hno
    obtain ⟨e, φ, h1, -, h2⟩ := hST.exists_multigraph (m := k - 1) (by omega) hV fun t ht u w hu hw ↦ by
      obtain ⟨p, hp⟩ := h.exists_walk (by omega) (X := insert t S)
        ((card_insert_le _ _).trans (by omega)) hu hw
      exact ⟨p, fun z hz hz' ↦ hp z hz hz'⟩
    exact ⟨e, φ, h1, h2⟩
  · rintro ⟨e, φ, h1, h2⟩
    obtain ⟨-, -, -, h3⟩ := inflate_extremal (k := k) (e := e) (by omega) h1 (by simp)
    refine ⟨φ.symm (.inr ⟨0, by omega⟩), φ.symm (.inr ⟨1, by omega⟩), by simp, ?_⟩
    rintro ⟨σ, ψ, h4⟩
    refine h3 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp) ⟨σ, ψ.trans φ, ?_, ?_, fun i ↦ h2 _ _ (h4.path i),
      fun i j ↦ h2 _ _ (h4.cycle i j)⟩
    · rw [Equiv.trans_apply, h4.first, Equiv.apply_symm_apply]
    · rw [Equiv.trans_apply, h4.last, Equiv.apply_symm_apply]

end LeafConnectedness
