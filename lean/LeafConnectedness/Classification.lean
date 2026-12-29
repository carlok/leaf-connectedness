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
      (∀ v, v ∈ T ↔ ∃ t, φ v = .inl (.inr t)) ∧
      (∀ i, ∃ c : Comp G S T, ∀ a, φ.symm (.inl (.inl (i, a))) ∈ cs c) ∧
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
  refine ⟨e, (Equiv.ofBijective ψ hψ).symm, fun t ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun i ↦ ?_, fun u v huv ↦ ?_⟩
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
  · constructor
    · intro hv
      refine ⟨eT.symm ⟨v, hv⟩, ?_⟩
      rw [Equiv.symm_apply_eq]
      change v = (eT (eT.symm ⟨v, hv⟩)).1
      rw [Equiv.apply_symm_apply]
    · rintro ⟨j, hj⟩
      rw [Equiv.symm_apply_eq] at hj
      rw [hj]
      exact (eT j).2
  · exact ⟨eC i, fun a ↦ hpt (i, a)⟩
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
    obtain ⟨e, φ, h1, -, -, -, h2⟩ := hST.exists_multigraph (m := k - 1) (by omega) hV fun t ht u w hu hw ↦ by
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

/-! ### Which edges can be missing -/

/-- Let `(S, T)` be an obstruction with `#S = k - 1` in a `k`-leaf-connected graph on `10 * (k - 1)` vertices, so that
the graph is a spanning subgraph as in `LeafConnected.extremal_iff`. Then every vertex of `T` is adjacent to all of `S`, each
component is a triangle, and each of its vertices is adjacent to all vertices of `S` except at most one. -/
theorem Obstruction.adj_of_card_eq {S T : Finset V} (hO : Obstruction G S T) (hk : 3 ≤ k) (h : LeafConnected G k)
    (hS : #S = k - 1) (hV : Fintype.card V = 10 * (k - 1)) :
    (∀ t ∈ T, ∀ s ∈ S, G.Adj t s) ∧ (∀ c : Comp G S T, ∀ u ∈ cs c, ∀ v ∈ cs c, u ≠ v → G.Adj u v) ∧
      ∀ u, u ∉ S ∪ T → #S ≤ nb G u S + 1 := by
  classical
  obtain ⟨-, h2, h3⟩ := hO.of_card_eq (by rw [hV, hS])
  have hdeg := h.le_nb (by omega)
  refine ⟨fun t ht s hs ↦ ?_, fun c u hu v hv huv ↦ ?_, fun u hu ↦ ?_⟩
  · -- a vertex of `T` has only two neighbours outside `S`
    have h4 := nb_univ_split G t hO.disjoint
    have h5 := hdeg t
    have h6 := h2 t ht
    have h7 : ({w ∈ S | G.Adj t w} : Finset V) = S := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      rw [← nb_def]
      omega
    rw [← h7] at hs
    exact (mem_filter.1 hs).2
  · by_contra hno
    -- the third vertex `r` of the component is a leaf of a tree, together with `S`
    have h4 : #((cs c).erase u |>.erase v) = 1 := by
      rw [card_erase_of_mem (mem_erase.2 ⟨huv.symm, hv⟩), card_erase_of_mem hu, (h3 c).1]
    obtain ⟨r, hr⟩ := card_eq_one.1 h4
    have hr' : r ∈ ((cs c).erase u).erase v := by rw [hr]; exact mem_singleton_self r
    simp only [mem_erase] at hr'
    obtain ⟨hrv, hru, hrc⟩ := hr'
    have hall : ∀ w ∈ cs c, w = u ∨ w = v ∨ w = r := by
      intro w hw
      by_cases h5 : w = u
      · exact Or.inl h5
      by_cases h6 : w = v
      · exact Or.inr (Or.inl h6)
      have h7 : w ∈ ((cs c).erase u).erase v := mem_erase.2 ⟨h6, mem_erase.2 ⟨h5, hw⟩⟩
      rw [hr] at h7
      exact Or.inr (Or.inr (mem_singleton.1 h7))
    have hcS : ∀ w ∈ cs c, w ∉ S := fun w hw hwS ↦ notMem_of_mem_cs hw (mem_union_left _ hwS)
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #S by omega)
    set S' := (S.erase x).erase y with hS'
    have hS'S : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
    have hS'k : #S' + 2 = #S := by
      rw [hS', card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx]
      omega
    have hrS' : r ∉ S' := fun h5 ↦ hcS r hrc (hS'S h5)
    obtain ⟨R, hR, b, hb, hbs, hbL⟩ := h.exists_tree (L := insert r S') hxy
      (by rw [card_insert_of_notMem hrS']; omega)
      (by simp only [mem_insert, not_or]; exact ⟨fun e ↦ hcS r hrc (e ▸ hx), by simp [hS']⟩)
      (by simp only [mem_insert, not_or]; exact ⟨fun e ↦ hcS r hrc (e ▸ hy), by simp [hS']⟩)
    obtain ⟨m, r', h5, h6⟩ := main_identity hR hO.disjoint hb
    rw [hO.sum_eq hxy hx hy, hO.sum_eq_two hx hy, hO.odd_eq hx hy, inter_insert_of_notMem (hcS r hrc),
      inter_eq_right.2 hS'S, hbs, card_insert_of_notMem hrS'] at h5
    have h7 := hO.count
    have h8 : ∑ c, m c = 0 := by omega
    have h9 := h6 c
    rw [sum_eq_zero_iff.1 h8 c (mem_univ c)] at h9
    have h10 : 1 ≤ #(cs c ∩ insert r S') := card_pos.2 ⟨r, by simp [hrc]⟩
    have h11 : ∑ w ∈ cs c, (nb R w S + nb (G \ R) w T) = 0 := by split_ifs at h9 <;> omega
    have h12 := sum_eq_zero_iff.1 h11
    -- all edges between the component and `T` belong to the tree, and none between it and `S`
    have h13 : ∀ w ∈ cs c, nb R w univ = 1 + nb R w (cs c) := by
      intro w hw
      have h14 := h12 w hw
      have h15 := nb_sdiff hR w T
      have h16 := (h3 c).2 w hw
      rw [nb_univ_of_mem_cs hR hO.disjoint hw]
      omega
    have h14 : nb R r (cs c) = 0 := by
      have h15 := h13 r hrc
      rw [hbL r (mem_insert_self _ _)] at h15
      omega
    have h15 : nb R u (cs c) = 0 := by
      rw [nb_eq_zero]
      intro w hw hw'
      rcases hall w hw with rfl | rfl | rfl
      · exact hw'.ne rfl
      · exact hno (hR hw')
      · exact nb_eq_zero.1 h14 u hu hw'.symm
    have h16 := hb u
    have h17 : u ∉ insert r S' := by
      simp only [mem_insert, not_or]
      exact ⟨fun e ↦ hru e.symm, fun h5 ↦ hcS u hu (hS'S h5)⟩
    rw [ite_eq_right h17, h13 u hu, h15, coverDeg_eq_two hx hy (hcS u hu)] at h16
    omega
  · -- a vertex of a component has at most three neighbours outside `S`
    obtain ⟨c, hc⟩ := exists_cs (G := G) hu
    have h4 := nb_univ_of_mem_cs le_rfl hO.disjoint hc
    have h5 := hdeg u
    have h6 := (h3 c).2 u hc
    have h7 : nb G u (cs c) ≤ 2 := by
      have h8 : nb G u (cs c) = nb G u ((cs c).erase u) := nb_congr G u fun w hw ↦
        ⟨fun h9 ↦ mem_erase.2 ⟨hw.ne', h9⟩, fun h9 ↦ mem_of_mem_erase h9⟩
      rw [h8]
      refine (nb_le_card G u _).trans ?_
      rw [card_erase_of_mem hc, (h3 c).1]
    omega

/-- The edges that are never missing: those of `H = inflate e`, and those that join the hubs to the vertices of `H` which come
from edges of the multigraph. The edges between hubs, and between hubs and ports, are left out. -/
def core {ι τ : Type*} (e : ι × Fin 3 ≃ τ × Bool) (m : ℕ) : SimpleGraph (((ι × Fin 3) ⊕ τ) ⊕ Fin m) where
  Adj
    | .inl a, .inl b => (inflate e).Adj a b
    | .inl (.inr _), .inr _ => True
    | .inr _, .inl (.inr _) => True
    | _, _ => False
  symm := ⟨by
    rintro ((p | t) | j) ((q | s) | l) h
    all_goals first | exact (inflate e).symm.symm _ _ h | exact h⟩
  loopless := ⟨by
    rintro ((p | t) | j) h
    · exact (inflate e).loopless.irrefl _ h
    · exact (inflate e).loopless.irrefl _ h
    · exact h⟩

/-- **What the extremal graphs look like.** Let `k ≥ 3`, let `G` be `k`-leaf-connected with `10 * (k - 1)` vertices, and let
two vertices have no cover. Then there are a connected cubic multigraph `e` without a bridge and a numbering `φ` of the
vertices, such that `G` contains `core e (k - 1)`, is contained in `join (inflate e) (k - 1)`, and each port is adjacent to all
hubs except at most one. For `k = 3` the converse holds, too: `twenty_iff`. -/
theorem LeafConnected.exists_core (hk : 3 ≤ k) (h : LeafConnected G k) (hV : Fintype.card V = 10 * (k - 1))
    {x y : V} (hxy : x ≠ y) (hno : ¬ HasCover G x y) :
    ∃ (e : Fin (2 * (k - 1)) × Fin 3 ≃ Fin (3 * (k - 1)) × Bool)
      (φ : V ≃ ((Fin (2 * (k - 1)) × Fin 3) ⊕ Fin (3 * (k - 1))) ⊕ Fin (k - 1)),
      (∀ t, (withoutEdge e t).Connected) ∧
      (∀ u v, G.Adj u v → (join (inflate e) (k - 1)).Adj (φ u) (φ v)) ∧
      (∀ a b, (core e (k - 1)).Adj a b → G.Adj (φ.symm a) (φ.symm b)) ∧
      ∀ p j l, ¬ G.Adj (φ.symm (.inl (.inl p))) (φ.symm (.inr j)) →
        ¬ G.Adj (φ.symm (.inl (.inl p))) (φ.symm (.inr l)) → j = l := by
  classical
  obtain ⟨S, T, hO, hS, -⟩ := (h.not_hasCover_iff hk hxy).1 hno
  have hS' : #S = k - 1 := by omega
  obtain ⟨e, φ, h1, h2, h3, h4, h5⟩ := hO.exists_multigraph (m := k - 1) hS' hV fun t ht u w hu hw ↦ by
    obtain ⟨p, hp⟩ := h.exists_walk (by omega) (X := insert t S)
      ((card_insert_le _ _).trans (by omega)) hu hw
    exact ⟨p, fun z hz hz' ↦ hp z hz hz'⟩
  obtain ⟨h6, h7, h8⟩ := hO.adj_of_card_eq hk h hS' hV
  obtain ⟨-, -, h9⟩ := hO.of_card_eq (by rw [hV, hS'])
  have hSm : ∀ j, φ.symm (.inr j) ∈ S := fun j ↦ (h2 _).2 ⟨j, φ.apply_symm_apply _⟩
  have hTm : ∀ t, φ.symm (.inl (.inr t)) ∈ T := fun t ↦ (h3 _).2 ⟨t, φ.apply_symm_apply _⟩
  -- the edge between a port and its vertex of `T`
  have hpt : ∀ p, G.Adj (φ.symm (.inl (.inl p))) (φ.symm (.inl (.inr (e p).1))) := by
    intro p
    obtain ⟨c, hc⟩ := h4 p.1
    have h10 := (h9 c).2 _ (hc p.2)
    obtain ⟨t', ht'⟩ : ∃ t' ∈ T, G.Adj (φ.symm (.inl (.inl p))) t' := by
      by_contra hcon
      push Not at hcon
      rw [nb_eq_zero.2 hcon] at h10
      omega
    obtain ⟨t, ht⟩ := (h3 t').1 ht'.1
    have h11 := h5 _ _ ht'.2
    rw [φ.apply_symm_apply, ht] at h11
    have h12 : (e p).1 = t := h11.2 _ _ rfl rfl
    rw [h12, ← ht, φ.symm_apply_apply]
    exact ht'.2
  refine ⟨e, φ, h1, h5, ?_, fun p j l hj hl ↦ ?_⟩
  · rintro ((p | t) | j) ((q | s) | l) h10
    · obtain ⟨c, hc⟩ := h4 p.1
      have h11 : (p.1 = q.1 ∧ p.2 ≠ q.2) := h10
      have hq := hc q.2
      rw [h11.1] at hq
      refine h7 c _ (hc p.2) _ hq fun h12 ↦ h11.2 ?_
      have h13 := φ.symm.injective h12
      simp only [Sum.inl.injEq] at h13
      exact congrArg Prod.snd h13
    · have h11 : (e p).1 = s := h10
      rw [← h11]
      exact hpt p
    · exact absurd h10 (by simp [core])
    · have h11 : (e q).1 = t := h10
      rw [← h11]
      exact (hpt q).symm
    · exact absurd h10 (by simp [core, inflate])
    · exact h6 _ (hTm t) _ (hSm l)
    · exact absurd h10 (by simp [core])
    · exact (h6 _ (hTm s) _ (hSm j)).symm
    · exact absurd h10 (by simp [core])
  · by_contra hjl
    obtain ⟨c, hc⟩ := h4 p.1
    have h10 : #S ≤ nb G (φ.symm (.inl (.inl p))) S + 1 := h8 _ (notMem_of_mem_cs (hc p.2))
    have h11 : nb G (φ.symm (.inl (.inl p))) S ≤ #((S.erase (φ.symm (.inr j))).erase (φ.symm (.inr l))) := by
      rw [nb_def]
      refine card_le_card fun w hw ↦ ?_
      rw [mem_filter] at hw
      exact mem_erase.2 ⟨fun h12 ↦ hl (h12 ▸ hw.2), mem_erase.2 ⟨fun h12 ↦ hj (h12 ▸ hw.2), hw.1⟩⟩
    have h12 : φ.symm (.inr l) ≠ φ.symm (.inr j) := fun h13 ↦
      hjl (Sum.inr.inj (φ.symm.injective h13)).symm
    rw [card_erase_of_mem (mem_erase.2 ⟨h12, hSm l⟩), card_erase_of_mem (hSm j)] at h11
    omega

end LeafConnectedness
