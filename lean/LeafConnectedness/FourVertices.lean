module

public import Mathlib.Data.Fintype.Perm
public import LeafConnectedness.TwentyList

/-!
# All graphs on 20 vertices that attain the bound

A connected cubic multigraph without a bridge on four vertices is `K₄` (`tetra`) or the ring with two double edges
(`ring 1`), up to a numbering of vertices, edges and ports (`tetra_or_ring`). With `LeafConnected.exists_core`,
`leafConnected_tetra` and `leafConnected_ring` this gives the list of all 3-leaf-connected graphs on 20 vertices in which
some two vertices have no cover (`twenty_iff`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {ι τ ι' τ' V : Type*}

/-- The vertices at the two ends of the edge `t`. -/
def ends (e : ι × Fin 3 ≃ τ × Bool) (t : τ) : Sym2 ι := s((e.symm (t, false)).1, (e.symm (t, true)).1)

theorem mem_ends {e : ι × Fin 3 ≃ τ × Bool} {i : ι} {t : τ} :
    i ∈ ends e t ↔ ∃ p : ι × Fin 3, p.1 = i ∧ (e p).1 = t := by
  rw [ends, Sym2.mem_iff]
  constructor
  · rintro (h | h)
    · exact ⟨_, h.symm, by simp⟩
    · exact ⟨_, h.symm, by simp⟩
  · rintro ⟨p, rfl, rfl⟩
    have h4 : e.symm ((e p).1, (e p).2) = p := by simp
    cases hx : (e p).2 <;> rw [hx] at h4
    · exact Or.inl (by rw [h4])
    · exact Or.inr (by rw [h4])

/-- Every set of vertices is left by an edge different from `t`. -/
theorem exists_crossing {e : ι × Fin 3 ≃ τ × Bool} {t : τ} (h : (withoutEdge e t).Connected) (A : Set ι) {i j : ι}
    (hi : i ∈ A) (hj : j ∉ A) : ∃ s, s ≠ t ∧ ∃ u v, u ∈ A ∧ v ∉ A ∧ ends e s = s(u, v) := by
  obtain ⟨p⟩ := h.preconnected i j
  obtain ⟨d, -, h1, h2⟩ := p.exists_boundary_dart A hi hj
  obtain ⟨-, s, hs, x, h3, h4⟩ := d.adj
  refine ⟨s, hs, d.fst, d.snd, h1, h2, ?_⟩
  rw [← h3, ← h4, ends]
  cases x
  · rfl
  · exact Sym2.eq_swap

/-- There are no loops, since the third edge at a loop is a bridge. -/
theorem no_loop [Nontrivial ι] {e : ι × Fin 3 ≃ τ × Bool} (hbr : ∀ t, (withoutEdge e t).Connected) (t : τ) :
    (e.symm (t, false)).1 ≠ (e.symm (t, true)).1 := by
  intro h
  have hp : e (e.symm (t, false)) = (t, false) := e.apply_symm_apply _
  have hq : e (e.symm (t, true)) = (t, true) := e.apply_symm_apply _
  have h5 : ends e t = s((e.symm (t, false)).1, (e.symm (t, false)).1) := by rw [ends, ← h]
  generalize e.symm (t, false) = p at *
  generalize e.symm (t, true) = q at *
  have ha : p.2 ≠ q.2 := fun h' ↦ by
    rw [Prod.ext h h', hq] at hp
    simp at hp
  -- the third port
  obtain ⟨c, hc⟩ : ∃ c : Fin 3, ∀ x, x = p.2 ∨ x = q.2 ∨ x = c := by
    generalize p.2 = a at *
    generalize q.2 = b at *
    clear h5 h hp hq
    revert a b
    decide
  obtain ⟨j, hj⟩ := exists_ne p.1
  obtain ⟨s, hs, u, v, hu, hv, huv⟩ := exists_crossing (hbr (e (p.1, c)).1) {p.1} rfl
    (show j ∉ ({p.1} : Set ι) from hj)
  obtain ⟨r, hr1, hr2⟩ := mem_ends.1 (show u ∈ ends e s by rw [huv]; exact Sym2.mem_mk_left _ _)
  have hu' : u = p.1 := hu
  have h4 : s = t := by
    rcases hc r.2 with h3 | h3 | h3
    · rw [← hr2, show r = p from Prod.ext (hr1.trans hu') h3, hp]
    · rw [← hr2, show r = q from Prod.ext (hr1.trans (hu'.trans h)) h3, hq]
    · exact absurd (by rw [← hr2, show r = (p.1, c) from Prod.ext (hr1.trans hu') h3]) hs
  rw [h4, h5] at huv
  have h6 : v ∈ s(p.1, p.1) := by rw [huv]; exact Sym2.mem_mk_right _ _
  exact hv (by simpa using h6)

/-- The port of an edge at a vertex. -/
theorem port_unique {e : ι × Fin 3 ≃ τ × Bool} (hl : ∀ t, (e.symm (t, false)).1 ≠ (e.symm (t, true)).1)
    {p q : ι × Fin 3} (h1 : p.1 = q.1) (h2 : (e p).1 = (e q).1) : p = q := by
  apply e.injective
  refine Prod.ext h2 ?_
  by_contra h3
  have h4 : e.symm ((e p).1, (e p).2) = p := by simp
  have h5 : e.symm ((e p).1, (e q).2) = q := by rw [h2]; simp
  cases hx : (e p).2 <;> cases hy : (e q).2 <;> rw [hx] at h4 <;> rw [hy] at h5
  · exact h3 (hx.trans hy.symm)
  · exact hl (e p).1 (by rw [h4, h5]; exact h1)
  · exact hl (e p).1 (by rw [h4, h5]; exact h1.symm)
  · exact h3 (hx.trans hy.symm)

/-- Two multigraphs with the same numbers of edges between their vertices are isomorphic. -/
theorem exists_iso [Fintype ι] [Fintype ι'] [Fintype τ] [Fintype τ'] [DecidableEq ι] [DecidableEq ι']
    {e : ι × Fin 3 ≃ τ × Bool} {e' : ι' × Fin 3 ≃ τ' × Bool}
    (hl : ∀ t, (e.symm (t, false)).1 ≠ (e.symm (t, true)).1) (σ : ι ≃ ι')
    (h : ∀ c : Sym2 ι, #{t | ends e t = c} = #{t | ends e' t = c.map σ}) :
    ∃ (π : ι × Fin 3 ≃ ι' × Fin 3) (ρ : τ ≃ τ'), (∀ p, (π p).1 = σ p.1) ∧ ∀ p, (e' (π p)).1 = ρ (e p).1 := by
  classical
  have h1 : ∀ c : Sym2 ι', Nonempty ({t // (ends e t).map σ = c} ≃ {t // ends e' t = c}) := by
    intro c
    obtain ⟨c, rfl⟩ : ∃ c₀ : Sym2 ι, c = c₀.map σ := ⟨c.map σ.symm, by induction c with | _ a b => simp⟩
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simp only [(Sym2.map.injective σ.injective).eq_iff]
    exact h c
  let ρ : τ ≃ τ' := Equiv.ofFiberEquiv fun c ↦ (h1 c).some
  have hρ : ∀ t, ends e' (ρ t) = (ends e t).map σ := fun t ↦ Equiv.ofFiberEquiv_map (fun c ↦ (h1 c).some) t
  have h2 : ∀ p : ι × Fin 3, ∃ q : ι' × Fin 3, q.1 = σ p.1 ∧ (e' q).1 = ρ (e p).1 := by
    intro p
    have h3 : σ p.1 ∈ ends e' (ρ (e p).1) := by
      rw [hρ, Sym2.mem_map]
      exact ⟨p.1, mem_ends.2 ⟨p, rfl, rfl⟩, rfl⟩
    exact mem_ends.1 h3
  choose π hπ using h2
  have h3 : Function.Injective π := by
    intro p q hpq
    have h4 : p.1 = q.1 := σ.injective (by rw [← (hπ p).1, ← (hπ q).1, hpq])
    have h5 : (e p).1 = (e q).1 := ρ.injective (by rw [← (hπ p).2, ← (hπ q).2, hpq])
    exact port_unique hl h4 h5
  have h6 : Function.Bijective π := (Fintype.bijective_iff_injective_and_card π).2 ⟨h3, by simp [Fintype.card_congr σ]⟩
  exact ⟨Equiv.ofBijective π h6, ρ, fun p ↦ (hπ p).1, fun p ↦ (hπ p).2⟩

/-! ### Four vertices -/

/-- Every vertex has three edges to other vertices. -/
theorem sum_edges [Fintype τ] {e : Fin 4 × Fin 3 ≃ τ × Bool} (hl : ∀ t, (e.symm (t, false)).1 ≠ (e.symm (t, true)).1)
    (i : Fin 4) : ∑ j, (if j = i then 0 else #{t | ends e t = s(i, j)}) = 3 := by
  classical
  have h1 : ∑ p : Fin 4 × Fin 3, (if p.1 = i then 1 else 0) = 3 := by revert i; decide
  rw [← e.symm.sum_comp, Fintype.sum_prod_type] at h1
  have h2 : ∀ j, (if j = i then 0 else #{t | ends e t = s(i, j)}) =
      ∑ t, (if j = i then 0 else if ends e t = s(i, j) then 1 else 0) := by
    intro j
    split_ifs
    · simp
    · rw [card_filter]
  rw [sum_congr rfl fun j _ ↦ h2 j, sum_comm, ← h1]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [Fintype.sum_bool, ends]
  have h3 := hl t
  generalize (e.symm (t, false)).1 = u at *
  generalize (e.symm (t, true)).1 = v at *
  clear h1 h2
  revert i u v
  decide

/-- The numbers of edges between four vertices, given those at the vertex `0`. -/
def tab (a b c : ℕ) : Fin 4 → Fin 4 → ℕ := ![![0, a, b, c], ![a, 0, c, b], ![b, c, 0, a], ![c, b, a, 0]]

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- If every set of vertices is left by an edge, these are the numbers for `K₄`, or for the ring in some order. -/
theorem tab_cases : ∀ a b c : Fin 4, a.val + b.val + c.val = 3 →
    (∀ A : Finset (Fin 4), A.Nonempty → A ≠ univ → ∃ u ∈ A, ∃ v ∉ A, tab a b c u v ≠ 0) →
    (a = 1 ∧ b = 1 ∧ c = 1) ∨ (a, b, c) ∈ ({(2, 1, 0), (2, 0, 1), (1, 2, 0), (0, 2, 1), (1, 0, 2), (0, 1, 2)} :
      Finset (Fin 4 × Fin 4 × Fin 4)) := by
  decide +kernel

theorem tab_tetra : ∀ i j, tab 1 1 1 i j = #{t | ends tetra t = s(i, j)} := by
  decide +kernel

theorem tab_ring : ∀ x ∈ ({(2, 1, 0), (2, 0, 1), (1, 2, 0), (0, 2, 1), (1, 0, 2), (0, 1, 2)} : Finset (Fin 4 × Fin 4 × Fin 4)),
    ∃ σ : Fin 4 ≃ Fin 2 × Bool, ∀ i j, tab x.1 x.2.1 x.2.2 i j = #{t | ends (ring 1) t = s(σ i, σ j)} := by
  decide +kernel

/-- The multigraphs `e` and `e'` are isomorphic: there are bijections of the ports and of the edges that respect the
vertices and the ends of the edges. -/
def Same (e : ι × Fin 3 ≃ τ × Bool) (e' : ι' × Fin 3 ≃ τ' × Bool) : Prop :=
  ∃ (π : ι × Fin 3 ≃ ι' × Fin 3) (ρ : τ ≃ τ'), (∀ p q, (π p).1 = (π q).1 ↔ p.1 = q.1) ∧
    ∀ p, (e' (π p)).1 = ρ (e p).1

/-- **Four vertices.** A connected cubic multigraph without a bridge on four vertices is `K₄` or the ring with two double
edges. -/
theorem tetra_or_ring [Fintype τ] {e : Fin 4 × Fin 3 ≃ τ × Bool} (hbr : ∀ t, (withoutEdge e t).Connected) :
    Same e tetra ∨ Same e (ring 1) := by
  classical
  have hl := no_loop hbr
  set w : Fin 4 → Fin 4 → ℕ := fun i j ↦ #{t | ends e t = s(i, j)} with hw
  have hs : ∀ i, ∑ j, (if j = i then 0 else w i j) = 3 := sum_edges hl
  have hsymm : ∀ i j, w i j = w j i := fun i j ↦ by simp only [hw, Sym2.eq_swap (a := i)]
  have hdiag : ∀ i, w i i = 0 := by
    intro i
    simp only [hw]
    rw [card_eq_zero, filter_eq_empty_iff]
    intro t _ ht
    rw [ends, Sym2.eq_iff] at ht
    exact hl t (by rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact h1.trans h2.symm)
  have h0 := hs 0
  have h1 := hs 1
  have h2 := hs 2
  have h3 := hs 3
  simp only [Fin.sum_univ_four] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  have e01 := hsymm 0 1
  have e02 := hsymm 0 2
  have e03 := hsymm 0 3
  have e12 := hsymm 1 2
  have e13 := hsymm 1 3
  have e23 := hsymm 2 3
  have htab : ∀ i j, w i j = tab (w 0 1) (w 0 2) (w 0 3) i j := by
    intro i j
    have d0 := hdiag 0
    have d1 := hdiag 1
    have d2 := hdiag 2
    have d3 := hdiag 3
    clear_value w
    fin_cases i <;> fin_cases j <;> simp [tab] <;> omega
  have hcut : ∀ A : Finset (Fin 4), A.Nonempty → A ≠ univ →
      ∃ u ∈ A, ∃ v ∉ A, tab (w 0 1) (w 0 2) (w 0 3) u v ≠ 0 := by
    rintro A ⟨i, hi⟩ hA
    obtain ⟨j, hj⟩ : ∃ j, j ∉ A := by
      by_contra! h
      exact hA (eq_univ_iff_forall.2 h)
    obtain ⟨s, -, u, v, hu, hv, h⟩ := exists_crossing (hbr (e (0, 0)).1) (A : Set (Fin 4)) hi hj
    refine ⟨u, hu, v, hv, ?_⟩
    rw [← htab]
    exact card_ne_zero.2 ⟨s, by simpa using h⟩
  rcases tab_cases ⟨w 0 1, by omega⟩ ⟨w 0 2, by omega⟩ ⟨w 0 3, by omega⟩ (by simpa using by omega) hcut with h4 | h4
  · obtain ⟨h5, h6, h7⟩ := h4
    have h5' : w 0 1 = 1 := congrArg Fin.val h5
    have h6' : w 0 2 = 1 := congrArg Fin.val h6
    have h7' : w 0 3 = 1 := congrArg Fin.val h7
    rw [h5', h6', h7'] at htab
    obtain ⟨π, ρ, h8, h9⟩ := exists_iso (e' := tetra) hl (Equiv.refl _) fun c ↦ by
      induction c with | _ i j => exact (htab i j).trans (tab_tetra i j)
    exact Or.inl ⟨π, ρ, fun p q ↦ by rw [h8, h8, Equiv.apply_eq_iff_eq], h9⟩
  · obtain ⟨σ, hσ⟩ := tab_ring _ h4
    obtain ⟨π, ρ, h8, h9⟩ := exists_iso (e' := ring 1) hl σ fun c ↦ by
      induction c with | _ i j => exact (htab i j).trans (hσ i j)
    exact Or.inr ⟨π, ρ, fun p q ↦ by rw [h8, h8, σ.apply_eq_iff_eq], h9⟩

/-! ### The list -/

/-- `G` arises from `join (inflate e) 2` by deleting, possibly, the edge between the two hubs, and at each port at most one
edge to a hub. -/
def InList (e : ι × Fin 3 ≃ τ × Bool) (G : SimpleGraph V) : Prop :=
  ∃ φ : V ≃ ((ι × Fin 3) ⊕ τ) ⊕ Fin 2, (∀ a b, (core e 2).Adj a b → G.Adj (φ.symm a) (φ.symm b)) ∧
    (∀ u v, G.Adj u v → (join (inflate e) 2).Adj (φ u) (φ v)) ∧
    ∀ p, G.Adj (φ.symm (.inl (.inl p))) (φ.symm (.inr 0)) ∨ G.Adj (φ.symm (.inl (.inl p))) (φ.symm (.inr 1))

theorem InList.congr {e : ι × Fin 3 ≃ τ × Bool} {e' : ι' × Fin 3 ≃ τ' × Bool} {G : SimpleGraph V} (h : InList e G)
    (hs : Same e e') : InList e' G := by
  obtain ⟨φ, h1, h2, h3⟩ := h
  obtain ⟨π, ρ, h4, h5⟩ := hs
  have h6 : ∀ a b, (inflate e').Adj (Sum.map π ρ a) (Sum.map π ρ b) ↔ (inflate e).Adj a b := by
    rintro (p | t) (q | s)
    · change (π p).1 = (π q).1 ∧ (π p).2 ≠ (π q).2 ↔ p.1 = q.1 ∧ p.2 ≠ q.2
      rw [h4]
      refine and_congr_right fun h7 ↦ not_congr ⟨fun h8 ↦ ?_, fun h8 ↦ ?_⟩
      · rw [π.injective (Prod.ext ((h4 p q).2 h7) h8)]
      · rw [Prod.ext h7 h8]
    · change (e' (π p)).1 = ρ s ↔ (e p).1 = s
      rw [h5, ρ.apply_eq_iff_eq]
    · change (e' (π q)).1 = ρ t ↔ (e q).1 = t
      rw [h5, ρ.apply_eq_iff_eq]
    · exact Iff.rfl
  refine ⟨φ.trans ((π.sumCongr ρ).sumCongr (Equiv.refl _)), ?_, ?_, ?_⟩
  · intro a b hab
    refine h1 (((π.sumCongr ρ).sumCongr (Equiv.refl _)).symm a) (((π.sumCongr ρ).sumCongr (Equiv.refl _)).symm b) ?_
    obtain ⟨a, rfl⟩ := ((π.sumCongr ρ).sumCongr (Equiv.refl (Fin 2))).surjective a
    obtain ⟨b, rfl⟩ := ((π.sumCongr ρ).sumCongr (Equiv.refl (Fin 2))).surjective b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rcases a with a | j <;> rcases b with b | l
    · exact (h6 a b).1 hab
    · rcases a with p | t <;> exact hab
    · rcases b with q | s <;> exact hab
    · exact hab
  · intro u v huv
    have h7 := h2 u v huv
    rw [Equiv.trans_apply, Equiv.trans_apply]
    generalize φ u = a at *
    generalize φ v = b at *
    refine ⟨fun h8 ↦ h7.1 (Equiv.injective _ h8), ?_⟩
    rcases a with a | j <;> rcases b with b | l <;> intro a' b' ha' hb'
    · obtain rfl := Sum.inl.inj ha'
      obtain rfl := Sum.inl.inj hb'
      exact (h6 _ _).2 (h7.2 _ _ rfl rfl)
    all_goals simp at ha' hb'
  · intro p
    obtain ⟨p, rfl⟩ := π.surjective p
    have h7 := h3 p
    simpa using h7

/-- **All graphs on 20 vertices that attain the bound.** A graph on 20 vertices is 3-leaf-connected and has two vertices
without a cover if and only if it belongs to the list of `K₄` or to that of the ring. -/
theorem twenty_iff [Fintype V] {G : SimpleGraph V} (hV : Fintype.card V = 20) :
    (LeafConnected G 3 ∧ ∃ x y, x ≠ y ∧ ¬ HasCover G x y) ↔ InList tetra G ∨ InList (ring 1) G := by
  classical
  constructor
  · rintro ⟨h, x, y, hxy, hno⟩
    obtain ⟨e, φ, h1, h2, h3, h4⟩ : ∃ (e : Fin 4 × Fin 3 ≃ Fin 6 × Bool) (φ : V ≃ ((Fin 4 × Fin 3) ⊕ Fin 6) ⊕ Fin 2),
      (∀ t, (withoutEdge e t).Connected) ∧
      (∀ u v, G.Adj u v → (join (inflate e) 2).Adj (φ u) (φ v)) ∧
      (∀ a b, (core e 2).Adj a b → G.Adj (φ.symm a) (φ.symm b)) ∧
      ∀ p j l, ¬ G.Adj (φ.symm (.inl (.inl p))) (φ.symm (.inr j)) →
        ¬ G.Adj (φ.symm (.inl (.inl p))) (φ.symm (.inr l)) → j = l := h.exists_core le_rfl hV hxy hno
    have h5 : InList e G := ⟨φ, h3, h2, fun p ↦ by
      by_contra! h6
      exact absurd (h4 p 0 1 h6.1 h6.2) (by decide)⟩
    exact (tetra_or_ring h1).imp h5.congr h5.congr
  · have key : ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (e : ι × Fin 3 ≃ τ × Bool), Fintype.card ι = 4 →
        (∀ t, (withoutEdge e t).Connected) →
        (∀ H : SimpleGraph (((ι × Fin 3) ⊕ τ) ⊕ Fin 2), core e 2 ≤ H →
          (∀ p, H.Adj (.inl (.inl p)) (.inr 0) ∨ H.Adj (.inl (.inl p)) (.inr 1)) → LeafConnected H 3) →
        InList e G → LeafConnected G 3 ∧ ∃ x y, x ≠ y ∧ ¬ HasCover G x y := by
      intro ι τ _ _ e hι hbr hlc ⟨φ, h1, h2, h3⟩
      constructor
      · have h4 := (hlc (G.comap φ.symm) (fun a b hab ↦ h1 a b hab) h3).comap φ
        have h5 : (G.comap φ.symm).comap φ = G := by ext; simp
        rwa [h5] at h4
      · obtain ⟨-, -, -, h4⟩ := inflate_extremal (k := 3) (e := e) (by omega) hbr (by simpa using hι)
        refine ⟨φ.symm (.inr 0), φ.symm (.inr 1), by simp, ?_⟩
        rintro ⟨σ, ψ, h5⟩
        refine h4 0 1 (by simp) ⟨σ, ψ.trans φ, ?_, ?_, fun i ↦ h2 _ _ (h5.path i), fun i j ↦ h2 _ _ (h5.cycle i j)⟩
        · rw [Equiv.trans_apply, h5.first, Equiv.apply_symm_apply]
        · rw [Equiv.trans_apply, h5.last, Equiv.apply_symm_apply]
    rintro (h | h)
    · exact key tetra (by simp) tetra_connected (fun H ↦ leafConnected_tetra) h
    · exact key (ring 1) (by simp) (ring_connected 1) (fun H ↦ leafConnected_ring) h

end LeafConnectedness
