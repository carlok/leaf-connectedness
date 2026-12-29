module

public import LeafConnectedness.Search

/-!
# Up to six vertices

A 3-leaf-connected graph on at most six vertices is Hamilton-connected. On four or five vertices it is
complete, and on six vertices every vertex has at most one other vertex that is not a neighbour.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {x y : V}

omit [Fintype V] in
/-- A Hamiltonian path from a list of all vertices. -/
theorem exists_isHamiltonian_of_equiv {a : ℕ} (g : Fin (a + 2) ≃ V) (h0 : g 0 = x)
    (h1 : g (Fin.last _) = y) (hadj : ∀ i : Fin (a + 1), G.Adj (g i.castSucc) (g i.succ)) :
    ∃ p : G.Walk x y, p.IsHamiltonian :=
  IsCover.isHamiltonian (σ := ⟨a, 0, Fin.elim0⟩) (φ := (Equiv.sumEmpty _ _).trans g)
    ⟨h0, h1, hadj, fun i ↦ i.elim0⟩ rfl

/-- The vertices can be numbered with `x` first and `y` last. -/
theorem exists_numbering {a : ℕ} (hn : Fintype.card V = a + 2) (hxy : x ≠ y) :
    ∃ g : Fin (a + 2) ≃ V, g 0 = x ∧ g (Fin.last _) = y := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let e₁ := e.trans (Equiv.swap (e 0) x)
  have h1 : e₁ 0 = x := by simp [e₁]
  let e₂ := e₁.trans (Equiv.swap (e₁ (Fin.last _)) y)
  refine ⟨e₂, ?_, by simp [e₂]⟩
  change Equiv.swap (e₁ (Fin.last _)) y (e₁ 0) = x
  rw [h1, Equiv.swap_apply_of_ne_of_ne _ hxy]
  rw [← h1]
  exact fun h ↦ by simpa [Fin.ext_iff] using e₁.injective h

/-- A `k`-leaf-connected graph on `k + 1` vertices is complete. -/
theorem LeafConnected.adj_of_card_eq {k : ℕ} (h : LeafConnected G k) (hn : Fintype.card V = k + 1)
    {u w : V} (huw : w ≠ u) : G.Adj w u := by
  obtain ⟨T, hT, hT1, hT2⟩ := h.2 (univ.erase u)
    (by rw [card_erase_of_mem (mem_univ u), card_univ, hn, Nat.add_sub_cancel])
  obtain ⟨p, hp, -⟩ := hT1.existsUnique_path w u
  have h0 : p.length ≠ 0 := fun h0 ↦ huw (Walk.eq_of_length_eq_zero h0)
  by_cases h1 : p.length = 1
  · exact hT (Walk.adj_of_length_eq_one h1)
  · exfalso
    have h2 : p.getVert 1 ≠ w := fun e ↦ by
      have := hp.getVert_injOn (Set.mem_Iic.2 (by omega : 1 ≤ p.length)) (Set.mem_Iic.2 (Nat.zero_le _))
        (e.trans p.getVert_zero.symm)
      omega
    have h3 : p.getVert 1 ≠ u := fun e ↦ by
      have := hp.getVert_injOn (Set.mem_Iic.2 (by omega : 1 ≤ p.length)) (Set.mem_Iic.2 le_rfl)
        (e.trans p.getVert_length.symm)
      omega
    exact not_leaf_of_inner hp (p.getVert_mem_support 1) h2 h3 ((hT2 _).1 (by simpa using h3))

/-- On five or six vertices, two different vertices that are not neighbours of `v` cannot both be
different from `v`; on five vertices there is none. -/
theorem LeafConnected.card_nonadj_le (h : LeafConnected G 3) (hn : 5 ≤ Fintype.card V) (v : V)
    (A : Finset V) (hA : ∀ u ∈ A, ¬ G.Adj v u) : #A + 4 ≤ Fintype.card V := by
  classical
  have h1 := h.le_nb hn v
  have h2 : Disjoint A ({u ∈ univ | G.Adj v u} : Finset V) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    exact hA u hu (mem_filter.1 hu').2
  have h3 := card_le_univ (A ∪ ({u ∈ univ | G.Adj v u} : Finset V))
  rw [card_union_of_disjoint h2] at h3
  unfold nb at h1
  omega

omit [DecidableEq V] in
theorem exists_notMem_of_card_lt (A : Finset V) (h : #A < Fintype.card V) : ∃ v, v ∉ A := by
  by_contra hno
  push Not at hno
  rw [eq_univ_iff_forall.2 hno, card_univ] at h
  exact lt_irrefl _ h

/-- On six vertices: take neighbours `a` of `x` and `d` of `y`, and call the other two vertices `r` and
`s`. One of the orders `a r d s`, `a r s d`, `a s r d` gives a Hamiltonian path. -/
theorem LeafConnected.hamiltonConnected_of_card_eq_six (h : LeafConnected G 3)
    (hn : Fintype.card V = 6) : HamiltonConnected G := by
  intro x y hxy
  -- a vertex has at most one other vertex that is not a neighbour
  have huniq : ∀ u v w : V, u ≠ v → u ≠ w → v ≠ w → ¬ G.Adj u v → G.Adj u w := by
    intro u v w huv huw hvw h1
    by_contra h2
    have h3 := h.card_nonadj_le (by omega) u {u, v, w} (by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact G.loopless.irrefl _
      · exact h1
      · exact h2)
    rw [card_insert_of_notMem (by simp [huv, huw]), card_pair hvw] at h3
    omega
  have ham : ∀ a b c d : V, [x, a, b, c, d, y].Nodup → G.Adj x a → G.Adj a b → G.Adj b c →
      G.Adj c d → G.Adj d y → ∃ p : G.Walk x y, p.IsHamiltonian := by
    intro a b c d hnd h1 h2 h3 h4 h5
    refine ⟨.cons h1 (.cons h2 (.cons h3 (.cons h4 (.cons h5 .nil)))),
      Walk.isHamiltonian_iff_isPath_and_length_eq.2 ⟨?_, by simp [hn]⟩⟩
    rw [Walk.isPath_def]
    exact hnd
  obtain ⟨a, ha, hxa⟩ : ∃ a, a ∉ ({x, y} : Finset V) ∧ G.Adj x a := by
    by_contra hno
    push Not at hno
    have h1 := h.card_nonadj_le (by omega) x ({x, y} : Finset V)ᶜ fun u hu ↦ hno u (mem_compl.1 hu)
    rw [card_compl, card_pair hxy] at h1
    omega
  simp only [mem_insert, mem_singleton, not_or] at ha
  obtain ⟨d, hd, hyd⟩ : ∃ d, d ∉ ({x, y, a} : Finset V) ∧ G.Adj y d := by
    by_contra hno
    push Not at hno
    have h1 := h.card_nonadj_le (by omega) y ({x, y, a} : Finset V)ᶜ fun u hu ↦ hno u (mem_compl.1 hu)
    have h2 := card_le_three (a := x) (b := y) (c := a)
    rw [card_compl] at h1
    omega
  simp only [mem_insert, mem_singleton, not_or] at hd
  obtain ⟨r, hr⟩ := exists_notMem_of_card_lt ({x, y, a, d} : Finset V)
    (by have := card_le_four (a := x) (b := y) (c := a) (d := d); omega)
  simp only [mem_insert, mem_singleton, not_or] at hr
  obtain ⟨s, hs⟩ := exists_notMem_of_card_lt ({x, y, a, d, r} : Finset V)
    (by have := card_le_five (a := x) (b := y) (c := a) (d := d) (e := r); omega)
  simp only [mem_insert, mem_singleton, not_or] at hs
  obtain ⟨ax, ay⟩ := ha
  obtain ⟨dx, dy, da⟩ := hd
  obtain ⟨rx, ry, ra, rd⟩ := hr
  obtain ⟨sx, sy, sa, sd, sr⟩ := hs
  by_cases hrs : G.Adj r s
  · by_cases h1 : G.Adj a r ∧ G.Adj s d
    · refine ham a r s d ?_ hxa h1.1 hrs h1.2 hyd.symm
      grind
    · have h2 : G.Adj a s ∧ G.Adj r d := by
        by_cases h3 : G.Adj a r
        · have h4 : ¬ G.Adj s d := fun h4 ↦ h1 ⟨h3, h4⟩
          exact ⟨(huniq s d a sd sa da h4).symm,
            (huniq d s r (Ne.symm sd) (Ne.symm rd) sr fun h5 ↦ h4 h5.symm).symm⟩
        · exact ⟨huniq a r s (Ne.symm ra) (Ne.symm sa) (Ne.symm sr) h3,
            huniq r a d ra rd (Ne.symm da) fun h5 ↦ h3 h5.symm⟩
      refine ham a s r d ?_ hxa h2.1 hrs.symm h2.2 hyd.symm
      grind
  · refine ham a r d s ?_ hxa (huniq r s a (Ne.symm sr) ra sa hrs).symm
      (huniq r s d (Ne.symm sr) rd sd hrs)
      (huniq s r d sr sd rd fun h5 ↦ hrs h5.symm).symm
      (huniq s r y sr sy ry fun h5 ↦ hrs h5.symm)
    grind

/-- A complete graph is Hamilton-connected. -/
theorem hamiltonConnected_of_complete (hadj : ∀ u w : V, w ≠ u → G.Adj w u) : HamiltonConnected G := by
  intro x y hxy
  have h2 : 1 < Fintype.card V := Fintype.one_lt_card_iff.2 ⟨x, y, hxy⟩
  obtain ⟨g, hg, hg'⟩ := exists_numbering (a := Fintype.card V - 2) (by omega) hxy
  refine exists_isHamiltonian_of_equiv g hg hg' fun i ↦ hadj _ _ (g.injective.ne ?_)
  simp [Fin.ext_iff]

/-- Up to six vertices, 3-leaf-connected graphs are Hamilton-connected. -/
theorem LeafConnected.hamiltonConnected_of_card_le_six (h : LeafConnected G 3)
    (hn : Fintype.card V ≤ 6) : HamiltonConnected G := by
  classical
  have h4 : 3 < Fintype.card V := h.1
  obtain h5 | h5 | h5 : Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6 := by omega
  · exact hamiltonConnected_of_complete fun u w huw ↦ h.adj_of_card_eq h5 huw
  · refine hamiltonConnected_of_complete fun u w huw ↦ ?_
    by_contra hno
    have h6 := h.card_nonadj_le (by omega) w {w, u} (by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact G.loopless.irrefl _
      · exact hno)
    rw [card_pair huw] at h6
    omega
  · exact h.hamiltonConnected_of_card_eq_six h5

end LeafConnectedness
