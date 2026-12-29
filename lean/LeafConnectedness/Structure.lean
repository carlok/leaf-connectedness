module

public import LeafConnectedness.Deficiency

/-!
# The structure theorem, in terms of degrees

`ten_mul_le_card`: if a `k`-leaf-connected graph on at least `k + 2` vertices, `k ≥ 3`, has no spanning
subgraph with degree 1 at `x` and `y` and degree 2 elsewhere (that is, no `x`–`y` path together with
disjoint cycles through all other vertices), then it has at least `10 (k - 1)` vertices. For `k = 3` this is
Theorem 3.1 of `PROOFS.md`, with the bound 20.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- The degrees in a cover: 1 at `x` and `y`, and 2 elsewhere. -/
def coverDeg (x y v : V) : ℕ := if v = x ∨ v = y then 1 else 2

omit [Fintype V] in
theorem coverDeg_of_ne {x y v : V} (h1 : v ≠ x) (h2 : v ≠ y) : coverDeg x y v = 2 := by
  simp [coverDeg, h1, h2]

omit [Fintype V] in
theorem coverDeg_le (x y v : V) : coverDeg x y v ≤ 2 := by
  unfold coverDeg
  split_ifs <;> omega

/-- Tutte's f-factor theorem in the notation used here. -/
theorem exists_violator (G : SimpleGraph V) (f : V → ℕ)
    (hno : ¬ ∃ F ≤ G, ∀ v, nb F v univ = f v) :
    ∃ S T : Finset V, Disjoint S T ∧
      ∑ s ∈ S, f s + ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) < ∑ t ∈ T, f t + odd G f S T := by
  classical
  by_contra hcon
  push Not at hcon
  apply hno
  have key : ∀ S T : Finset V, Disjoint S T →
      (FFactor.oddCount G f S T : ℤ) ≤ ∑ v ∈ S, (f v : ℤ) - ∑ v ∈ T, (f v : ℤ) +
        ∑ v ∈ T, (#{u ∈ G.neighborFinset v | u ∉ S} : ℤ) := by
    intro S T hST
    have h1 := hcon S T hST
    have h2 : ∀ t ∈ T, #{u ∈ G.neighborFinset t | u ∉ S} = nb G t T + nb G t (S ∪ T)ᶜ := by
      intro t _
      rw [← nb_union]
      · unfold nb
        congr 1
        ext u
        simp only [mem_filter, mem_neighborFinset, mem_union, mem_compl, not_or]
        have h3 : u ∈ S → u ∉ T := fun h h' ↦ Finset.disjoint_left.1 hST h h'
        tauto
      · rw [Finset.disjoint_left]
        intro u hu hu'
        exact (mem_compl.1 hu') (mem_union_right _ hu)
    rw [oddCount_eq, ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, sum_congr rfl h2]
    omega
  obtain ⟨H, _, hHG, hH⟩ := (FFactor.tutte_f_factor G f).2 key
  refine ⟨H, hHG, fun v ↦ ?_⟩
  rw [← hH v, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  unfold nb
  congr

omit [Fintype V] in
/-- The degrees of a cover on a set. -/
theorem sum_coverDeg {x y : V} (hxy : x ≠ y) (A : Finset V) :
    ∑ a ∈ A, coverDeg x y a + (if x ∈ A then 1 else 0) + (if y ∈ A then 1 else 0) = 2 * #A := by
  rw [← sum_ite_mem, ← sum_ite_mem, ← sum_add_distrib, ← sum_add_distrib, mul_comm, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun a _ ↦ ?_
  unfold coverDeg
  by_cases h3 : a = x
  · subst h3
    simp [hxy]
  · by_cases h4 : a = y
    · subst h4
      simp [h3]
    · simp [h3, h4]

/-- The degrees of a spanning tree with the leaves `x`, `y` and `L`, compared with those of a cover. -/
theorem tree_excess {R : SimpleGraph V} (hR : R.IsTree) (hn : 2 ≤ Fintype.card V) {x y : V} (hxy : x ≠ y)
    {L : Finset V} (hxL : x ∉ L) (hyL : y ∉ L)
    (hL : ∀ v, v ∈ insert x (insert y L) ↔ ∃! w, R.Adj v w) :
    (∀ u, nb R u univ + (if u ∈ L then 1 else 0) = coverDeg x y u + (nb R u univ - 2)) ∧
      ∑ u, (nb R u univ - 2) = #L ∧ ∀ u ∈ L, nb R u univ = 1 := by
  obtain ⟨d1, d2, d3⟩ := tree_degrees hR hL hn
  rw [card_insert_of_notMem (by simp [hxy, hxL]), card_insert_of_notMem hyL] at d3
  refine ⟨fun u ↦ ?_, by omega, fun u hu ↦ d1 u (by simp [hu])⟩
  unfold coverDeg
  by_cases hux : u = x
  · have h1 := d1 u (by simp [hux])
    rw [ite_eq_right (hux ▸ hxL), ite_eq_left (Or.inl hux)]
    omega
  by_cases huy : u = y
  · have h1 := d1 u (by simp [huy])
    rw [ite_eq_right (huy ▸ hyL), ite_eq_left (Or.inr huy)]
    omega
  rw [ite_eq_right (by tauto : ¬ (u = x ∨ u = y))]
  by_cases huL : u ∈ L
  · have h1 := d1 u (by simp [huL])
    rw [ite_eq_left huL]
    omega
  · have h1 := d2 u (by simp [hux, huy, huL])
    rw [ite_eq_right huL]
    omega

/-- For `k - 2` vertices `L` other than `x` and `y`: a spanning tree whose leaves are `x`, `y` and `L`, with
the excess `b` of its degrees. -/
theorem LeafConnected.exists_tree {k : ℕ} (h : LeafConnected G k) {x y : V} (hxy : x ≠ y)
    {L : Finset V} (hL : #L + 2 = k) (hxL : x ∉ L) (hyL : y ∉ L) :
    ∃ R ≤ G, ∃ b : V → ℕ, (∀ u, nb R u univ + (if u ∈ L then 1 else 0) = coverDeg x y u + b u) ∧
      ∑ u, b u = #L ∧ ∀ u ∈ L, nb R u univ = 1 := by
  have hX : #(insert x (insert y L)) = k := by
    rw [card_insert_of_notMem (by simp [hxy, hxL]), card_insert_of_notMem hyL]
    omega
  obtain ⟨R, hR, hR1, hR2⟩ := h.2 _ hX
  exact ⟨R, hR, _, tree_excess hR1 (by have := h.1; omega) hxy hxL hyL hR2⟩

/-- **What stands in the way of a cover.** A set `S`, whose vertices have few edges in a cover, and a set
`T`, whose vertices need theirs. "Component" means component of `G - S - T`. -/
structure Obstruction (G : SimpleGraph V) (S T : Finset V) : Prop where
  disjoint : Disjoint S T
  /-- A vertex of `T` has at least two neighbours outside `S`. -/
  two_le : ∀ t ∈ T, 2 ≤ nb G t T + nb G t (S ∪ T)ᶜ
  /-- A vertex of a component has at most one neighbour in `T`. -/
  le_one : ∀ (c : Comp G S T), ∀ u ∈ cs c, nb G u T ≤ 1
  /-- A component has an odd number of edges to `T`, -/
  odd : ∀ c : Comp G S T, Odd (∑ u ∈ cs c, nb G u T)
  /-- and at least three. -/
  three_le : ∀ c : Comp G S T, 3 ≤ ∑ u ∈ cs c, nb G u T
  /-- There are many components. -/
  count : ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) + 2 * #S ≤ 2 * #T + Fintype.card (Comp G S T)

/-- **The structure theorem.** If `G` is `k`-leaf-connected with `k ≥ 3`, and `x` and `y` have no cover, then
there is an obstruction with `k - 1` vertices in `S`, among them `x` and `y`. -/
theorem exists_obstruction {k : ℕ} (hk : 3 ≤ k) (h : LeafConnected G k) (hn : k + 2 ≤ Fintype.card V)
    {x y : V} (hxy : x ≠ y) (hno : ¬ ∃ F ≤ G, ∀ v, nb F v univ = coverDeg x y v) :
    ∃ S T : Finset V, Obstruction G S T ∧ #S + 1 = k ∧ x ∈ S ∧ y ∈ S := by
  classical
  obtain ⟨S, T, hST, hviol⟩ := exists_violator G _ hno
  set D := ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) with hD
  set S' := (S.erase x).erase y with hS'
  have hxS' : x ∉ S' := by simp [hS']
  have hyS' : y ∉ S' := by simp [hS']
  have hS'S : S' ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  -- the identity for every set `L` of `k - 2` vertices
  have base : ∀ L : Finset V, #L + 2 = k → x ∉ L → y ∉ L → ∃ R ≤ G, ∃ b : V → ℕ,
      (∀ u ∈ L, nb R u univ = 1) ∧ ∃ (m : Comp G S T → ℕ) (r : ℕ),
      ∑ s ∈ S, coverDeg x y s + D + 2 * #L =
        ∑ t ∈ T, coverDeg x y t + LeafConnectedness.odd G (coverDeg x y) S T + 2 * (∑ c, m c + r + #(S ∩ L)) ∧
      ∀ c : Comp G S T, ∑ u ∈ cs c, (nb R u S + nb (G \ R) u T) + #(cs c ∩ L) + ∑ u ∈ cs c, b u =
        (if Odd (∑ u ∈ cs c, (coverDeg x y u + nb G u T)) then 1 else 0) + 2 * m c := by
    intro L hL hxL hyL
    obtain ⟨R, hR, b, hb1, hb2, hb3⟩ := h.exists_tree hxy hL hxL hyL
    obtain ⟨m, r, h1, h2⟩ := main_identity hR hST hb1
    rw [hb2, ← two_mul] at h1
    exact ⟨R, hR, b, hb3, m, r, h1, h2⟩
  -- Step 1: `S` contains at most `k - 3` vertices other than `x` and `y`
  have hS'k : #S' + 3 ≤ k := by
    by_contra hcon
    obtain ⟨L, hLS, hL⟩ := exists_subset_card_eq (show k - 2 ≤ #S' by omega)
    obtain ⟨R, -, b, -, m, r, h1, -⟩ := base L (by omega) (fun hx ↦ hxS' (hLS hx))
      (fun hy ↦ hyS' (hLS hy))
    rw [inter_eq_right.2 (hLS.trans hS'S)] at h1
    omega
  have hSS' : #S ≤ #S' + (if x ∈ S then 1 else 0) + (if y ∈ S then 1 else 0) := by
    have e1 : #(S.erase x) + (if x ∈ S then 1 else 0) = #S := by
      split_ifs with hx
      · exact card_erase_add_one hx
      · rw [erase_eq_of_notMem hx, add_zero]
    have e2 : #S' + (if y ∈ S.erase x then 1 else 0) = #(S.erase x) := by
      split_ifs with hy
      · exact card_erase_add_one hy
      · rw [hS', erase_eq_of_notMem hy, add_zero]
    have e3 : (if y ∈ S.erase x then 1 else 0) ≤ if y ∈ S then 1 else 0 := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (mem_of_mem_erase h1) h2
      · exact Nat.zero_le _
      · exact le_rfl
    omega
  have hx1 : (if x ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hy1 : (if y ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hfS := sum_coverDeg hxy S
  have hfT : ∑ t ∈ T, coverDeg x y t ≤ 2 * #T := by
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun t _ ↦ coverDeg_le x y t
  -- the two sides of the criterion have the same parity
  have hΦ : ∑ s ∈ S, coverDeg x y s + D + 2 ≤
      ∑ t ∈ T, coverDeg x y t + LeafConnectedness.odd G (coverDeg x y) S T := by
    have h1 : k - 2 ≤ #((univ.erase x).erase y) := by
      have a := pred_card_le_card_erase (s := univ.erase x) (a := y)
      have b := card_erase_of_mem (mem_univ x)
      rw [card_univ] at b
      omega
    obtain ⟨L, hLS, hL⟩ := exists_subset_card_eq h1
    obtain ⟨R, -, b, -, m, r, h1, -⟩ := base L (by omega) (fun hx ↦ by simpa using hLS hx)
      (fun hy ↦ by simpa using hLS hy)
    omega
  have hDk : #T * (k + 1) ≤ #T * #S + D := by
    rw [hD, ← smul_eq_mul, ← smul_eq_mul, ← sum_const, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun t _ ↦ ?_
    have h1 := h.le_nb hn t
    rw [nb_univ_split G t hST] at h1
    have h2 := nb_le_card G t S
    omega
  have hD2 : #T * 2 ≤ D := by
    have h1 : #T * (#S + 2) ≤ #T * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add] at h1
    omega
  have hqK : LeafConnectedness.odd G (coverDeg x y) S T ≤ Fintype.card (Comp G S T) := by
    rw [← card_univ]
    exact card_le_card (filter_subset _ _)
  -- every component has at least `k + 1 - |S|` edges to `T`
  have he : ∀ c : Comp G S T, k + 1 ≤ #S + ∑ u ∈ cs c, nb G u T := by
    intro c
    have : Nontrivial (Comp G S T) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨c', hc'⟩ := exists_ne c
    obtain ⟨v, hv⟩ := exists_mem_cs c
    obtain ⟨w, hw⟩ := exists_mem_cs c'
    have h4 : k + 1 ≤ #{u ∈ S ∪ T | ∃ a ∈ cs c, G.Adj a u} := by
      refine h.boundary hn hv (fun hwc ↦ hc' (eq_of_mem_cs hw hwc))
        (fun hvN ↦ notMem_of_mem_cs hv (mem_filter.1 hvN).1)
        (fun hwN ↦ notMem_of_mem_cs hw (mem_filter.1 hwN).1) fun a ha b hb hab ↦ ?_
      rw [mem_filter]
      refine ⟨?_, a, ha, hab⟩
      by_contra hbST
      exact hb (mem_cs_of_adj ha hab hbST)
    have h5 : ({u ∈ S ∪ T | ∃ a ∈ cs c, G.Adj a u} : Finset V) ⊆
        S ∪ {t ∈ T | 1 ≤ nb G t (cs c)} := by
      intro u hu
      obtain ⟨hu1, a, ha, hau⟩ := mem_filter.1 hu
      rw [mem_union] at hu1 ⊢
      refine hu1.imp id fun huT ↦ mem_filter.2 ⟨huT, nb_pos.2 ⟨a, ha, hau.symm⟩⟩
    have h6 := (card_le_card h5).trans (card_union_le _ _)
    have h7 : #{t ∈ T | 1 ≤ nb G t (cs c)} ≤ ∑ t ∈ T, nb G t (cs c) := by
      rw [card_filter]
      refine sum_le_sum fun t _ ↦ ?_
      split_ifs <;> omega
    rw [sum_nb_comm G T (cs c)] at h7
    omega
  have hE : ∑ c : Comp G S T, ∑ u ∈ cs c, nb G u T ≤ D := by
    rw [sum_cs, ← sum_nb_comm, hD]
    exact sum_le_sum fun t _ ↦ Nat.le_add_left _ _
  have hEk : Fintype.card (Comp G S T) * (k + 1) ≤ Fintype.card (Comp G S T) * #S + D := by
    refine le_trans ?_ (Nat.add_le_add_left hE _)
    rw [← card_univ, ← smul_eq_mul, ← smul_eq_mul, ← sum_const, ← sum_const, ← sum_add_distrib]
    exact sum_le_sum fun c _ ↦ he c
  -- Step 2: `S` has `k - 1` elements, among them `x` and `y`
  have hSk : #S + 1 = k := by
    by_contra hcon
    have h1 : #T * (#S + 3) ≤ #T * (k + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : Fintype.card (Comp G S T) * (#S + 3) ≤ Fintype.card (Comp G S T) * (k + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [mul_add] at h1 h2
    omega
  have hxS : x ∈ S := by
    by_contra hx
    rw [ite_eq_right hx] at hSS'
    omega
  have hyS : y ∈ S := by
    by_contra hy
    rw [ite_eq_right hy] at hSS'
    omega
  have hne : ∀ u, u ∉ S → u ≠ x ∧ u ≠ y :=
    fun u hu ↦ ⟨fun e ↦ hu (e ▸ hxS), fun e ↦ hu (e ▸ hyS)⟩
  have hfT2 : ∑ t ∈ T, coverDeg x y t = 2 * #T := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun t ht ↦ ?_
    have := hne t (Finset.disjoint_right.1 hST ht)
    exact coverDeg_of_ne this.1 this.2
  have hcS : ∀ (c : Comp G S T), ∀ u ∈ cs c, u ∉ S :=
    fun c u hu huS ↦ notMem_of_mem_cs hu (mem_union_left _ huS)
  -- Step 4: a vertex `v` of a component can be a leaf, together with `S`; then all edges between its
  -- component and `T` belong to the tree
  have hv1 : ∀ (c : Comp G S T), ∀ v ∈ cs c,
      Odd (∑ u ∈ cs c, (coverDeg x y u + nb G u T)) ∧ nb G v T ≤ 1 := by
    intro c v hv
    have hvS := hcS c v hv
    have hvS' : v ∉ S' := fun hv' ↦ hvS (hS'S hv')
    obtain ⟨R, hR, b, hb, m, r, h1, h2⟩ := base (insert v S')
      (by rw [card_insert_of_notMem hvS']; omega)
      (by simp only [mem_insert, not_or]; exact ⟨(hne v hvS).1.symm, hxS'⟩)
      (by simp only [mem_insert, not_or]; exact ⟨(hne v hvS).2.symm, hyS'⟩)
    rw [inter_insert_of_notMem hvS, inter_eq_right.2 hS'S, card_insert_of_notMem hvS'] at h1
    have h3 : ∑ c, m c = 0 := by omega
    have h4 := h2 c
    rw [sum_eq_zero_iff.1 h3 c (mem_univ c)] at h4
    have h5 : 1 ≤ #(cs c ∩ insert v S') := card_pos.2 ⟨v, by simp [hv]⟩
    have h6 : ∑ u ∈ cs c, (nb R u S + nb (G \ R) u T) = 0 := by split_ifs at h4 <;> omega
    constructor
    · by_contra hno
      rw [ite_eq_right hno] at h4
      omega
    · have h7 := sum_eq_zero_iff.1 h6 v hv
      have h8 := nb_univ_of_mem_cs hR hST hv
      rw [hb v (mem_insert_self _ _)] at h8
      rw [nb_sdiff hR]
      omega
  have hf2 : ∀ c : Comp G S T, ∑ u ∈ cs c, coverDeg x y u = 2 * #(cs c) := by
    intro c
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun u hu ↦ coverDeg_of_ne (hne u (hcS c u hu)).1 (hne u (hcS c u hu)).2
  have hqK' : LeafConnectedness.odd G (coverDeg x y) S T = Fintype.card (Comp G S T) := by
    unfold LeafConnectedness.odd
    rw [filter_true_of_mem, card_univ]
    intro c _
    obtain ⟨v, hv⟩ := exists_mem_cs c
    exact (hv1 c v hv).1
  -- Step 3: every component has an odd number of edges to `T`, at least three
  have hodd : ∀ c : Comp G S T, Odd (∑ u ∈ cs c, nb G u T) := by
    intro c
    obtain ⟨v, hv⟩ := exists_mem_cs c
    have h1 := (hv1 c v hv).1
    rw [sum_add_distrib, hf2, Nat.odd_iff] at h1
    rw [Nat.odd_iff]
    omega
  refine ⟨S, T, ⟨hST, fun t ht ↦ ?_, fun c u hu ↦ (hv1 c u hu).2, hodd, fun c ↦ ?_, ?_⟩, hSk, hxS, hyS⟩
  · have h1 := h.le_nb hn t
    rw [nb_univ_split G t hST] at h1
    have h2 := nb_le_card G t S
    omega
  · have h1 := hodd c
    rw [Nat.odd_iff] at h1
    have h4 := he c
    omega
  · rw [ite_eq_left hxS, ite_eq_left hyS] at hfS
    omega

namespace Obstruction

variable {S T : Finset V}

/-- Every component has at least three vertices. -/
theorem three_le_card (h : Obstruction G S T) (c : Comp G S T) : 3 ≤ #(cs c) := by
  refine (h.three_le c).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun u hu ↦ h.le_one c u hu

theorem mul_two_le (h : Obstruction G S T) : #T * 2 ≤ ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) := by
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum h.two_le

theorem sum_edges_le : ∑ c : Comp G S T, ∑ u ∈ cs c, nb G u T ≤
    ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) := by
  rw [sum_cs, ← sum_nb_comm]
  exact sum_le_sum fun t _ ↦ Nat.le_add_left _ _

theorem card_mul_three_le (h : Obstruction G S T) :
    Fintype.card (Comp G S T) * 3 ≤ ∑ c : Comp G S T, ∑ u ∈ cs c, nb G u T := by
  rw [← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun c _ ↦ h.three_le c

theorem sum_card_cs : ∑ c : Comp G S T, #(cs c) = #(S ∪ T)ᶜ := by
  simp only [card_eq_sum_ones]
  exact sum_cs fun _ ↦ 1

theorem card_mul_three_le' (h : Obstruction G S T) :
    Fintype.card (Comp G S T) * 3 ≤ #(S ∪ T)ᶜ := by
  rw [← sum_card_cs (G := G), ← card_univ, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun c _ ↦ h.three_le_card c

theorem card_add (h : Obstruction G S T) : #S + #T + #(S ∪ T)ᶜ = Fintype.card V := by
  rw [← card_union_of_disjoint h.disjoint, card_add_card_compl]

/-- **The size of an obstruction.** -/
theorem ten_mul_le (h : Obstruction G S T) : 10 * #S ≤ Fintype.card V := by
  have h1 := h.mul_two_le
  have h2 := sum_edges_le (G := G) (S := S) (T := T)
  have h3 := h.card_mul_three_le
  have h4 := h.card_mul_three_le'
  have h5 := h.card_add
  have h6 := h.count
  omega

/-- **An obstruction of the smallest size.** There are `3 * #S` vertices in `T`, no two of them adjacent, each
with exactly two neighbours outside `S`. The components have three vertices each, each with exactly one
neighbour in `T`. -/
theorem of_card_eq (h : Obstruction G S T) (hV : Fintype.card V = 10 * #S) :
    #T = 3 * #S ∧ (∀ t ∈ T, nb G t T = 0 ∧ nb G t (S ∪ T)ᶜ = 2) ∧
      ∀ c : Comp G S T, #(cs c) = 3 ∧ ∀ u ∈ cs c, nb G u T = 1 := by
  have h1 := h.mul_two_le
  have h2 := sum_edges_le (G := G) (S := S) (T := T)
  have h3 := h.card_mul_three_le
  have h4 := h.card_mul_three_le'
  have h5 := h.card_add
  have h6 := h.count
  refine ⟨by omega, ?_, ?_⟩
  · have h7 : ∑ t ∈ T, 2 = ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) := by
      rw [sum_const, smul_eq_mul]
      omega
    have h8 := (sum_eq_sum_iff_of_le h.two_le).1 h7
    have h9 : ∑ t ∈ T, nb G t (S ∪ T)ᶜ = ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) := by
      have h10 : ∑ c : Comp G S T, ∑ u ∈ cs c, nb G u T = ∑ t ∈ T, nb G t (S ∪ T)ᶜ := by
        rw [sum_cs, ← sum_nb_comm]
      omega
    have h10 := (sum_eq_sum_iff_of_le fun t _ ↦ Nat.le_add_left _ _).1 h9
    intro t ht
    have h11 := h8 t ht
    have h12 := h10 t ht
    omega
  · have h7 : ∑ c : Comp G S T, 3 = ∑ c : Comp G S T, #(cs c) := by
      rw [sum_card_cs, sum_const, smul_eq_mul, card_univ]
      omega
    have h8 := (sum_eq_sum_iff_of_le fun c _ ↦ h.three_le_card c).1 h7
    intro c
    have h9 := (h8 c (mem_univ c)).symm
    refine ⟨h9, ?_⟩
    have h10 : ∑ u ∈ cs c, nb G u T = ∑ u ∈ cs c, 1 := by
      rw [← card_eq_sum_ones]
      have h11 := h.three_le c
      have h12 : ∑ u ∈ cs c, nb G u T ≤ ∑ u ∈ cs c, 1 := sum_le_sum (h.le_one c)
      rw [← card_eq_sum_ones] at h12
      omega
    exact (sum_eq_sum_iff_of_le (h.le_one c)).1 h10

theorem sum_eq {x y : V} (_ : Obstruction G S T) (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    ∑ s ∈ S, coverDeg x y s = 2 * #S - 2 := by
  have h2 := sum_coverDeg hxy S
  rw [ite_eq_left hx, ite_eq_left hy] at h2
  omega

omit [Fintype V] in
theorem coverDeg_eq_two {x y : V} (hx : x ∈ S) (hy : y ∈ S) {u : V} (hu : u ∉ S) : coverDeg x y u = 2 :=
  coverDeg_of_ne (fun e ↦ hu (e ▸ hx)) (fun e ↦ hu (e ▸ hy))

theorem sum_eq_two {x y : V} (h : Obstruction G S T) (hx : x ∈ S) (hy : y ∈ S) :
    ∑ t ∈ T, coverDeg x y t = 2 * #T := by
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_congr rfl fun t ht ↦ coverDeg_eq_two hx hy (Finset.disjoint_right.1 h.disjoint ht)

theorem odd_eq {x y : V} (h : Obstruction G S T) (hx : x ∈ S) (hy : y ∈ S) :
    LeafConnectedness.odd G (coverDeg x y) S T = Fintype.card (Comp G S T) := by
  unfold LeafConnectedness.odd
  rw [filter_true_of_mem, card_univ]
  intro c _
  have h5 : ∑ u ∈ cs c, coverDeg x y u = 2 * #(cs c) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun u hu ↦ coverDeg_eq_two hx hy fun hu' ↦ notMem_of_mem_cs hu (mem_union_left _ hu')
  have h6 := h.odd c
  rw [Nat.odd_iff] at h6
  rw [sum_add_distrib, h5, Nat.odd_iff]
  omega

/-- The counting argument against covers and trees: no spanning subgraph `R` has the degrees of a cover
between `x ∈ S` and `y ∈ S`, except that the vertices of `L ⊆ S` have one edge less and that there are at most
`#L` edge ends too many elsewhere. -/
theorem no_subgraph (h : Obstruction G S T) {x y : V} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S)
    {R : SimpleGraph V} (hR : R ≤ G) {b : V → ℕ} {L : Finset V} (hLS : L ⊆ S)
    (hb : ∀ u, nb R u univ + (if u ∈ L then 1 else 0) = coverDeg x y u + b u) (hbL : ∑ u, b u ≤ #L) :
    False := by
  obtain ⟨m, r, h1, -⟩ := main_identity hR h.disjoint hb
  rw [h.sum_eq hxy hx hy, h.sum_eq_two hx hy, h.odd_eq hx hy, inter_eq_right.2 hLS] at h1
  have h5 := h.count
  have h6 : 0 < #S := card_pos.2 ⟨x, hx⟩
  omega

/-- Two vertices of `S` have no cover. -/
theorem no_cover (h : Obstruction G S T) {x y : V} (hxy : x ≠ y) (hx : x ∈ S) (hy : y ∈ S) :
    ¬ ∃ F ≤ G, ∀ v, nb F v univ = coverDeg x y v := by
  rintro ⟨F, hF, hdeg⟩
  exact h.no_subgraph hxy hx hy hF (b := 0) (L := ∅) (empty_subset _)
    (fun u ↦ by simpa using hdeg u) (by simp)

/-- **Every spanning tree has a leaf outside `S`.** -/
theorem exists_leaf (h : Obstruction G S T) (hn : 2 ≤ Fintype.card V) {R : SimpleGraph V} (hR : R ≤ G)
    (hR1 : R.IsTree) : ∃ u, u ∉ S ∧ ∃! w, R.Adj u w := by
  classical
  by_contra hno
  push Not at hno
  set X : Finset V := {v | ∃! w, R.Adj v w} with hX
  have hX1 : ∀ v, v ∈ X ↔ ∃! w, R.Adj v w := fun v ↦ by simp [hX]
  have hXS : ∀ v ∈ X, v ∈ S := by
    intro v hv
    by_contra hvS
    exact hno v hvS ((hX1 v).1 hv)
  obtain ⟨-, -, h1⟩ := tree_degrees hR1 hX1 hn
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < #X by omega)
  have hL : insert x (insert y ((X.erase x).erase y)) = X := by
    rw [insert_erase (mem_erase.2 ⟨hxy.symm, hy⟩), insert_erase hx]
  obtain ⟨h2, h3, -⟩ := tree_excess hR1 hn hxy (L := (X.erase x).erase y) (by simp) (by simp)
    (fun v ↦ by rw [hL]; exact hX1 v)
  exact h.no_subgraph hxy (hXS x hx) (hXS y hy) hR
    (((erase_subset _ _).trans (erase_subset _ _)).trans hXS) h2 h3.le

/-- A graph with an obstruction is not `l`-leaf-connected for any `l ≤ #S`. -/
theorem not_leafConnected (h : Obstruction G S T) (hn : 2 ≤ Fintype.card V) {l : ℕ} (hl : l ≤ #S) :
    ¬ LeafConnected G l := by
  intro h1
  obtain ⟨X, hXS, hX⟩ := exists_subset_card_eq hl
  obtain ⟨R, hR, hR1, hR2⟩ := h1.2 X hX
  obtain ⟨u, hu, hu'⟩ := h.exists_leaf hn hR hR1
  exact hu (hXS ((hR2 u).2 hu'))

end Obstruction

/-- **The bound in terms of degrees.** -/
theorem ten_mul_le_card {k : ℕ} (hk : 3 ≤ k) (h : LeafConnected G k) (hn : k + 2 ≤ Fintype.card V)
    {x y : V} (hxy : x ≠ y) (hno : ¬ ∃ F ≤ G, ∀ v, nb F v univ = coverDeg x y v) :
    10 * (k - 1) ≤ Fintype.card V := by
  obtain ⟨S, T, hST, hS, -⟩ := exists_obstruction hk h hn hxy hno
  have := hST.ten_mul_le
  omega

end LeafConnectedness
