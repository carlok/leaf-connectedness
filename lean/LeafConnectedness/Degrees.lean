module

public import LeafConnectedness.General

/-!
# More than two leaves

A spanning tree with leaf set `L` has `n - 1` edges, degree 1 at the vertices of `L`, and degree at least 2 at
all others. In a `k`-leaf-connected graph with fewer than `10 * (k - 1)` vertices there is a spanning subgraph with
these three properties for every `L` with `2 ≤ #L < k` (`LeafConnected.exists_leaf_degrees`). So below this order,
counting degrees is never the reason why a tree with a given leaf set is missing.

The proof starts from a cover for two vertices of `L`. For each further vertex `z` of `L` it removes edges at `z`
until one is left; if the other end of a removed edge then has too few edges, it gets a new one.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} [Fintype V] [DecidableEq V] {G F : SimpleGraph V} {k : ℕ}

/-- Remove the edge `uz`, or replace it by the edge `uw`. -/
theorem exists_replace (hF : F ≤ G) {u z : V} (huz : F.Adj u z) :
    (∃ F' ≤ G, (∀ v, v ≠ u → v ≠ z → nb F' v univ = nb F v univ) ∧ nb F' u univ + 1 = nb F u univ ∧
      nb F' z univ + 1 = nb F z univ) ∧
    ∀ w, G.Adj u w → ¬ F.Adj u w → w ≠ z → ∃ F' ≤ G,
      (∀ v, v ≠ w → v ≠ z → nb F' v univ = nb F v univ) ∧ nb F' w univ = nb F w univ + 1 ∧
        nb F' z univ + 1 = nb F z univ := by
  classical
  let F₀ : SimpleGraph V :=
    { Adj := fun a b ↦ F.Adj a b ∧ ¬ (a = u ∧ b = z) ∧ ¬ (a = z ∧ b = u)
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2.2 ⟨h'.2, h'.1⟩, fun h' ↦ h.2.1 ⟨h'.2, h'.1⟩⟩⟩
      loopless := ⟨fun _ h ↦ F.loopless.irrefl _ h.1⟩ }
  have hne : u ≠ z := huz.ne
  have h0 : ∀ v, v ≠ u → v ≠ z → nb F₀ v univ = nb F v univ := by
    intro v hv hv'
    rw [nb_def, nb_def]
    congr 1
    ext b
    simp [F₀, hv, hv']
  have hu : nb F₀ u univ + 1 = nb F u univ := by
    have h1 : ({b | F₀.Adj u b} : Finset V) = ({b | F.Adj u b} : Finset V).erase z := by
      ext b
      simp only [F₀, mem_filter, mem_univ, true_and, mem_erase, hne, false_and, not_false_iff, and_true]
      tauto
    rw [nb_def, nb_def, h1, card_erase_add_one (by simpa using huz)]
  have hz : nb F₀ z univ + 1 = nb F z univ := by
    have h1 : ({b | F₀.Adj z b} : Finset V) = ({b | F.Adj z b} : Finset V).erase u := by
      ext b
      simp only [F₀, mem_filter, mem_univ, true_and, mem_erase, hne.symm, false_and, not_false_iff]
      tauto
    rw [nb_def, nb_def, h1, card_erase_add_one (by simpa using huz.symm)]
  refine ⟨⟨F₀, fun a b h ↦ hF h.1, h0, hu, hz⟩, fun w hw hw' hwz ↦ ?_⟩
  let F₁ : SimpleGraph V :=
    { Adj := fun a b ↦ F₀.Adj a b ∨ (a = u ∧ b = w) ∨ (a = w ∧ b = u)
      symm := ⟨fun _ _ h ↦ h.imp (fun h ↦ h.symm) fun h ↦ h.symm.imp And.symm And.symm⟩
      loopless := ⟨fun a h ↦ by
        rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact F₀.loopless.irrefl _ h
        · exact hw.ne (h1.symm.trans h2)
        · exact hw.ne (h2.symm.trans h1)⟩ }
  have hwu : w ≠ u := hw.ne'
  have h1 : ∀ v, v ≠ u → v ≠ w → nb F₁ v univ = nb F₀ v univ := by
    intro v hv hv'
    rw [nb_def, nb_def]
    congr 1
    ext b
    simp [F₁, hv, hv']
  refine ⟨F₁, ?_, fun v hv hv' ↦ ?_, ?_, ?_⟩
  · rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hF h.1
    · exact hw
    · exact hw.symm
  · by_cases hvu : v = u
    · subst hvu
      rw [← hu]
      have h2 : ({b | F₁.Adj v b} : Finset V) = insert w ({b | F₀.Adj v b} : Finset V) := by
        ext b
        simp only [F₁, mem_filter, mem_univ, true_and, mem_insert, hwu.symm, false_and, or_false]
        tauto
      rw [nb_def, nb_def, h2, card_insert_of_notMem]
      simpa [F₀] using fun h ↦ absurd h hw'
    · rw [h1 v hvu hv, h0 v hvu hv']
  · rw [← h0 w hwu hwz]
    have h2 : ({b | F₁.Adj w b} : Finset V) = insert u ({b | F₀.Adj w b} : Finset V) := by
      ext b
      simp only [F₁, mem_filter, mem_univ, true_and, mem_insert, hwu, false_and, false_or]
      tauto
    rw [nb_def, nb_def, h2, card_insert_of_notMem]
    simpa [F₀] using fun h ↦ absurd h.symm hw'
  · rw [h1 z hne.symm hwz.symm, hz]

/-- The degrees of a spanning tree with leaf set `L`: at most `n - 1` edges, degree 1 on `L`, and at least 2
elsewhere. -/
def HasLeafDegrees (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∃ F ≤ G, F.edgeSet.ncard + 1 ≤ Fintype.card V ∧ (∀ v ∈ L, nb F v univ = 1) ∧ ∀ v, v ∉ L → 2 ≤ nb F v univ

/-- One more leaf. -/
theorem HasLeafDegrees.insert (hdeg : ∀ v, k + 1 ≤ nb G v univ) {L : Finset V} (h : HasLeafDegrees G L)
    {z : V} (hz : z ∉ L) (hL : #L + 2 ≤ k) : HasLeafDegrees G (insert z L) := by
  classical
  obtain ⟨F, hF, h1, h2, h3⟩ := h
  -- remove edges at `z` one by one
  have key : ∀ j, ∀ F ≤ G, ∑ v, nb F v univ + 2 ≤ 2 * Fintype.card V → nb F z univ = j + 1 →
      (∀ v ∈ L, nb F v univ = 1) → (∀ v, v ∉ L → v ≠ z → 2 ≤ nb F v univ) →
      ∃ F' ≤ G, ∑ v, nb F' v univ + 2 ≤ 2 * Fintype.card V ∧ nb F' z univ = 1 ∧
        (∀ v ∈ L, nb F' v univ = 1) ∧ ∀ v, v ∉ L → v ≠ z → 2 ≤ nb F' v univ := by
    intro j
    induction j with
    | zero => exact fun F hF h1 h2 h3 h4 ↦ ⟨F, hF, h1, h2, h3, h4⟩
    | succ j ih =>
      intro F hF h1 h2 h3 h4
      obtain ⟨u, -, hzu⟩ := nb_pos.1 (show 0 < nb F z univ by omega)
      have huz : u ≠ z := hzu.ne'
      obtain ⟨⟨F₀, hF₀, a1, a2, a3⟩, hrep⟩ := exists_replace hF hzu.symm
      by_cases hu : u ∉ L ∧ 3 ≤ nb F u univ
      · -- `u` has enough edges left
        refine ih F₀ hF₀ ?_ (by omega) (fun v hv ↦ ?_) fun v hv hvz ↦ ?_
        · refine le_trans (Nat.add_le_add_right (sum_le_sum fun v _ ↦ ?_) 2) h1
          by_cases hvu : v = u
          · rw [hvu]
            omega
          · by_cases hvz : v = z
            · rw [hvz]
              omega
            · exact (a1 v hvu hvz).le
        · rw [a1 v (fun e ↦ hu.1 (e ▸ hv)) fun e ↦ hz (e ▸ hv)]
          exact h3 v hv
        · by_cases hvu : v = u
          · rw [hvu]
            omega
          · rw [a1 v hvu hvz]
            exact h4 v hv hvz
      · -- `u` gets a new neighbour outside `L`
        have hu2 : nb F u univ ≤ 2 := by
          by_contra hcon
          have : u ∈ L := by
            by_contra huL
            exact hu ⟨huL, by omega⟩
          have := h3 u this
          omega
        obtain ⟨w, hw⟩ : ∃ w, G.Adj u w ∧ ¬ F.Adj u w ∧ w ∉ L ∧ w ≠ z := by
          by_contra hno
          push Not at hno
          have h5 : ({w | G.Adj u w} : Finset V) ⊆ L ∪ ({w | F.Adj u w} : Finset V) := by
            intro w hw
            have hw' : G.Adj u w := (mem_filter.1 hw).2
            by_contra hwc
            simp only [mem_union, mem_filter, mem_univ, true_and, not_or] at hwc
            have h6 := hno w hw' hwc.2 hwc.1
            exact hwc.2 (h6 ▸ hzu.symm)
          have h6 := (card_le_card h5).trans (card_union_le _ _)
          rw [← nb_def, ← nb_def] at h6
          have := hdeg u
          omega
        obtain ⟨F', hF', b1, b2, b3⟩ := hrep w hw.1 hw.2.1 hw.2.2.2
        refine ih F' hF' ?_ (by omega) (fun v hv ↦ ?_) fun v hv hvz ↦ ?_
        · -- the number of edges stays the same
          have h5 : ∀ (f : V → ℕ), ∑ v, f v = f w + (f z + ∑ v ∈ (univ.erase w).erase z, f v) := by
            intro f
            rw [add_sum_erase _ _ (mem_erase.2 ⟨hw.2.2.2.symm, mem_univ z⟩), add_sum_erase _ _ (mem_univ w)]
          rw [h5] at h1 ⊢
          have h6 : ∑ v ∈ (univ.erase w).erase z, nb F' v univ = ∑ v ∈ (univ.erase w).erase z, nb F v univ :=
            sum_congr rfl fun v hv ↦ by
              simp only [mem_erase, mem_univ, and_true] at hv
              exact b1 v hv.2 hv.1
          rw [h6]
          omega
        · rw [b1 v (fun e ↦ hw.2.2.1 (e ▸ hv)) fun e ↦ hz (e ▸ hv)]
          exact h3 v hv
        · by_cases hvw : v = w
          · rw [hvw, b2]
            have := h4 w hw.2.2.1 hw.2.2.2
            omega
          · rw [b1 v hvw hvz]
            exact h4 v hv hvz
  have h4 := h3 z hz
  obtain ⟨F', hF', c1, c2, c3, c4⟩ := key (nb F z univ - 1) F hF (by rw [sum_nb_univ]; omega) (by omega) h2
    fun v hv _ ↦ h3 v hv
  refine ⟨F', hF', ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · rw [sum_nb_univ] at c1
    omega
  · rcases mem_insert.1 hv with rfl | hv
    · exact c2
    · exact c3 v hv
  · rw [mem_insert, not_or] at hv
    exact c4 v hv.2 hv.1

/-- **Leaf sets of any size.** Let `k ≥ 3`, let `G` be `k`-leaf-connected with at least `k + 2` and fewer than
`10 * (k - 1)` vertices, and let `2 ≤ #L < k`. Then `G` has a spanning subgraph with at most `n - 1` edges, with
degree 1 at the vertices of `L` and degree at least 2 at all others. (With `k + 1` vertices, `G` is complete.) -/
theorem LeafConnected.exists_leaf_degrees (hk : 3 ≤ k) (h : LeafConnected G k)
    (hn : k + 2 ≤ Fintype.card V) (hn' : Fintype.card V < 10 * (k - 1)) {L : Finset V} (h2 : 2 ≤ #L)
    (hL : #L < k) : HasLeafDegrees G L := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h2
  have key : ∀ M : Finset V, x ∉ M → y ∉ M → #M + 2 < k → HasLeafDegrees G (insert x (insert y ∅) ∪ M) := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      intro _ _ _
      obtain ⟨F, hF, hdeg⟩ := (hasCover_iff hxy).1 (h.hasCover hk hn' hxy)
      refine ⟨F, hF, ?_, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
      · have h3 := sum_coverDeg hxy (univ : Finset V)
        rw [ite_eq_left (mem_univ x), ite_eq_left (mem_univ y), card_univ,
          ← sum_congr rfl fun v _ ↦ hdeg v, sum_nb_univ] at h3
        omega
      · rw [hdeg]
        simp only [insert_empty_eq, union_empty, mem_insert, mem_singleton] at hv
        simp [coverDeg, hv]
      · rw [hdeg]
        simp only [insert_empty_eq, union_empty, mem_insert, mem_singleton, not_or] at hv
        rw [coverDeg_of_ne hv.1 hv.2]
    | insert z M hz ih =>
      intro hxM hyM hM
      rw [mem_insert, not_or] at hxM hyM
      rw [card_insert_of_notMem hz] at hM
      rw [union_insert]
      refine (ih hxM.2 hyM.2 (by omega)).insert (fun v ↦ h.le_nb hn v) ?_ ?_
      · simp only [insert_empty_eq, mem_union, mem_insert, mem_singleton, not_or]
        exact ⟨⟨Ne.symm hxM.1, Ne.symm hyM.1⟩, hz⟩
      · have := card_union_le (insert x (insert y (∅ : Finset V))) M
        have := card_insert_le x (insert y (∅ : Finset V))
        have := card_insert_le y (∅ : Finset V)
        rw [card_empty] at this
        omega
  have h3 : insert x (insert y ∅) ∪ ((L.erase x).erase y) = L := by
    ext v
    simp only [insert_empty_eq, mem_union, mem_insert, mem_singleton, mem_erase]
    constructor
    · rintro ((rfl | rfl) | h)
      · exact hx
      · exact hy
      · exact h.2.2
    · intro hv
      by_cases h1 : v = x
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : v = y
        · exact Or.inl (Or.inr h2)
        · exact Or.inr ⟨h2, h1, hv⟩
  rw [← h3]
  refine key _ (by simp) (by simp) ?_
  rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx]
  omega

/-- The bound cannot be improved: an obstruction `(S, T)` excludes these degrees for every `L ⊆ S` with at least
two elements. -/
theorem Obstruction.not_hasLeafDegrees {S T : Finset V} (h : Obstruction G S T) {L : Finset V} (hL : L ⊆ S)
    (h2 : 2 ≤ #L) : ¬ HasLeafDegrees G L := by
  classical
  rintro ⟨F, hF, h1, h3, h4⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h2
  set M := (L.erase x).erase y with hM
  have hM2 : #M + 2 = #L := by
    rw [hM, card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx]
    omega
  have hML : ∀ v, v ∈ L ↔ v = x ∨ v = y ∨ v ∈ M := by
    intro v
    simp only [hM, mem_erase]
    constructor
    · intro hv
      by_cases h1 : v = x
      · exact Or.inl h1
      · by_cases h2 : v = y
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr ⟨h2, h1, hv⟩)
    · rintro (rfl | rfl | h)
      · exact hx
      · exact hy
      · exact h.2.2
  have h5 : ∀ v, nb F v univ + (if v ∈ M then 1 else 0) = coverDeg x y v + (nb F v univ - 2) := by
    intro v
    by_cases hv : v ∈ L
    · rw [h3 v hv]
      rcases (hML v).1 hv with rfl | rfl | hv'
      · simp [hM, coverDeg]
      · simp [hM, coverDeg]
      · have h6 : v ≠ x ∧ v ≠ y := by
          simp only [hM, mem_erase] at hv'
          exact ⟨hv'.2.1, hv'.1⟩
        rw [ite_eq_left hv', coverDeg_of_ne h6.1 h6.2]
    · have h6 := h4 v hv
      rw [hML, not_or, not_or] at hv
      rw [ite_eq_right hv.2.2, coverDeg_of_ne hv.1 hv.2.1]
      omega
  refine h.no_subgraph hxy (hL hx) (hL hy) hF (((erase_subset _ _).trans (erase_subset _ _)).trans hL) h5 ?_
  have h6 := sum_congr rfl fun v (_ : v ∈ (univ : Finset V)) ↦ h5 v
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem_finset, univ_inter, sum_nb_univ] at h6
  have h7 := sum_coverDeg hxy (univ : Finset V)
  rw [ite_eq_left (mem_univ x), ite_eq_left (mem_univ y), card_univ] at h7
  rw [← hM]
  omega

/-- **The bound is attained for every number of leaves.** For every `k ≥ 3` there is a `k`-leaf-connected graph
with `10 * (k - 1)` vertices in which, for every `l` with `2 ≤ l < k`, some set of `l` vertices does not have
these degrees. -/
theorem exists_graph_without_leaf_degrees (hk : 3 ≤ k) :
    ∃ G : SimpleGraph (Fin (10 * (k - 1))), LeafConnected G k ∧
      ∀ l, 2 ≤ l → l < k → ∃ L : Finset (Fin (10 * (k - 1))), #L = l ∧ ¬ HasLeafDegrees G L := by
  obtain ⟨G, hG, -, x, y, hxy, hno⟩ := exists_graph hk
  obtain ⟨S, T, hST, hS, -⟩ := (hG.not_hasCover_iff hk hxy).1 hno
  refine ⟨G, hG, fun l hl hl' ↦ ?_⟩
  obtain ⟨L, hLS, hL⟩ := exists_subset_card_eq (show l ≤ #S by omega)
  exact ⟨L, hL, hST.not_hasLeafDegrees hLS (by omega)⟩

end LeafConnectedness
