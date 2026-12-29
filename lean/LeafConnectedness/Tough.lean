module

public import LeafConnectedness.Rooted
public import LeafConnectedness.Tree

/-!
# Components after removing a set

In a 3-leaf-connected graph, removing a set `S` of at least four vertices leaves at most `#S - 1` components, and
removing three vertices leaves one (PROOFS.md, 1.2). Here the components are given by a function `f` that is
constant along the edges outside `S`.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem LeafConnected.card_image_le (h : LeafConnected G 3) {S : Finset V} (hS : 3 ≤ #S) {f : V → ℕ}
    (hf : ∀ u v, u ∉ S → v ∉ S → G.Adj u v → f u = f v) :
    #((univ \ S).image f) ≤ 1 ∨ (4 ≤ #S ∧ #((univ \ S).image f) + 1 ≤ #S) := by
  classical
  obtain ⟨X, hXS, hX⟩ := exists_subset_card_eq hS
  obtain ⟨T, hT, hT1, hT2⟩ := h.2 X hX
  have hn := h.1
  obtain ⟨d1, d2, d3⟩ := tree_degrees hT1 hT2 (by omega)
  obtain ⟨r, hr⟩ := card_pos.1 (show 0 < #X by omega)
  obtain ⟨par, rk, hR, hp, -⟩ := exists_rooted hT1 r
  -- the number of children of a vertex
  let ch : V → ℕ := fun s ↦ #{v | v ≠ r ∧ par v = s}
  have hch : ∀ s, ch s + (if s = r then 0 else 1) = nb T s univ := by
    intro s
    rw [nb_def]
    by_cases hs : s = r
    · subst hs
      rw [ite_eq_left rfl, add_zero]
      refine congrArg card (Finset.ext fun v ↦ ?_)
      simp only [mem_filter, mem_univ, true_and]
      exact hp.adj_root.symm
    · rw [ite_eq_right hs]
      have h1 : ({v | T.Adj s v} : Finset V) = insert (par s) ({v | v ≠ r ∧ par v = s} : Finset V) := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        rw [hp s v]
        constructor
        · rintro (⟨-, h1⟩ | h1)
          · exact Or.inl h1.symm
          · exact Or.inr h1
        · rintro (rfl | h1)
          · exact Or.inl ⟨hs, rfl⟩
          · exact Or.inr h1
      rw [h1, card_insert_of_notMem]
      simp only [mem_filter, mem_univ, true_and, not_and]
      intro h2 h3
      have h4 := hR.lt s hs
      have h5 := hR.lt (par s) h2
      rw [h3] at h5
      omega
  -- every group has a vertex whose parent is in `S`
  have h1 : #((univ \ S).image f) ≤ ∑ s ∈ S, ch s := by
    have h2 : ∀ i ∈ (univ \ S).image f, ∃ v, v ∉ S ∧ f v = i ∧ v ≠ r ∧ par v ∈ S := by
      intro i hi
      have hne : ((univ \ S).filter fun v ↦ f v = i).Nonempty := by
        obtain ⟨v, hv, hv'⟩ := mem_image.1 hi
        exact ⟨v, mem_filter.2 ⟨hv, hv'⟩⟩
      obtain ⟨v, hv, hmin⟩ := exists_min_image _ rk hne
      rw [mem_filter, mem_sdiff] at hv
      have hvS := hv.1.2
      have hvr : v ≠ r := fun e ↦ hvS (e ▸ hXS hr)
      refine ⟨v, hvS, hv.2, hvr, ?_⟩
      by_contra hpS
      have h3 := hf v (par v) hvS hpS (hT (hR.adj v hvr))
      have h4 := hmin (par v) (by simp [hpS, ← h3, hv.2])
      have h5 := hR.lt v hvr
      omega
    have : Nonempty V := ⟨r⟩
    choose! g hg using h2
    have h3 : (univ \ S).image f ⊆ (S.biUnion fun s ↦ ({v | v ≠ r ∧ par v = s} : Finset V)).image f := by
      intro i hi
      obtain ⟨-, h4, h5, h6⟩ := hg i hi
      exact mem_image.2 ⟨g i, mem_biUnion.2 ⟨par (g i), h6, by simp [h5]⟩, h4⟩
    exact (card_le_card h3).trans (Finset.card_image_le.trans card_biUnion_le)
  -- count
  have h2 : ∑ s ∈ S, ch s + #S = ∑ s ∈ S, nb T s univ + 1 := by
    have h3 : ∑ s ∈ S, (if s = r then 0 else 1) + 1 = #S := by
      rw [← card_erase_add_one (hXS hr), card_eq_sum_ones, ← sum_erase_add S _ (hXS hr), ite_eq_left rfl,
        add_zero]
      congr 1
      exact sum_congr rfl fun s hs ↦ ite_eq_right (ne_of_mem_erase hs)
    have h4 := sum_congr rfl fun s (_ : s ∈ S) ↦ hch s
    rw [sum_add_distrib] at h4
    omega
  have h3 : ∑ s ∈ S, nb T s univ + #X ≤ 2 * #S + ∑ s ∈ S \ X, (nb T s univ - 2) := by
    rw [← sum_sdiff hXS, sum_congr rfl fun s hs ↦ d1 s hs, sum_const, smul_eq_mul, mul_one]
    have h4 : ∑ s ∈ S \ X, nb T s univ = ∑ s ∈ S \ X, 2 + ∑ s ∈ S \ X, (nb T s univ - 2) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun s hs ↦ ?_
      have := d2 s (mem_sdiff.1 hs).2
      omega
    rw [h4, sum_const, smul_eq_mul, card_sdiff_of_subset hXS]
    omega
  have h4 : ∑ s ∈ S \ X, (nb T s univ - 2) ≤ ∑ s, (nb T s univ - 2) :=
    sum_le_sum_of_subset (subset_univ _)
  by_cases h5 : 4 ≤ #S
  · right
    omega
  · left
    have h6 : S \ X = ∅ := by
      rw [← card_eq_zero, card_sdiff_of_subset hXS]
      omega
    rw [h6, sum_empty] at h3
    omega

end LeafConnectedness
