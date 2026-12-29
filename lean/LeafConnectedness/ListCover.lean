module

public import LeafConnectedness.Cover

/-!
# Covers given by lists
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} {H : SimpleGraph V} {x y : V}

/-- A path and cycles, given as lists that together contain every vertex once, form a cover. -/
theorem exists_isCover_of_lists (P : List V) (Cs : List (List V)) (hP2 : 2 ≤ P.length)
    (hC3 : ∀ C ∈ Cs, 3 ≤ C.length) (hnd : (P ++ Cs.flatten).Nodup) (hall : ∀ v, v ∈ P ++ Cs.flatten)
    (hx : P[0]? = some x) (hy : P[P.length - 1]? = some y) (hPc : P.IsChain H.Adj)
    (hCc : ∀ C ∈ Cs, C.IsChain H.Adj ∧ ∀ u w, C[C.length - 1]? = some u → C[0]? = some w → H.Adj u w) :
    ∃ τ φ, τ.k = Cs.length ∧ τ.a + 2 = P.length ∧ IsCover H x y τ φ := by
  have hlen : ∀ i (hi : i < Cs.length), 3 ≤ Cs[i].length := fun i hi ↦ hC3 _ (List.getElem_mem hi)
  let τ : Shape := ⟨P.length - 2, Cs.length, fun i ↦ Cs[i.val].length - 3⟩
  let ψ : τ.Pos → V := Sum.elim
    (fun i ↦ P[i.val]'(by have h1 : i.val < P.length - 2 + 2 := i.2; omega))
    (fun q ↦ (Cs[q.1.val]'q.1.2)[q.2.val]'(by
      have h1 : q.2.val < (Cs[q.1.val]'q.1.2).length - 3 + 3 := q.2.2
      have h2 := hlen q.1.val q.1.2
      omega))
  rw [List.nodup_append] at hnd
  obtain ⟨hnd1, hnd2, hdis⟩ := hnd
  rw [List.nodup_flatten] at hnd2
  obtain ⟨hnd2, hpair⟩ := hnd2
  have hψ : ψ.Bijective := by
    constructor
    · rintro (i | ⟨i, j⟩) (i' | ⟨i', j'⟩) h1
      · have h2 := (List.Nodup.getElem_inj_iff hnd1).1 h1
        rw [Fin.ext h2]
      · exact absurd h1 (hdis _ (List.getElem_mem _) _
          (List.mem_flatten.2 ⟨_, List.getElem_mem i'.2, List.getElem_mem _⟩))
      · exact absurd h1.symm (hdis _ (List.getElem_mem _) _
          (List.mem_flatten.2 ⟨_, List.getElem_mem i.2, List.getElem_mem _⟩))
      · have h2 : i = i' := by
          by_contra hne
          have h3 : i.val ≠ i'.val := fun h ↦ hne (Fin.ext h)
          rw [List.pairwise_iff_getElem] at hpair
          have hi : i.val < Cs.length := i.2
          have hi' : i'.val < Cs.length := i'.2
          have h4 : (Cs[i.val]'hi)[j.val]'(by
              have h1 : j.val < (Cs[i.val]'hi).length - 3 + 3 := j.2
              have h2 := hlen i.val hi
              omega) = (Cs[i'.val]'hi')[j'.val]'(by
              have h1 : j'.val < (Cs[i'.val]'hi').length - 3 + 3 := j'.2
              have h2 := hlen i'.val hi'
              omega) := h1
          rcases Nat.lt_or_gt_of_ne h3 with h5 | h5
          · exact hpair _ _ hi hi' h5 (List.getElem_mem _) (by rw [h4]; exact List.getElem_mem _)
          · exact hpair _ _ hi' hi h5 (List.getElem_mem _) (by rw [← h4]; exact List.getElem_mem _)
        subst h2
        have h3 := (List.Nodup.getElem_inj_iff (hnd2 _ (List.getElem_mem i.2))).1 h1
        have h4 : j = j' := Fin.ext h3
        rw [h4]
    · intro v
      rcases List.mem_append.1 (hall v) with h1 | h1
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h1
        exact ⟨.inl ⟨i, by change i < P.length - 2 + 2; omega⟩, rfl⟩
      · obtain ⟨C, hC, hv⟩ := List.mem_flatten.1 h1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hC
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        refine ⟨.inr ⟨⟨i, hi⟩, ⟨j, ?_⟩⟩, rfl⟩
        change j < Cs[i].length - 3 + 3
        have := hlen i hi
        omega
  refine ⟨τ, Equiv.ofBijective ψ hψ, rfl, ?_, ?_, ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · change P.length - 2 + 2 = P.length
    omega
  · change P[0] = x
    rw [List.getElem?_eq_getElem (by omega)] at hx
    exact Option.some.inj hx
  · rw [List.getElem?_eq_getElem (by omega)] at hy
    rw [← Option.some.inj hy]
    change P[(Fin.last (τ.a + 1)).val]'_ = _
    congr 1
    change P.length - 2 + 1 = P.length - 1
    omega
  · have h1 : i.val < P.length - 2 + 1 := i.2
    exact List.isChain_iff_getElem.1 hPc i.val (by omega)
  · have hi : i.val < Cs.length := i.2
    have h1 : j.val < Cs[i.val].length - 3 + 3 := j.2
    have h2 := hlen i.val hi
    obtain ⟨h3, h4⟩ := hCc _ (List.getElem_mem hi)
    change H.Adj ((Cs[i.val])[j.val]'(by omega)) ((Cs[i.val])[(j + 1).val]'_)
    by_cases h5 : j.val + 1 < Cs[i.val].length
    · have h6 : (j + 1).val = j.val + 1 := by
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt]
        change j.val + 1 < Cs[i.val].length - 3 + 3
        omega
      simp only [h6]
      exact List.isChain_iff_getElem.1 h3 j.val h5
    · have h6 : (j + 1).val = 0 := by
        have h7 : j.val + 1 = τ.c i + 3 := by
          change j.val + 1 = Cs[i.val].length - 3 + 3
          omega
        rw [Fin.val_add, Fin.val_one, h7, Nat.mod_self]
      simp only [h6]
      refine h4 _ _ ?_ (List.getElem?_eq_getElem _)
      rw [List.getElem?_eq_getElem (by omega)]
      congr 2
      omega

end LeafConnectedness
