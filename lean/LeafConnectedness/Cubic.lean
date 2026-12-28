module

public import Mathlib.Combinatorics.Hall.Basic
public import LeafConnectedness.Cone

/-!
# Inflated cubic multigraphs

A cubic multigraph with vertices `ι` and edges `τ` is given by a bijection `e : ι × Fin 3 ≃ τ × Bool`: every
vertex has three ports, every edge has two ends, and `e` says which port belongs to which end. `inflate e`
is the graph obtained by subdividing every edge and replacing every vertex by a triangle; its vertices are
the ports and the edges of the multigraph.

If the multigraph is connected and has no bridge, then every vertex of `inflate e` is a leaf of a spanning
tree with `#τ - #ι + 1` leaves (`leafTree_inflate`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {ι τ : Type*}

/-- The cubic multigraph `e` with its edges subdivided and its vertices replaced by triangles. -/
def inflate (e : ι × Fin 3 ≃ τ × Bool) : SimpleGraph ((ι × Fin 3) ⊕ τ) where
  Adj
    | .inl p, .inl q => p.1 = q.1 ∧ p.2 ≠ q.2
    | .inl p, .inr t => (e p).1 = t
    | .inr t, .inl p => (e p).1 = t
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (p | s) (q | t) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (p | t) h
    · exact h.2 rfl
    · exact h⟩

/-- The multigraph without the edge `t`; parallel edges and loops do not matter here. -/
def withoutEdge (e : ι × Fin 3 ≃ τ × Bool) (t : τ) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ ∃ s, s ≠ t ∧ ∃ x, (e.symm (s, x)).1 = i ∧ (e.symm (s, !x)).1 = j
  symm := ⟨fun _ _ ⟨h, s, hs, x, h1, h2⟩ ↦ ⟨h.symm, s, hs, !x, h2, by rwa [Bool.not_not]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

variable [Fintype ι] [Fintype τ] {e : ι × Fin 3 ≃ τ × Bool}

omit [Fintype τ] in
/-- **A spanning tree and an orientation.** Let `t₀` be an edge, and `x₀` one of its ends, at the vertex `i₀`.
There are a spanning tree with root `i₀`, not containing `t₀`, and an orientation `o` of all edges, such that
the edge `en i` from `i` to its parent has its head at `i`, and such that the edges that do not belong to the
tree have different heads; the head of `t₀` is `x₀`. -/
theorem exists_orientation (hbr : ∀ t, (withoutEdge e t).Connected) (hι : 2 ≤ Fintype.card ι) (t₀ : τ)
    (x₀ : Bool) {i₀ : ι} (hi₀ : (e.symm (t₀, x₀)).1 = i₀) :
    ∃ (R : ι → ℕ) (en : ι → τ) (o : τ → Bool), o t₀ = x₀ ∧ (∀ i, i ≠ i₀ → en i ≠ t₀) ∧
      (∀ i, i ≠ i₀ → (e.symm (en i, o (en i))).1 = i ∧ R (e.symm (en i, !o (en i))).1 < R i) ∧
      ∀ s t, (∀ i, i ≠ i₀ → en i ≠ s) → (∀ i, i ≠ i₀ → en i ≠ t) →
        (e.symm (s, o s)).1 = (e.symm (t, o t)).1 → s = t := by
  classical
  obtain ⟨Q, hQ, hQT⟩ := (hbr t₀).exists_isTree_le
  obtain ⟨par, R, hR, hp, -⟩ := exists_rooted hQT i₀
  have h1 : ∀ i, ∃ s x, i ≠ i₀ → s ≠ t₀ ∧ (e.symm (s, x)).1 = i ∧ (e.symm (s, !x)).1 = par i := by
    intro i
    by_cases hi : i = i₀
    · exact ⟨t₀, x₀, fun h ↦ absurd hi h⟩
    · obtain ⟨-, s, hs, x, h2, h3⟩ := hQ (hR.adj i hi)
      exact ⟨s, x, fun _ ↦ ⟨hs, h2, h3⟩⟩
  choose en xe hen using h1
  have hinj : ∀ i, i ≠ i₀ → ∀ j, j ≠ i₀ → en i = en j → i = j := by
    intro i hi j hj hij
    obtain ⟨-, h2, h3⟩ := hen i hi
    obtain ⟨-, h4, h5⟩ := hen j hj
    by_cases hx : xe i = xe j
    · rw [← h2, ← h4, hij, hx]
    · exfalso
      have hx' : xe j = !xe i := by
        have h6 : ∀ x y : Bool, x ≠ y → y = !x := by decide
        exact h6 _ _ hx
      rw [← hij, hx'] at h4 h5
      rw [Bool.not_not, h2] at h5
      rw [h3] at h4
      have h6 := hR.lt i hi
      have h7 := hR.lt j hj
      rw [h4] at h6
      rw [← h5] at h7
      omega
  -- a tree edge at the root
  obtain ⟨j₀, hj₀, hj₀'⟩ : ∃ j, j ≠ i₀ ∧ par j = i₀ := by
    have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨w, hw⟩ := hQT.connected.preconnected.exists_adj_of_nontrivial i₀
    exact ⟨w, hp.adj_root.1 hw⟩
  -- Hall's theorem: the other edges can be given different heads, none of them `i₀`
  let C := {t : τ // (∀ i, i ≠ i₀ → en i ≠ t) ∧ t ≠ t₀}
  let ends : C → Finset ι := fun t ↦ (univ.image fun x ↦ (e.symm (t.1, x)).1).erase i₀
  obtain ⟨f, hf, hf'⟩ : ∃ f : C → ι, Function.Injective f ∧ ∀ t, f t ∈ ends t := by
    refine (all_card_le_biUnion_card_iff_exists_injective ends).1 fun A ↦ ?_
    let hd : C × Bool → ι := fun q ↦ (e.symm (q.1.1, q.2)).1
    let pt : C × Bool → Fin 3 := fun q ↦ (e.symm (q.1.1, q.2)).2
    have hpt : ∀ q q', hd q = hd q' → pt q = pt q' → q = q' := by
      rintro ⟨s, x⟩ ⟨t, y⟩ h2 h3
      have h4 : (s.1, x) = (t.1, y) := e.symm.injective (Prod.ext h2 h3)
      obtain ⟨h5, h6⟩ := Prod.mk.injEq _ _ _ _ ▸ h4
      exact Prod.ext (Subtype.ext h5) h6
    -- a vertex has at most two of these edges, as it has a tree edge
    have hfib : ∀ i, #{q ∈ A ×ˢ (univ : Finset Bool) | hd q = i} ≤ if i = i₀ then 1 else 2 := by
      intro i
      rw [← card_image_of_injOn (f := pt)]
      · split_ifs with hi
        · subst hi
          have h2 : ({q ∈ A ×ˢ (univ : Finset Bool) | hd q = i} : Finset _).image pt ⊆
              (univ.erase (e.symm (t₀, x₀)).2).erase (e.symm (en j₀, !xe j₀)).2 := by
            intro a ha
            obtain ⟨q, hq, rfl⟩ := mem_image.1 ha
            have h3 : hd q = i := (mem_filter.1 hq).2
            refine mem_erase.2 ⟨fun h4 ↦ ?_, mem_erase.2 ⟨fun h4 ↦ ?_, mem_univ _⟩⟩
            · have h5 : (q.1.1, q.2) = (en j₀, !xe j₀) := e.symm.injective
                (Prod.ext (h3.trans ((hen j₀ hj₀).2.2.trans hj₀').symm) h4)
              exact q.1.2.1 j₀ hj₀ (congrArg Prod.fst h5).symm
            · have h5 : (q.1.1, q.2) = (t₀, x₀) := e.symm.injective (Prod.ext (h3.trans hi₀.symm) h4)
              exact q.1.2.2 (congrArg Prod.fst h5)
          refine (card_le_card h2).trans ?_
          rw [card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
          refine mem_erase.2 ⟨fun h4 ↦ ?_, mem_univ _⟩
          have h5 : (en j₀, !xe j₀) = (t₀, x₀) := e.symm.injective
            (Prod.ext (((hen j₀ hj₀).2.2.trans hj₀').trans hi₀.symm) h4)
          exact (hen j₀ hj₀).1 (congrArg Prod.fst h5)
        · have h2 : ({q ∈ A ×ˢ (univ : Finset Bool) | hd q = i} : Finset _).image pt ⊆
              univ.erase (e.symm (en i, xe i)).2 := by
            intro a ha
            obtain ⟨q, hq, rfl⟩ := mem_image.1 ha
            have h3 : hd q = i := (mem_filter.1 hq).2
            refine mem_erase.2 ⟨fun h4 ↦ ?_, mem_univ _⟩
            have h5 : (q.1.1, q.2) = (en i, xe i) := e.symm.injective
              (Prod.ext (h3.trans (hen i hi).2.1.symm) h4)
            exact q.1.2.1 i hi (congrArg Prod.fst h5).symm
          refine (card_le_card h2).trans ?_
          rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      · intro q hq q' hq' h2
        exact hpt q q' ((mem_filter.1 hq).2.trans (mem_filter.1 hq').2.symm) h2
    have hmaps : ∀ q ∈ A ×ˢ (univ : Finset Bool), hd q ∈ insert i₀ (A.biUnion ends) := by
      intro q hq
      by_cases h2 : hd q = i₀
      · rw [h2]
        exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_biUnion.2 ⟨q.1, (mem_product.1 hq).1,
          mem_erase.2 ⟨h2, mem_image.2 ⟨q.2, mem_univ _, rfl⟩⟩⟩)
    have hnot : i₀ ∉ A.biUnion ends := by
      intro h2
      obtain ⟨t, -, h3⟩ := mem_biUnion.1 h2
      exact (mem_erase.1 h3).1 rfl
    have h2 := card_eq_sum_card_fiberwise hmaps
    rw [card_product, card_univ, Fintype.card_bool, sum_insert hnot] at h2
    have h3 : ∑ i ∈ A.biUnion ends, #{q ∈ A ×ˢ (univ : Finset Bool) | hd q = i} ≤
        ∑ i ∈ A.biUnion ends, 2 := by
      refine sum_le_sum fun i hi ↦ (hfib i).trans ?_
      rw [ite_eq_right (fun h4 : i = i₀ ↦ hnot (h4 ▸ hi))]
    have h4 := hfib i₀
    rw [ite_eq_left rfl] at h4
    rw [sum_const, smul_eq_mul] at h3
    omega
  -- the orientation
  have h2 : ∀ t, ∃ x : Bool, (∀ i, i ≠ i₀ → en i = t → x = xe i) ∧ (t = t₀ → x = x₀) ∧
      ∀ h : (∀ i, i ≠ i₀ → en i ≠ t) ∧ t ≠ t₀, (e.symm (t, x)).1 = f ⟨t, h⟩ := by
    intro t
    by_cases h3 : ∃ i, i ≠ i₀ ∧ en i = t
    · obtain ⟨i, hi, rfl⟩ := h3
      refine ⟨xe i, fun j hj hij ↦ ?_, fun h4 ↦ absurd h4 (hen i hi).1, fun h4 ↦ absurd rfl (h4.1 i hi)⟩
      rw [hinj j hj i hi hij]
    · push Not at h3
      by_cases h4 : t = t₀
      · exact ⟨x₀, fun i hi hij ↦ absurd hij (h3 i hi), fun _ ↦ rfl, fun h5 ↦ absurd h4 h5.2⟩
      · obtain ⟨x, -, hx⟩ := mem_image.1 (mem_of_mem_erase (hf' ⟨t, h3, h4⟩))
        exact ⟨x, fun i hi hij ↦ absurd hij (h3 i hi), fun h5 ↦ absurd h5 h4, fun _ ↦ hx⟩
  choose o ho1 ho2 ho3 using h2
  refine ⟨R, en, o, ho2 t₀ rfl, fun i hi ↦ (hen i hi).1, fun i hi ↦ ?_, fun s t hs ht hst ↦ ?_⟩
  · rw [ho1 (en i) i hi rfl, (hen i hi).2.2]
    exact ⟨(hen i hi).2.1, hR.lt i hi⟩
  · by_cases hs0 : s = t₀
    · by_cases ht0 : t = t₀
      · rw [hs0, ht0]
      · rw [ho3 t ⟨ht, ht0⟩, hs0, ho2 t₀ rfl, hi₀] at hst
        exact absurd hst.symm (mem_erase.1 (hf' ⟨t, ht, ht0⟩)).1
    · by_cases ht0 : t = t₀
      · rw [ho3 s ⟨hs, hs0⟩, ht0, ho2 t₀ rfl, hi₀] at hst
        exact absurd hst (mem_erase.1 (hf' ⟨s, hs, hs0⟩)).1
      · rw [ho3 s ⟨hs, hs0⟩, ho3 t ⟨ht, ht0⟩] at hst
        exact congrArg Subtype.val (hf hst)

/-- **Every vertex of the inflated multigraph is a leaf of a spanning tree with `#τ - #ι + 1` leaves**, if
the multigraph is connected and has no bridge. -/
theorem leafTree_inflate_aux (hbr : ∀ t, (withoutEdge e t).Connected) (hι : 2 ≤ Fintype.card ι) (t₀ : τ)
    (x₀ : Bool) : LeafTree (inflate e) (Fintype.card τ + 1 - Fintype.card ι) (.inr t₀) ∧
      LeafTree (inflate e) (Fintype.card τ + 1 - Fintype.card ι) (.inl (e.symm (t₀, x₀))) := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, (e.symm (t₀, x₀)).1 = i₀ := ⟨_, rfl⟩
  obtain ⟨R, en, o, ho₀, hen₀, hen, hhead⟩ := exists_orientation hbr hι t₀ x₀ hi₀
  -- the entry port of a triangle, and its detached port or, if there is none, again the entry port
  let E : ι → ι × Fin 3 := fun i ↦ e.symm (en i, o (en i))
  have hE : ∀ i, i ≠ i₀ → (E i).1 = i := fun i hi ↦ (hen i hi).1
  have hctr : ∀ i, ∃ a, (∀ t, (∀ i, i ≠ i₀ → en i ≠ t) → (e.symm (t, o t)).1 = i →
      e.symm (t, o t) = (i, a)) := by
    intro i
    by_cases h : ∃ t, (∀ i, i ≠ i₀ → en i ≠ t) ∧ (e.symm (t, o t)).1 = i
    · obtain ⟨t, ht, hti⟩ := h
      refine ⟨(e.symm (t, o t)).2, fun s hs hsi ↦ ?_⟩
      obtain rfl := hhead s t hs ht (hsi.trans hti.symm)
      exact Prod.ext hti rfl
    · exact ⟨0, fun t ht hti ↦ absurd ⟨t, ht, hti⟩ h⟩
  choose ctr hctr using hctr
  have hroot : e.symm (t₀, x₀) = (i₀, ctr i₀) := by
    have h := hctr i₀ t₀ (fun i hi ↦ hen₀ i hi) (by rw [ho₀, hi₀])
    rwa [ho₀] at h
  -- the tree
  let par : (ι × Fin 3) ⊕ τ → (ι × Fin 3) ⊕ τ := Sum.elim
    (fun p ↦ if p.1 ≠ i₀ ∧ p = E p.1 then .inr (en p.1) else
      if p.2 = ctr p.1 then .inl (E p.1) else .inl (p.1, ctr p.1))
    (fun t ↦ .inl (e.symm (t, !o t)))
  let lv : ι × Fin 3 → ℕ := fun p ↦ if p.1 ≠ i₀ ∧ p = E p.1 then 1 else if p.2 = ctr p.1 then 2 else 3
  let rk : (ι × Fin 3) ⊕ τ → ℕ := Sum.elim (fun p ↦ 10 * R p.1 + lv p)
    (fun t ↦ 10 * R (e.symm (t, !o t)).1 + 4)
  let d : (ι × Fin 3) ⊕ τ := .inl (i₀, ctr i₀)
  have par1 : ∀ i, i ≠ i₀ → par (.inl (E i)) = .inr (en i) := by
    intro i hi
    have h : (E i).1 ≠ i₀ ∧ E i = E (E i).1 := by rw [hE i hi]; exact ⟨hi, rfl⟩
    simp only [par, Sum.elim_inl]
    rw [ite_eq_left h, hE i hi]
  have par2 : ∀ i, i ≠ i₀ → (i, ctr i) ≠ E i → par (.inl (i, ctr i)) = .inl (E i) := by
    intro i hi h
    simp only [par, Sum.elim_inl]
    rw [ite_eq_right fun h' ↦ h h'.2]
    exact ite_eq_left trivial
  have par3 : ∀ i a, a ≠ ctr i → (i ≠ i₀ → (i, a) ≠ E i) → par (.inl (i, a)) = .inl (i, ctr i) := by
    intro i a ha h
    simp only [par, Sum.elim_inl]
    rw [ite_eq_right fun h' ↦ h h'.1 h'.2, ite_eq_right ha]
  have lv1 : ∀ i, i ≠ i₀ → lv (E i) = 1 := by
    intro i hi
    exact ite_eq_left ⟨by rw [hE i hi]; exact hi, by rw [hE i hi]⟩
  have lv2 : ∀ i, lv (i, ctr i) ≤ 2 := by
    intro i
    simp only [lv]
    split_ifs <;> omega
  have lv3 : ∀ p, 1 ≤ lv p ∧ lv p ≤ 3 := by
    intro p
    simp only [lv]
    split_ifs <;> omega
  -- the four kinds of vertices
  have hcases : ∀ i a, (i ≠ i₀ ∧ (i, a) = E i) ∨ (i ≠ i₀ ∧ (i, a) ≠ E i ∧ a = ctr i) ∨
      (i = i₀ ∧ a = ctr i₀) ∨ (a ≠ ctr i ∧ (i ≠ i₀ → (i, a) ≠ E i)) := by
    intro i a
    by_cases hi : i = i₀
    · subst hi
      by_cases ha : a = ctr i
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, ha⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨ha, fun h ↦ absurd rfl h⟩))
    · by_cases h : (i, a) = E i
      · exact Or.inl ⟨hi, h⟩
      · by_cases ha : a = ctr i
        · exact Or.inr (Or.inl ⟨hi, h, ha⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨ha, fun _ ↦ h⟩))
  have hR : Rooted (inflate e) d par rk := by
    constructor
    · rintro (⟨i, a⟩ | t) hv
      · rcases hcases i a with ⟨hi, h⟩ | ⟨hi, h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, h⟩
        · rw [h, par1 i hi]
          change (e (E i)).1 = en i
          rw [Equiv.apply_symm_apply]
        · rw [par2 i hi h]
          exact ⟨(hE i hi).symm, fun h' ↦ h (Prod.ext (hE i hi).symm h')⟩
        · exact absurd rfl hv
        · rw [par3 i a ha h]
          exact ⟨rfl, ha⟩
      · change (e (e.symm (t, !o t))).1 = t
        rw [Equiv.apply_symm_apply]
    · rintro (⟨i, a⟩ | t) hv
      · rcases hcases i a with ⟨hi, h⟩ | ⟨hi, h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, h⟩
        · rw [h, par1 i hi]
          change 10 * R (e.symm (en i, !o (en i))).1 + 4 < 10 * R (E i).1 + lv (E i)
          rw [lv1 i hi, hE i hi]
          have := (hen i hi).2
          omega
        · rw [par2 i hi h]
          change 10 * R (E i).1 + lv (E i) < 10 * R i + lv (i, ctr i)
          have h1 : lv (i, ctr i) = 2 := by
            simp only [lv]
            rw [ite_eq_right fun h' ↦ h h'.2]
            exact ite_eq_left trivial
          rw [lv1 i hi, hE i hi, h1]
          omega
        · exact absurd rfl hv
        · rw [par3 i a ha h]
          change 10 * R i + lv (i, ctr i) < 10 * R i + lv (i, a)
          have h1 : lv (i, a) = 3 := by
            simp only [lv]
            rw [ite_eq_right fun h' ↦ h h'.1 h'.2, ite_eq_right ha]
          have := lv2 i
          omega
      · change 10 * R (e.symm (t, !o t)).1 + lv (e.symm (t, !o t)) < 10 * R (e.symm (t, !o t)).1 + 4
        have := (lv3 (e.symm (t, !o t))).2
        omega
  -- the leaves are the edges that do not belong to the tree
  let S : Finset ((ι × Fin 3) ⊕ τ) := (univ \ (univ.erase i₀).image en).map .inr
  have hS : ∀ t, .inr t ∈ S ↔ ∀ i, i ≠ i₀ → en i ≠ t := by
    intro t
    simp only [S, mem_map, mem_sdiff, mem_univ, true_and, mem_image, mem_erase, and_true, not_exists,
      not_and, Function.Embedding.inr_apply, Sum.inr.injEq, exists_eq_right]
  have hSl : ∀ p, Sum.inl p ∉ S := by simp [S]
  have hScard : #S = Fintype.card τ + 1 - Fintype.card ι := by
    have hinj : Set.InjOn en (univ.erase i₀ : Finset ι) := by
      intro i hi j hj hij
      rw [← hE i (by simpa using hi), ← hE j (by simpa using hj)]
      simp only [E, hij]
    rw [card_map, card_sdiff_of_subset (subset_univ _), card_image_of_injOn hinj,
      card_erase_of_mem (mem_univ _), card_univ, card_univ]
    omega
  -- a port that is not a head has a child
  have hup : ∀ p, (∀ t, p ≠ e.symm (t, o t)) → par (.inr (e p).1) = .inl p := by
    intro p hp
    change Sum.inl (e.symm ((e p).1, !o (e p).1)) = Sum.inl p
    congr 1
    rw [Equiv.symm_apply_eq]
    refine Prod.ext rfl ?_
    have h1 : (e p).2 ≠ o (e p).1 := fun h ↦ hp (e p).1 (by rw [Equiv.eq_symm_apply, ← h])
    have h2 : ∀ x y : Bool, y ≠ x → (!x) = y := by decide
    exact h2 _ _ h1
  have hthird : ∀ a b : Fin 3, ∃ c, c ≠ a ∧ c ≠ b := by decide
  have hSd : ∀ v, v ∉ S → v ≠ d → ∃ u, u ≠ d ∧ par u = v := by
    rintro (⟨i, a⟩ | t) hv hvd
    · by_cases h : ∃ t, (i, a) = e.symm (t, o t)
      · obtain ⟨t, ht⟩ := h
        by_cases htS : ∀ i, i ≠ i₀ → en i ≠ t
        · -- a detached port
          have h1 := hctr i t htS (by rw [← ht])
          rw [← ht] at h1
          obtain rfl : a = ctr i := congrArg Prod.snd h1
          have hi : i ≠ i₀ := fun e ↦ hvd (by rw [e])
          obtain ⟨b, hb, hb'⟩ := hthird (ctr i) (E i).2
          refine ⟨.inl (i, b), fun h2 ↦ hi (congrArg Prod.fst (Sum.inl.inj h2)), ?_⟩
          exact par3 i b hb fun _ h2 ↦ hb' (congrArg Prod.snd h2)
        · -- an entry port
          push Not at htS
          obtain ⟨j, hj, rfl⟩ := htS
          have h1 : (i, a) = E j := ht
          have h2 : i = j := by rw [← hE j hj, ← h1]
          subst h2
          by_cases h3 : (i, ctr i) = E i
          · obtain ⟨b, hb, -⟩ := hthird (ctr i) (ctr i)
            refine ⟨.inl (i, b), fun h2 ↦ hj (congrArg Prod.fst (Sum.inl.inj h2)), ?_⟩
            rw [h1, ← h3]
            refine par3 i b hb fun _ h2 ↦ hb (congrArg Prod.snd (h2.trans h3.symm))
          · exact ⟨.inl (i, ctr i), fun h2 ↦ hj (congrArg Prod.fst (Sum.inl.inj h2)),
              by rw [par2 i hj h3, h1]⟩
      · push Not at h
        exact ⟨.inr (e (i, a)).1, by simp [d], hup _ h⟩
    · rw [hS] at hv
      push Not at hv
      obtain ⟨i, hi, rfl⟩ := hv
      refine ⟨.inl (E i), fun h ↦ hi ?_, par1 i hi⟩
      rw [← hE i hi]
      exact congrArg Prod.fst (Sum.inl.inj h)
  -- the root has the other two ports of its triangle as children
  obtain ⟨b, hb, -⟩ := hthird (ctr i₀) (ctr i₀)
  obtain ⟨c, hc, hcb⟩ := hthird (ctr i₀) b
  have pb : par (.inl (i₀, b)) = d := par3 i₀ b hb fun h ↦ absurd rfl h
  have pc : par (.inl (i₀, c)) = d := par3 i₀ c hc fun h ↦ absurd rfl h
  have hbd : Sum.inl (i₀, b) ≠ d := by simpa [d] using hb
  have hcd : Sum.inl (i₀, c) ≠ d := by simpa [d] using hc
  have hbc : (Sum.inl (i₀, b) : (ι × Fin 3) ⊕ τ) ≠ .inl (i₀, c) := by simpa using hcb.symm
  have ht₀S : Sum.inr t₀ ∈ S := (hS t₀).2 hen₀
  constructor
  · obtain ⟨T, hT, hT1, hp⟩ := hR.exists_isTree
    refine ⟨T, hT, hT1, mem_leaves.2 ((hp.leaf_iff hR (by simp [d])).2 ?_), ?_⟩
    · rintro (⟨i, a⟩ | t) hv
      · rcases hcases i a with ⟨hi, h⟩ | ⟨hi, h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, h⟩
        · rw [h, par1 i hi]
          exact fun h2 ↦ hen₀ i hi (Sum.inr.inj h2)
        · rw [par2 i hi h]
          exact Sum.inl_ne_inr
        · exact absurd rfl hv
        · rw [par3 i a ha h]
          exact Sum.inl_ne_inr
      · exact Sum.inl_ne_inr
    · rw [← hScard]
      exact card_le_card (hp.leaves_subset hR S hSd ⟨_, _, hbc, hbd, hcd, pb, pc⟩)
  · rw [hroot, ← hScard]
    refine hR.slide S hSd hbd hcd hbc pb pc ?_ ⟨rfl, hcb.symm⟩ ?_ Sum.inr_ne_inl (hSl _) ht₀S
    · rintro (⟨i, a⟩ | t) hv hpv
      · rcases hcases i a with ⟨hi, h⟩ | ⟨hi, h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨ha, h⟩
        · rw [h, par1 i hi] at hpv
          exact absurd hpv Sum.inr_ne_inl
        · rw [par2 i hi h] at hpv
          have h1 := congrArg Prod.fst (Sum.inl.inj hpv)
          rw [hE i hi] at h1
          exact absurd h1 hi
        · exact absurd rfl hv
        · rw [par3 i a ha h] at hpv
          obtain rfl : i = i₀ := congrArg Prod.fst (Sum.inl.inj hpv)
          have h3 : ∀ x y z w : Fin 3, y ≠ x → z ≠ x → z ≠ y → w ≠ x → w = y ∨ w = z := by decide
          rcases h3 (ctr i) b c a hb hc hcb ha with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
      · exfalso
        have h1 : e.symm (t, !o t) = (i₀, ctr i₀) := Sum.inl.inj hpv
        rw [← hroot] at h1
        have h2 := e.symm.injective h1
        have h3 : t = t₀ := congrArg Prod.fst h2
        have h4 : (!o t) = x₀ := congrArg Prod.snd h2
        rw [h3, ho₀] at h4
        cases x₀ <;> simp at h4
    · change (e (i₀, ctr i₀)).1 = t₀
      rw [← hroot, Equiv.apply_symm_apply]

/-- **Every vertex of the inflated multigraph is a leaf of a spanning tree with `#τ - #ι + 1` leaves**, if
the multigraph is connected and has no bridge. -/
theorem leafTree_inflate (hbr : ∀ t, (withoutEdge e t).Connected) (hι : 2 ≤ Fintype.card ι)
    (u : (ι × Fin 3) ⊕ τ) : LeafTree (inflate e) (Fintype.card τ + 1 - Fintype.card ι) u := by
  rcases u with p | t
  · have h := (leafTree_inflate_aux hbr hι (e p).1 (e p).2).2
    rwa [Prod.mk.eta, Equiv.symm_apply_apply] at h
  · exact (leafTree_inflate_aux hbr hι t false).1

end LeafConnectedness
