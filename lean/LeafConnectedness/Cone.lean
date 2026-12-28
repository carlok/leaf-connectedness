module

public import Mathlib.Data.Finset.Option
public import LeafConnectedness.Defs
public import LeafConnectedness.Rooted

/-!
# Adding vertices that are adjacent to everything

`LeafGuaranteed G s c`: for every set `Y` of `s` vertices, `G` has a spanning tree with at most `c` leaves
such that all of `Y` are leaves. Adding a vertex adjacent to everything raises `s` by one and keeps `c`
(`LeafGuaranteed.succ`). So if every vertex of `H` is a leaf of a spanning tree with at most `k` leaves,
then `H` joined to a complete graph on `k - 1` vertices is `k`-leaf-connected
(`leafConnected_join`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {W : Type*} [Fintype W] {G T : SimpleGraph W}

/-- Any `s` vertices are leaves of a spanning tree with at most `c` leaves. -/
def LeafGuaranteed (G : SimpleGraph W) (s c : ℕ) : Prop :=
  ∀ Y : Finset W, #Y = s → ∃ T ≤ G, T.IsTree ∧ Y ⊆ leaves T ∧ #(leaves T) ≤ c

theorem LeafGuaranteed.leafConnected {k : ℕ} (h : LeafGuaranteed G k k) (hk : k < Fintype.card W) :
    LeafConnected G k := by
  refine ⟨hk, fun X hX ↦ ?_⟩
  obtain ⟨T, hT, hT1, hT2, hT3⟩ := h X hX
  refine ⟨T, hT, hT1, fun v ↦ ?_⟩
  rw [eq_of_subset_of_card_le hT2 (by rw [hX]; exact hT3), mem_leaves]

/-- Invariance under relabelling. -/
theorem LeafGuaranteed.comap {U : Type*} [Fintype U] {s c : ℕ} (h : LeafGuaranteed G s c) (φ : U ≃ W) :
    LeafGuaranteed (G.comap φ) s c := by
  classical
  intro Y hY
  obtain ⟨T, hT, hT1, hT2, hT3⟩ := h (Y.map φ.toEmbedding) (by rw [card_map, hY])
  refine ⟨T.comap φ, fun u v huv ↦ hT huv, (Iso.comap φ T).isTree_iff.2 hT1, fun v hv ↦ ?_,
    (card_leaves_comap φ).trans hT3⟩
  rw [mem_leaves_comap]
  exact hT2 (by simpa using hv)

/-- Add one vertex, adjacent to everything. -/
def cone (G : SimpleGraph W) : SimpleGraph (Option W) where
  Adj u v := u ≠ v ∧ ∀ a b, u = some a → v = some b → G.Adj a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun a b ha hb ↦ (h.2 b a hb ha).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

omit [Fintype W] in
theorem cone_adj_some {a b : W} (h : G.Adj a b) : (cone G).Adj (some a) (some b) :=
  ⟨fun e ↦ h.ne (Option.some.inj e), fun _ _ ha hb ↦ by
    rw [← Option.some.inj ha, ← Option.some.inj hb]; exact h⟩

omit [Fintype W] in
theorem cone_adj_none (a : W) : (cone G).Adj none (some a) :=
  ⟨by simp, fun _ _ h ↦ by simp at h⟩

/-- **The induction step.** -/
theorem LeafGuaranteed.succ {s c : ℕ} (h : LeafGuaranteed G s c) (hs : s + 1 ≤ c)
    (hW : s + 2 ≤ Fintype.card W) : LeafGuaranteed (cone G) (s + 1) c := by
  classical
  have hnb : ∀ {T : SimpleGraph W}, T.IsTree → ∀ v, ∃ w, T.Adj v w := by
    intro T hT v
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    exact hT.connected.preconnected.exists_adj_of_nontrivial v
  intro Y hY
  by_cases hnone : none ∈ Y
  · -- the new vertex becomes a leaf, attached to `z`
    have hY0 : #(eraseNone Y) = s := by
      have := card_eraseNone_of_mem hnone
      omega
    obtain ⟨T, hT, hT1, hT2, hT3⟩ := h _ hY0
    obtain ⟨z, hz, hz'⟩ : ∃ z, z ∉ eraseNone Y ∧ #((leaves T).erase z) + 1 ≤ c := by
      by_cases hex : ∃ z ∈ leaves T, z ∉ eraseNone Y
      · obtain ⟨z, hz, hz'⟩ := hex
        exact ⟨z, hz', by rw [card_erase_add_one hz]; exact hT3⟩
      · push Not at hex
        obtain ⟨z, hz⟩ : ∃ z, z ∉ eraseNone Y := by
          by_contra hno
          push Not at hno
          have := eq_univ_iff_forall.2 hno
          rw [this, card_univ] at hY0
          omega
        refine ⟨z, hz, ?_⟩
        have h1 := card_le_card ((erase_subset z (leaves T)).trans hex)
        omega
    obtain ⟨par, rk, hR, hp, -⟩ := exists_rooted hT1 z
    let par' : Option W → Option W := fun o ↦ o.elim (some z) fun u ↦ some (par u)
    let rk' : Option W → ℕ := fun o ↦ o.elim (rk z + 1) rk
    have hR' : Rooted (cone G) (some z) par' rk' := by
      constructor
      · rintro (_ | v) hv
        · exact cone_adj_none z
        · exact cone_adj_some (hT (hR.adj v fun e ↦ hv (by rw [e])))
      · rintro (_ | v) hv
        · exact Nat.lt_succ_self _
        · exact hR.lt v fun e ↦ hv (by rw [e])
    obtain ⟨T', hT', hT1', hp'⟩ := hR'.exists_isTree
    have hleaf : ∀ o, o ∈ leaves T' ↔ o = none ∨ ∃ v ∈ (leaves T).erase z, o = some v := by
      rintro (_ | v)
      · simp only [true_or, iff_true]
        rw [mem_leaves, hp'.leaf_iff hR' (by simp)]
        rintro (_ | u) - <;> simp [par']
      · simp only [reduceCtorEq, false_or, Option.some.injEq, exists_eq_right', mem_erase]
        by_cases hvz : v = z
        · subst hvz
          simp only [ne_eq, not_true_eq_false, false_and, iff_false]
          obtain ⟨w, hw⟩ := hnb hT1 v
          obtain ⟨hw1, hw2⟩ := hp.adj_root.1 hw
          rw [mem_leaves]
          exact hp'.root_not_leaf (a := none) (b := some w) (by simp) (by simp) (by simpa using hw1)
            rfl (by simp [par', hw2])
        · rw [mem_leaves, hp'.leaf_iff hR' (by simpa using hvz), mem_leaves, hp.leaf_iff hR hvz]
          constructor
          · intro h1
            refine ⟨hvz, fun u hu huv ↦ h1 (some u) (by simpa using hu) (by simp [par', huv])⟩
          · rintro ⟨-, h1⟩ (_ | u) hu
            · simpa [par'] using fun e ↦ hvz e.symm
            · simpa [par'] using h1 u (by simpa using hu)
    refine ⟨T', hT', hT1', fun o ho ↦ (hleaf o).2 ?_, ?_⟩
    · rcases o with _ | v
      · exact Or.inl rfl
      · have h1 : v ∈ eraseNone Y := by simpa using ho
        exact Or.inr ⟨v, mem_erase.2 ⟨fun e ↦ hz (e ▸ h1), hT2 h1⟩, rfl⟩
    · refine le_trans (card_le_card (t := insert none (((leaves T).erase z).map .some))
        fun o ho ↦ ?_) ?_
      · rcases (hleaf o).1 ho with rfl | ⟨v, hv, rfl⟩
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_map_of_mem _ hv)
      · refine (card_insert_le _ _).trans ?_
        rwa [card_map]
  · -- the new vertex becomes an inner vertex
    have hY0 : #(eraseNone Y) = s + 1 := by
      rw [card_eraseNone_of_notMem hnone, hY]
    obtain ⟨y, hy⟩ : (eraseNone Y).Nonempty := by
      rw [← card_pos]
      omega
    obtain ⟨T, hT, hT1, hT2, hT3⟩ := h ((eraseNone Y).erase y) (by rw [card_erase_of_mem hy]; omega)
    by_cases hex : ∃ l ∈ leaves T, l ≠ y ∧ l ∉ eraseNone Y ∧ y ∉ leaves T
    · -- there is another leaf `l` to get rid of
      obtain ⟨l, hl, hly, hlY, hyT⟩ := hex
      obtain ⟨par, rk, hR, hp, hrk⟩ := exists_rooted hT1 l
      let par' : Option W → Option W := fun o ↦
        o.elim (some l) fun u ↦ if par u = y then none else some (par u)
      let rk' : Option W → ℕ := fun o ↦ o.elim 1 rk
      have hparl : ∀ w, w ≠ l → par w = l → par' (some w) = some l := by
        intro w _ hw
        simp only [par', Option.elim_some, hw]
        rw [ite_eq_right hly]
      have hR' : Rooted (cone G) (some l) par' rk' := by
        constructor
        · rintro (_ | v) hv
          · exact cone_adj_none l
          · have hvl : v ≠ l := fun e ↦ hv (by rw [e])
            by_cases h1 : par v = y
            · simp only [par', Option.elim_some, h1, ite_true]
              exact (cone_adj_none v).symm
            · simp only [par', Option.elim_some, h1, ite_false]
              exact cone_adj_some (hT (hR.adj v hvl))
        · rintro (_ | v) hv
          · change rk l < 1
            omega
          · have hvl : v ≠ l := fun e ↦ hv (by rw [e])
            have h2 := hR.lt v hvl
            by_cases h1 : par v = y
            · have h3 := hR.lt y hly.symm
              simp only [par', rk', Option.elim_some, h1, ite_true, Option.elim_none]
              rw [h1] at h2
              omega
            · simpa only [par', rk', Option.elim_some, h1, ite_false] using h2
      obtain ⟨T', hT', hT1', hp'⟩ := hR'.exists_isTree
      have hleaf : ∀ o, o ∈ leaves T' ↔ ∃ v ∈ insert y ((leaves T).erase l), o = some v := by
        rintro (_ | v)
        · simp only [reduceCtorEq, and_false, exists_false, iff_false]
          rw [mem_leaves, hp'.leaf_iff hR' (by simp)]
          push Not
          -- `y` is not a leaf, so it has a child
          have h1 : ¬ ∀ u, u ≠ l → par u ≠ y := by
            rw [← hp.leaf_iff hR hly.symm, ← mem_leaves]
            exact hyT
          push Not at h1
          obtain ⟨u, hu, hu'⟩ := h1
          exact ⟨some u, by simpa using hu, by simp [par', hu']⟩
        · simp only [Option.some.injEq, exists_eq_right', mem_insert, mem_erase]
          by_cases hvl : v = l
          · subst hvl
            simp only [hly, ne_eq, not_true_eq_false, false_and, or_self, iff_false]
            obtain ⟨w, hw⟩ := hnb hT1 v
            obtain ⟨hw1, hw2⟩ := hp.adj_root.1 hw
            rw [mem_leaves]
            exact hp'.root_not_leaf (a := none) (b := some w) (by simp) (by simp)
              (by simpa using hw1) rfl (hparl w hw1 hw2)
          · rw [mem_leaves, hp'.leaf_iff hR' (by simpa using hvl), mem_leaves, hp.leaf_iff hR hvl]
            by_cases hvy : v = y
            · subst hvy
              simp only [true_or, iff_true]
              rintro (_ | u) -
              · simpa [par'] using fun e ↦ hvl e.symm
              · by_cases h1 : par u = v <;> simp [par', h1]
            · simp only [hvy, false_or]
              constructor
              · intro h1
                refine ⟨hvl, fun u hu huv ↦ h1 (some u) (by simpa using hu) ?_⟩
                simp [par', huv, hvy]
              · rintro ⟨-, h1⟩ (_ | u) hu
                · simpa [par'] using fun e ↦ hvl e.symm
                · have h2 := h1 u (by simpa using hu)
                  by_cases h3 : par u = y <;> simp [par', h3, h2]
      refine ⟨T', hT', hT1', fun o ho ↦ (hleaf o).2 ?_, ?_⟩
      · rcases o with _ | v
        · exact absurd ho hnone
        · have h1 : v ∈ eraseNone Y := by simpa using ho
          refine ⟨v, ?_, rfl⟩
          by_cases hvy : v = y
          · exact hvy ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ hlY (e ▸ h1), hT2 (mem_erase.2 ⟨hvy, h1⟩)⟩)
      · refine le_trans (card_le_card (t := (insert y ((leaves T).erase l)).map .some)
          fun o ho ↦ ?_) ?_
        · obtain ⟨v, hv, rfl⟩ := (hleaf o).1 ho
          exact mem_map_of_mem _ hv
        · rw [card_map]
          refine (card_insert_le _ _).trans ?_
          rwa [card_erase_add_one hl]
    · -- replace `y` by the new vertex, and hang `y` on it
      push Not at hex
      obtain ⟨par, rk, hR, hp, -⟩ := exists_rooted hT1 y
      let par' : Option W → Option W := fun o ↦
        o.elim none fun u ↦ if u = y ∨ par u = y then none else some (par u)
      let rk' : Option W → ℕ := fun o ↦ o.elim 0 fun u ↦ rk u + 1
      have hR' : Rooted (cone G) none par' rk' := by
        constructor
        · rintro (_ | v) hv
          · exact absurd rfl hv
          · by_cases h1 : v = y ∨ par v = y
            · simp only [par', Option.elim_some, h1, ite_true]
              exact (cone_adj_none v).symm
            · simp only [par', Option.elim_some, h1, ite_false]
              push Not at h1
              exact cone_adj_some (hT (hR.adj v h1.1))
        · rintro (_ | v) hv
          · exact absurd rfl hv
          · by_cases h1 : v = y ∨ par v = y
            · simp only [par', rk', Option.elim_some, h1, ite_true, Option.elim_none]
              omega
            · simp only [par', rk', Option.elim_some, h1, ite_false]
              push Not at h1
              have := hR.lt v h1.1
              omega
      obtain ⟨T', hT', hT1', hp'⟩ := hR'.exists_isTree
      have hleaf : ∀ o, o ∈ leaves T' ↔ ∃ v ∈ insert y (leaves T), o = some v := by
        rintro (_ | v)
        · simp only [reduceCtorEq, and_false, exists_false, iff_false]
          obtain ⟨w, hw⟩ := hnb hT1 y
          obtain ⟨hw1, hw2⟩ := hp.adj_root.1 hw
          rw [mem_leaves]
          exact hp'.root_not_leaf (a := some y) (b := some w) (by simpa using hw1.symm) (by simp)
            (by simp) (by simp [par']) (by simp [par', hw2])
        · simp only [Option.some.injEq, exists_eq_right', mem_insert]
          rw [mem_leaves, hp'.leaf_iff hR' (by simp)]
          by_cases hvy : v = y
          · subst hvy
            simp only [true_or, iff_true]
            rintro (_ | u) hu
            · exact absurd rfl hu
            · by_cases h1 : u = v ∨ par u = v
              · simp [par', h1]
              · simp only [par', Option.elim_some, h1, ite_false]
                push Not at h1
                simpa using h1.2
          · rw [mem_leaves, hp.leaf_iff hR hvy]
            simp only [hvy, false_or]
            constructor
            · intro h1 u hu huv
              refine h1 (some u) (by simp) ?_
              simp [par', huv, hvy, hu]
            · rintro h1 (_ | u) hu
              · exact absurd rfl hu
              · by_cases h2 : u = y ∨ par u = y
                · simp [par', h2]
                · simp only [par', Option.elim_some, h2, ite_false]
                  push Not at h2
                  simpa using h1 u h2.1
      refine ⟨T', hT', hT1', fun o ho ↦ (hleaf o).2 ?_, ?_⟩
      · rcases o with _ | v
        · exact absurd ho hnone
        · have h1 : v ∈ eraseNone Y := by simpa using ho
          refine ⟨v, ?_, rfl⟩
          by_cases hvy : v = y
          · exact hvy ▸ mem_insert_self _ _
          · exact mem_insert_of_mem (hT2 (mem_erase.2 ⟨hvy, h1⟩))
      · refine le_trans (card_le_card (t := (insert y (leaves T)).map .some) fun o ho ↦ ?_) ?_
        · obtain ⟨v, hv, rfl⟩ := (hleaf o).1 ho
          exact mem_map_of_mem _ hv
        · rw [card_map]
          by_cases hyT : y ∈ leaves T
          · rwa [insert_eq_of_mem hyT]
          · -- then all leaves of `T` are in `Y`
            have h1 : insert y (leaves T) ⊆ eraseNone Y := by
              intro v hv
              rcases mem_insert.1 hv with rfl | hv
              · exact hy
              · by_contra hvY
                exact hyT (hex v hv (fun e ↦ hvY (e ▸ hy)) hvY)
            have h2 := card_le_card h1
            omega

/-! ### Joining a complete graph -/

/-- `H` joined to a complete graph on `m` vertices: two different vertices are adjacent unless they are
non-adjacent vertices of `H`. -/
def join {U : Type*} (H : SimpleGraph U) (m : ℕ) : SimpleGraph (U ⊕ Fin m) where
  Adj p q := p ≠ q ∧ ∀ a b, p = .inl a → q = .inl b → H.Adj a b
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun a b ha hb ↦ (h.2 b a hb ha).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The last universal vertex becomes the new vertex of a cone. -/
def joinSucc (U : Type*) (m : ℕ) : U ⊕ Fin (m + 1) ≃ Option (U ⊕ Fin m) where
  toFun
    | .inl u => some (.inl u)
    | .inr i => Fin.cases none (fun j ↦ some (.inr j)) i
  invFun
    | none => .inr 0
    | some (.inl u) => .inl u
    | some (.inr j) => .inr j.succ
  left_inv := by
    rintro (u | i)
    · rfl
    · refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl
  right_inv := by
    rintro (_ | (u | j)) <;> rfl

theorem join_zero {U : Type*} (H : SimpleGraph U) :
    join H 0 = H.comap (Equiv.sumEmpty U (Fin 0)) := by
  ext p q
  rcases p with a | i
  · rcases q with b | j
    · simp only [join, comap_adj, Equiv.sumEmpty_apply_inl, Sum.inl.injEq, ne_eq]
      exact ⟨fun h ↦ h.2 a b rfl rfl, fun h ↦ ⟨h.ne, fun _ _ ha hb ↦ ha ▸ hb ▸ h⟩⟩
    · exact j.elim0
  · exact i.elim0

theorem join_succ {U : Type*} (H : SimpleGraph U) (m : ℕ) :
    join H (m + 1) = (cone (join H m)).comap (joinSucc U m) := by
  ext p q
  have hinj := (joinSucc U m).injective
  simp only [join, comap_adj, cone]
  rw [hinj.ne_iff]
  refine and_congr_right fun hpq ↦ ?_
  constructor
  · intro h a b ha hb
    refine ⟨fun e ↦ hpq (hinj (ha.trans (e ▸ hb.symm))), ?_⟩
    rintro u v rfl rfl
    exact h u v (hinj ha) (hinj hb)
  · rintro h a b rfl rfl
    exact (h (.inl a) (.inl b) rfl rfl).2 a b rfl rfl

theorem LeafGuaranteed.join {U : Type*} [Fintype U] {H : SimpleGraph U} {c : ℕ}
    (h : LeafGuaranteed H 1 c) (hU : c + 1 ≤ Fintype.card U) (m : ℕ) (hm : m + 1 ≤ c) :
    LeafGuaranteed (LeafConnectedness.join H m) (m + 1) c := by
  induction m with
  | zero =>
    rw [join_zero]
    exact h.comap _
  | succ m ih =>
    rw [join_succ]
    refine ((ih (by omega)).succ hm ?_).comap _
    rw [Fintype.card_sum, Fintype.card_fin]
    omega

/-- If every vertex of `H` is a leaf of a spanning tree with at most `k` leaves, then `H` joined to a
complete graph on `k - 1` vertices is `k`-leaf-connected. -/
theorem leafConnected_join {U : Type*} [Fintype U] {H : SimpleGraph U} {m : ℕ}
    (h : ∀ u, ∃ T ≤ H, T.IsTree ∧ u ∈ leaves T ∧ #(leaves T) ≤ m + 1)
    (hU : m + 2 ≤ Fintype.card U) : LeafConnected (join H m) (m + 1) := by
  refine LeafGuaranteed.leafConnected (LeafGuaranteed.join (fun Y hY ↦ ?_) hU m le_rfl) ?_
  · obtain ⟨u, rfl⟩ := card_eq_one.1 hY
    obtain ⟨T, hT, hT1, hT2, hT3⟩ := h u
    exact ⟨T, hT, hT1, singleton_subset_iff.2 hT2, hT3⟩
  · rw [Fintype.card_sum, Fintype.card_fin]
    omega

end LeafConnectedness
