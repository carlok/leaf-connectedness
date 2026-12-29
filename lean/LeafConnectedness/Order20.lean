module

public import LeafConnectedness.Rooted
public import LeafConnectedness.Sources

/-!
# Checking spanning trees of graphs on 20 vertices

A tree with a root is given by one number: five binary digits for the parent of each vertex, and five for its depth.
`isTree` checks that it is a spanning tree with a given leaf set, and that its edges belong to a given set. `checkAll`
goes through all sets of three vertices. For most of them there is one tree. For the others there are two trees, of
which one uses an edge from a vertex `p` to 18, and the other the edge from `p` to 19
(`leafConnected_of_checkAll`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

namespace Twenty

/-- `f i` for all `i < n`. -/
noncomputable def all (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun i ih ↦ Bool.rec false ih (f i)) n

theorem of_all {n : ℕ} {f : ℕ → Bool} (h : all n f = true) : ∀ i < n, f i = true := by
  induction n with
  | zero => exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    change (Bool.rec false (all n f) (f n) : Bool) = true at h
    cases h1 : f n <;> rw [h1] at h
    · exact absurd h Bool.false_ne_true
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact ih h i hi
      · exact h1

/-- The parent of `v`. -/
noncomputable def par (x v : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.mul 5 v)) 32

/-- The depth of `v`. -/
noncomputable def dep (x v : ℕ) : ℕ := Nat.mod (Nat.shiftRight x (Nat.add 100 (Nat.mul 5 v))) 32

/-- The parents of the vertices below `n`, except `a`. -/
noncomputable def parents (x a n : ℕ) : ℕ :=
  Nat.rec 0 (fun v ih ↦ Bool.rec (Nat.lor (Nat.pow 2 (par x v)) ih) ih (Nat.beq v a)) n

theorem testBit_parents (x a n i : ℕ) : (parents x a n).testBit i = true ↔ ∃ v < n, v ≠ a ∧ par x v = i := by
  induction n with
  | zero => simp [parents]
  | succ n ih =>
    have h1 : (parents x a (n + 1)).testBit i = true ↔
        (n ≠ a ∧ par x n = i) ∨ (parents x a n).testBit i = true := by
      change (Bool.rec (Nat.lor (Nat.pow 2 (par x n)) (parents x a n)) (parents x a n) (Nat.beq n a) : ℕ).testBit i =
        true ↔ _
      cases h2 : Nat.beq n a
      · have h3 : n ≠ a := fun e ↦ by rw [e, Nat.beq_refl] at h2; exact absurd h2 (by simp)
        change (2 ^ par x n ||| parents x a n).testBit i = true ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq]
        simp [h3]
      · have h3 := Nat.eq_of_beq_eq_true h2
        simp [h3]
    rw [h1, ih]
    constructor
    · rintro (h2 | ⟨v, hv, h2⟩)
      · exact ⟨n, Nat.lt_succ_self n, h2⟩
      · exact ⟨v, Nat.lt_succ_of_lt hv, h2⟩
    · rintro ⟨v, hv, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hv with hv | rfl
      · exact Or.inr ⟨v, hv, h2⟩
      · exact Or.inl h2

/-- The number of vertices below `n` with the parent `a`, except `a`. -/
noncomputable def kids (x a n : ℕ) : ℕ :=
  Nat.rec 0 (fun v ih ↦ Bool.rec (Bool.rec ih (Nat.succ ih) (Nat.beq (par x v) a)) ih (Nat.beq v a)) n

theorem kids_eq (x a n : ℕ) : kids x a n = #{v ∈ range n | v ≠ a ∧ par x v = a} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range_add_one, filter_insert]
    change (Bool.rec (Bool.rec (kids x a n) (Nat.succ (kids x a n)) (Nat.beq (par x n) a)) (kids x a n)
      (Nat.beq n a) : ℕ) = _
    have hb : ∀ u w : ℕ, Nat.beq u w = false → u ≠ w := fun u w h e ↦ by
      rw [e, Nat.beq_refl] at h
      exact absurd h (by simp)
    cases h2 : Nat.beq n a
    · cases h3 : Nat.beq (par x n) a
      · rw [ite_eq_right (fun h ↦ hb _ _ h3 h.2)]
        exact ih
      · rw [ite_eq_left ⟨hb _ _ h2, Nat.eq_of_beq_eq_true h3⟩, card_insert_of_notMem (by simp), ← ih]
    · rw [ite_eq_right (fun h ↦ h.1 (Nat.eq_of_beq_eq_true h2))]
      exact ih

/-- The edge `uv` belongs to `C`. -/
def has (C u v : ℕ) : Bool := !Nat.beq (Nat.land C (bit u v)) 0

theorem has_iff {C u v : ℕ} : has C u v = true ↔ C.testBit (eidx u v) = true := by
  unfold has
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Nat.beq_eq]
  change ¬ C &&& 2 ^ eidx u v = 0 ↔ _
  rw [Nat.and_two_pow]
  cases C.testBit (eidx u v) <;> simp

/-- `x` describes a spanning tree with root `a` and leaf set `{a, b, c}`. -/
noncomputable def isTree (C x a b c : ℕ) : Bool :=
  all 20 (fun v ↦ Bool.rec (Nat.blt (par x v) 20 && (has C v (par x v) && Nat.blt (dep x (par x v)) (dep x v))) true
    (Nat.beq v a)) &&
  (Nat.beq (Nat.lor (parents x a 20) (Nat.lor (Nat.pow 2 b) (Nat.pow 2 c))) 1048575 &&
  (Nat.beq (Nat.land (parents x a 20) (Nat.lor (Nat.pow 2 b) (Nat.pow 2 c))) 0 && Nat.beq (kids x a 20) 1))

variable {G : SimpleGraph (Fin 20)}

theorem exists_tree {C x : ℕ} {a b c : Fin 20} (hab : a ≠ b) (hac : a ≠ c) (h : isTree C x a b c = true)
    (hC : ∀ u v : Fin 20, u ≠ v → C.testBit (eidx u v) = true → G.Adj u v) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ ({a, b, c} : Finset (Fin 20)) ↔ ∃! w, T.Adj v w := by
  simp only [isTree, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h2 : parents x a 20 ||| (2 ^ b.val ||| 2 ^ c.val) = 2 ^ 20 - 1 := Nat.eq_of_beq_eq_true h2
  have h3 : parents x a 20 &&& (2 ^ b.val ||| 2 ^ c.val) = 0 := Nat.eq_of_beq_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  have h5 : ∀ v : Fin 20, v ≠ a → par x v < 20 ∧ C.testBit (eidx v (par x v)) = true ∧
      dep x (par x v) < dep x v := by
    intro v hv
    have h6 := of_all h1 v v.2
    have h7 : Nat.beq v.val a.val = false := by
      rw [Bool.eq_false_iff]
      exact fun h8 ↦ hv (Fin.ext (Nat.eq_of_beq_eq_true h8))
    simp only [h7, Bool.and_eq_true] at h6
    exact ⟨Nat.blt_eq.mp h6.1, has_iff.1 h6.2.1, Nat.blt_eq.mp h6.2.2⟩
  let p : Fin 20 → Fin 20 := fun v ↦ if h : par x v < 20 then ⟨par x v, h⟩ else a
  have hp : ∀ v, v ≠ a → (p v).val = par x v := fun v hv ↦ by
    simp only [p]
    rw [dite_eq_left (h5 v hv).1]
  have hR : Rooted G a p (fun v ↦ dep x v) := by
    constructor
    · intro v hv
      obtain ⟨-, h6, h7⟩ := h5 v hv
      rw [← hp v hv] at h6 h7
      exact hC v (p v) (fun e ↦ by rw [← e] at h7; exact lt_irrefl _ h7) h6
    · intro v hv
      rw [hp v hv]
      exact (h5 v hv).2.2
  obtain ⟨T, hT, hT1, hTp⟩ := hR.exists_isTree
  refine ⟨T, hT, hT1, fun v ↦ ?_⟩
  -- the vertices with a child
  have h6 : ∀ v : Fin 20, (∃ u, u ≠ a ∧ p u = v) ↔ v ≠ b ∧ v ≠ c := by
    intro v
    have h7 : (∃ u, u ≠ a ∧ p u = v) ↔ (parents x a 20).testBit v = true := by
      rw [testBit_parents]
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, u.2, fun e ↦ hu (Fin.ext e), (hp u hu).symm⟩
      · rintro ⟨u, hu, hu', h8⟩
        have h9 : (⟨u, hu⟩ : Fin 20) ≠ a := fun e ↦ hu' (congrArg Fin.val e)
        exact ⟨⟨u, hu⟩, h9, Fin.ext ((hp _ h9).trans h8)⟩
    rw [h7]
    have h8 := congrArg (fun z ↦ z.testBit v) h2
    have h9 := congrArg (fun z ↦ z.testBit v) h3
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, v.2, decide_true,
      Nat.zero_testBit, Bool.or_eq_true, Bool.and_eq_false_iff, Bool.or_eq_false_iff, decide_eq_true_eq,
      decide_eq_false_iff_not] at h8 h9
    simp only [ne_eq, Fin.ext_iff]
    constructor
    · intro h10
      rcases h9 with h9 | h9
      · rw [h10] at h9
        exact absurd h9 (by simp)
      · exact ⟨fun e ↦ h9.1 e.symm, fun e ↦ h9.2 e.symm⟩
    · rintro ⟨h10, h11⟩
      rcases h8 with h8 | h8 | h8
      · exact h8
      · exact absurd h8.symm h10
      · exact absurd h8.symm h11
  by_cases hv : v = a
  · subst hv
    refine ⟨fun _ ↦ ?_, fun _ ↦ by simp⟩
    rw [kids_eq] at h4
    obtain ⟨u, hu⟩ := card_eq_one.1 h4
    have h7 : ∀ w : Fin 20, T.Adj v w ↔ w.val = u := by
      intro w
      rw [hTp.adj_root, show w.val = u ↔ w.val ∈ ({u} : Finset ℕ) from mem_singleton.symm, ← hu, mem_filter,
        mem_range]
      constructor
      · rintro ⟨h8, h9⟩
        exact ⟨w.2, fun e ↦ h8 (Fin.ext e), by rw [← hp w h8, h9]⟩
      · rintro ⟨-, h8, h9⟩
        have h10 : w ≠ v := fun e ↦ h8 (congrArg Fin.val e)
        exact ⟨h10, Fin.ext ((hp w h10).trans h9)⟩
    have h8 : u < 20 := by
      have h9 : u ∈ ({u} : Finset ℕ) := mem_singleton_self u
      rw [← hu, mem_filter, mem_range] at h9
      exact h9.1
    exact ⟨⟨u, h8⟩, (h7 _).2 rfl, fun w hw ↦ Fin.ext ((h7 w).1 hw)⟩
  · rw [hTp.leaf_iff hR hv]
    have h7 := h6 v
    simp only [mem_insert, mem_singleton, hv, false_or]
    constructor
    · intro h8 u hu hu'
      have h9 := h7.1 ⟨u, hu, hu'⟩
      exact h8.elim h9.1 h9.2
    · intro h8
      by_contra h9
      rw [not_or] at h9
      obtain ⟨u, hu, hu'⟩ := h7.2 h9
      exact h8 u hu hu'

/-- The trees for one set of three vertices. -/
noncomputable def row (C y a b c : ℕ) : Bool :=
  Nat.rec (isTree C (Nat.mod y 1606938044258990275541962092341162602522202993782792835301376) a b c)
    (fun p _ ↦ Nat.blt p 12 &&
      (isTree (Nat.lor C (bit p 18)) (Nat.mod y 1606938044258990275541962092341162602522202993782792835301376) a b c &&
      isTree (Nat.lor C (bit p 19)) (Nat.mod (Nat.shiftRight y 200)
        1606938044258990275541962092341162602522202993782792835301376) a b c))
    (Nat.shiftRight y 400)

/-- The trees for all sets of three vertices, given by a function that finds the entry for a set. -/
noncomputable def checkAll (C : ℕ) (g : ℕ → ℕ) : Bool :=
  all 20 fun c ↦ all c fun b ↦ all b fun a ↦
    row C (g (Nat.add (Nat.add (Nat.div (Nat.mul c (Nat.mul (Nat.sub c 1) (Nat.sub c 2))) 6)
      (Nat.div (Nat.mul b (Nat.sub b 1)) 2)) a)) a b c

theorem leafConnected_of_checkAll {C : ℕ} {g : ℕ → ℕ} (h : checkAll C g = true)
    (hC : ∀ u v : Fin 20, u ≠ v → C.testBit (eidx u v) = true → G.Adj u v)
    (hp : ∀ p : Fin 20, p.val < 12 → G.Adj p 18 ∨ G.Adj p 19) : LeafConnected G 3 := by
  refine ⟨by simp, fun X hX ↦ ?_⟩
  -- the three vertices in increasing order
  obtain ⟨a, b, c, hab, hbc, rfl⟩ : ∃ a b c : Fin 20, a < b ∧ b < c ∧ X = {a, b, c} := by
    let e := X.orderEmbOfFin hX
    refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
    ext v
    have h1 := Set.ext_iff.1 (X.range_orderEmbOfFin hX) v
    rw [mem_coe] at h1
    rw [← h1, Set.mem_range]
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [e]
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have h1 := of_all (of_all (of_all h c c.2) b hbc) a hab
  generalize g _ = y at h1
  have hac := hab.trans hbc
  unfold row at h1
  generalize Nat.shiftRight y 400 = q at h1
  cases q with
  | zero => exact exists_tree hab.ne hac.ne h1 hC
  | succ p =>
    simp only [Bool.and_eq_true] at h1
    obtain ⟨h2, h3, h4⟩ := h1
    have h2 : p < 12 := Nat.blt_eq.mp h2
    have hC' : ∀ s : Fin 20, 12 ≤ s.val → G.Adj ⟨p, by omega⟩ s → ∀ u v : Fin 20, u ≠ v →
        (C ||| bit p s).testBit (eidx u v) = true → G.Adj u v := by
      intro s hs hs' u v huv h5
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at h5
      rcases h5 with h5 | h5
      · exact hC u v huv h5
      · rcases eidx_inj (by omega) (fun e ↦ huv (Fin.ext e)) h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
        · rw [← Fin.ext (a := ⟨p, by omega⟩) (b := u) h6, ← Fin.ext h7]
          exact hs'
        · rw [← Fin.ext (a := ⟨p, by omega⟩) (b := v) h6, ← Fin.ext h7]
          exact hs'.symm
    rcases hp ⟨p, by omega⟩ h2 with h5 | h5
    · exact exists_tree hab.ne hac.ne h3 (hC' 18 (by decide) h5)
    · exact exists_tree hab.ne hac.ne h4 (hC' 19 (by decide) h5)

/-- A tree with the given numbers at its leaves. -/
noncomputable def table (l : List ℕ) (i : ℕ) : ℕ :=
  Tree.get (List.rec (.leaf 0) (fun t _ _ ↦ t)
    (Nat.rec (motive := fun _ ↦ List Tree) (List.rec [] (fun y _ ih ↦ .leaf y :: ih) l) (fun _ ih ↦ pairs ih) 11 :
      List Tree)) 1024 i

end Twenty

end LeafConnectedness
