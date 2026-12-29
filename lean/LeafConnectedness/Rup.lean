module

public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size

/-!
# Unit propagation on numbers

A statement `M : ℕ → Prop` is described by clauses. The literal `j < 96` says that `M j` holds, the literal `96 + j`
that it does not. A clause is a set of literals below 192, given by the bits of a number; it says that one of them is
true. `run` checks a list of clauses, each of which follows from earlier ones by unit propagation along given hints.
If the empty clause is among them, there is no such `M` (`run_sound`).

All of this is evaluated by Lean's kernel. The functions are therefore written with recursors and with the
operations on numbers that the kernel implements, which makes them much faster there.
-/

@[expose] public section

namespace LeafConnectedness

/-- The literal with number `j`. -/
def Lit (M : ℕ → Prop) (j : ℕ) : Prop := if j < 96 then M j else ¬ M (j - 96)

/-- One of the literals of the clause is true. -/
def Holds (M : ℕ → Prop) (c : ℕ) : Prop := ∃ j, c.testBit j = true ∧ Lit M j

/-- The elements of `x` that are not in `y`. -/
def without (x y : ℕ) : ℕ := Nat.xor x (Nat.land x y)

theorem testBit_without (x y j : ℕ) : (without x y).testBit j = (x.testBit j && !y.testBit j) := by
  change (x ^^^ (x &&& y)).testBit j = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases x.testBit j <;> cases y.testBit j <;> rfl

theorem without_le (x y : ℕ) : without x y ≤ x := by
  refine Nat.le_of_testBit fun j hj ↦ ?_
  rw [testBit_without, Bool.and_eq_true] at hj
  exact hj.1

/-- For a set of one literal: the set of the opposite literal. The empty set goes to itself. -/
def opposite (r : ℕ) : ℕ := Nat.mod (Nat.mul r 79228162514264337593543950336) 6277101735386680763835789423207666416102355444464034512895

theorem opposite_two_pow {j : ℕ} (hj : j < 192) :
    opposite (2 ^ j) = if j < 96 then 2 ^ (j + 96) else 2 ^ (j - 96) := by
  change 2 ^ j * 2 ^ 96 % (2 ^ 192 - 1) = _
  rw [← Nat.pow_add]
  have h1 : ∀ i < 192, 2 ^ i % (2 ^ 192 - 1) = 2 ^ i := by
    intro i hi
    refine Nat.mod_eq_of_lt ?_
    have h2 : 2 ^ i ≤ 2 ^ 191 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.lt_of_le_of_lt h2 (by decide)
  split
  · exact h1 _ (by omega)
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 96 := ⟨j - 96, by omega⟩
    rw [Nat.add_sub_cancel, Nat.add_assoc, Nat.pow_add, Nat.mul_mod, show 2 ^ (96 + 96) % (2 ^ 192 - 1) = 1 by decide,
      Nat.mul_one, Nat.mod_mod, h1 i (by omega)]

theorem exists_two_pow {r : ℕ} (h0 : r ≠ 0) (h : r &&& (r - 1) = 0) : ∃ k, r = 2 ^ k := by
  refine ⟨r.log2, ?_⟩
  have h1 : 2 ^ r.log2 ≤ r := Nat.log2_self_le h0
  have h2 : r < 2 ^ (r.log2 + 1) := Nat.lt_log2_self
  by_contra hne
  have h3 : r.testBit r.log2 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h1 h2
  have h4 : (r - 1).testBit r.log2 = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
  have h5 := congrArg (fun z ↦ z.testBit r.log2) h
  simp only [Nat.testBit_and, h3, h4, Nat.zero_testBit] at h5
  exact absurd h5 (by decide)

/-- If the only literal of `r` is true, then the literal of `opposite r` is false. -/
theorem not_lit_opposite {M : ℕ → Prop} {r i j : ℕ} (h : r &&& (r - 1) = 0) (hr : r < 2 ^ 192)
    (hi : r.testBit i = true) (hi' : Lit M i) (hj : (opposite r).testBit j = true) : ¬ Lit M j := by
  have h0 : r ≠ 0 := by
    rintro rfl
    rw [Nat.zero_testBit] at hi
    exact Bool.false_ne_true hi
  obtain ⟨k, rfl⟩ := exists_two_pow h0 h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hi
  subst hi
  have hk : k < 192 := (Nat.pow_lt_pow_iff_right (by decide)).1 hr
  rw [opposite_two_pow hk] at hj
  unfold Lit at hi' ⊢
  split at hj <;> rw [Nat.testBit_two_pow, decide_eq_true_eq] at hj <;> subst hj
  · rename_i h1
    rw [ite_eq_left h1] at hi'
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    exact not_not_intro hi'
  · rename_i h1
    rw [ite_eq_right h1] at hi'
    rwa [ite_eq_left (by omega)]

/-- Unit propagation along `k` hints, the digits of `x` in base 65536. A hint `h + 1` refers to the clause `g h`, and
`h` must be less than `i`. The literals in `S` are known to be false. The bits of `b` record errors, and `r` is what
remained of the previous clause without the false literals; nothing must remain of the last one. -/
noncomputable def rup (g : ℕ → ℕ) (i k : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → ℕ → Bool) (fun _ _ b r ↦ Nat.beq (Nat.lor b r) 0)
    (fun _ ih x S b _ ↦ Nat.rec (motive := fun _ ↦ Bool) false
      (fun h _ ↦ (fun r ↦ ih (Nat.div x 65536) (Nat.lor S (opposite r))
          (Nat.lor b (Nat.lor (Nat.sub (Nat.succ h) i) (Nat.land r (Nat.sub r 1)))) r) (without (g h) S))
      (Nat.mod x 65536)) k

/-- The clauses with numbers below `i` hold. -/
def Known (M : ℕ → Prop) (g : ℕ → ℕ) (i : ℕ) : Prop := ∀ j < i, Holds M (g j) ∧ g j < 2 ^ 192

theorem or_eq_zero {x y : ℕ} (h : x ||| y = 0) : x = 0 ∧ y = 0 := by
  constructor <;> refine Nat.eq_of_testBit_eq fun j ↦ ?_ <;> have h1 := congrArg (fun z ↦ z.testBit j) h <;>
    simp only [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at h1 ⊢
  exacts [h1.1, h1.2]

theorem rup_errors {g : ℕ → ℕ} {i : ℕ} (k : ℕ) : ∀ x S b r : ℕ, rup g i k x S b r = true → b = 0 := by
  induction k with
  | zero => exact fun x S b r h ↦ (or_eq_zero (Nat.eq_of_beq_eq_true h)).1
  | succ k ih =>
    intro x S b r h
    change Nat.rec (motive := fun _ ↦ Bool) false (fun h _ ↦ rup g i k _ _ (b ||| _) _) (Nat.mod x 65536) = true at h
    generalize Nat.mod x 65536 = d at h
    cases d with
    | zero => exact absurd h Bool.false_ne_true
    | succ d => exact (or_eq_zero (ih _ _ _ _ h)).1

theorem rup_sound {M : ℕ → Prop} {g : ℕ → ℕ} {i : ℕ} (hg : Known M g i) (k : ℕ) :
    ∀ x S b r : ℕ, (∀ j, S.testBit j = true → ¬ Lit M j) → r ≠ 0 → rup g i k x S b r = true → False := by
  induction k with
  | zero => exact fun x S b r _ hr h ↦ hr (or_eq_zero (Nat.eq_of_beq_eq_true h)).2
  | succ k ih =>
    intro x S b r hS _ h
    change Nat.rec (motive := fun _ ↦ Bool) false (fun h _ ↦ rup g i k (Nat.div x 65536)
      (S ||| opposite (without (g h) S)) (b ||| ((h + 1 - i) ||| (without (g h) S &&& (without (g h) S - 1))))
      (without (g h) S)) (Nat.mod x 65536) = true at h
    generalize Nat.mod x 65536 = d at h
    cases d with
    | zero => exact Bool.false_ne_true h
    | succ d =>
      simp only at h
      obtain ⟨h1, h2⟩ := or_eq_zero (or_eq_zero (rup_errors k _ _ _ _ h)).2
      obtain ⟨⟨j, hj, hj'⟩, h3⟩ := hg d (by omega)
      have h4 := Nat.lt_of_le_of_lt (without_le (g d) S) h3
      have h5 : (without (g d) S).testBit j = true := by
        rw [testBit_without, hj, Bool.true_and, Bool.not_eq_true']
        by_contra h5
        exact hS j (Bool.not_eq_false _ ▸ h5) hj'
      refine ih _ _ _ _ (fun e he ↦ ?_) (fun h0 ↦ ?_) h
      · rw [Nat.testBit_or, Bool.or_eq_true] at he
        exact he.elim (hS e) (not_lit_opposite h2 h4 h5 hj')
      · rw [h0, Nat.zero_testBit] at h5
        exact Bool.false_ne_true h5

/-- A row is `c + 2^192 * (k + 2^16 * x)`: the clause `c`, and `k` hints with the digits of `x`. With the argument
`i + 1`, the rows describe the clauses from number `i` on. The literals in `K` are known to be false. True if the empty
clause is reached. -/
noncomputable def run (g : ℕ → ℕ) (K : ℕ) (rows : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ false)
    (fun x _ ih j ↦ Nat.rec (motive := fun _ ↦ Bool) false
      (fun i _ ↦ (fun c y ↦ Bool.rec false
          (Bool.rec false (Bool.rec (ih (Nat.succ (Nat.succ i))) true (Nat.beq c 0))
            (rup g i (Nat.mod y 65536) (Nat.div y 65536) (Nat.lor c K) 0 1))
          (Nat.beq (g i) c))
        (Nat.mod x 6277101735386680763835789423207666416102355444464034512896)
        (Nat.div x 6277101735386680763835789423207666416102355444464034512896)) j) rows

theorem Known.succ {M : ℕ → Prop} {g : ℕ → ℕ} {i c : ℕ} (h : Known M g i) (hc : Nat.beq (g i) c = true)
    (h1 : Holds M c) (h2 : c < 2 ^ 192) : Known M g (i + 1) := by
  intro j hj
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · exact h j hj
  · rw [Nat.eq_of_beq_eq_true hc]
    exact ⟨h1, h2⟩

theorem run_sound {M : ℕ → Prop} {g : ℕ → ℕ} {K : ℕ} (hK : ∀ j, K.testBit j = true → ¬ Lit M j) (rows : List ℕ) :
    ∀ i, Known M g i → run g K rows (i + 1) = true → False := by
  induction rows with
  | nil => exact fun _ _ h ↦ Bool.false_ne_true h
  | cons x rows ih =>
    intro i ht h
    change Bool.rec false
        (Bool.rec false (Bool.rec (run g K rows (i + 1 + 1)) true
            (Nat.beq (Nat.mod x 6277101735386680763835789423207666416102355444464034512896) 0))
          (rup g i _ _ (Nat.lor (Nat.mod x 6277101735386680763835789423207666416102355444464034512896) K) 0 1))
        (Nat.beq (g i) (Nat.mod x 6277101735386680763835789423207666416102355444464034512896)) = true at h
    have hc : Nat.mod x 6277101735386680763835789423207666416102355444464034512896 < 2 ^ 192 :=
      Nat.mod_lt _ (by decide)
    generalize Nat.mod x 6277101735386680763835789423207666416102355444464034512896 = c at h hc
    cases h1 : Nat.beq (g i) c <;> rw [h1] at h
    · exact Bool.false_ne_true h
    generalize h2 : rup g i _ _ (Nat.lor c K) 0 1 = b at h
    cases b
    · exact Bool.false_ne_true h
    have h3 : Holds M c := by
      by_contra hno
      refine rup_sound ht _ _ _ _ _ (fun j hj ↦ ?_) Nat.one_ne_zero h2
      change (c ||| K).testBit j = true at hj
      rw [Nat.testBit_or, Bool.or_eq_true] at hj
      exact hj.elim (fun hj hj' ↦ hno ⟨j, hj, hj'⟩) (hK j)
    cases h4 : Nat.beq c 0 <;> rw [h4] at h
    · exact ih _ (ht.succ h1 h3 hc) h
    · obtain ⟨j, hj, -⟩ := h3
      rw [Nat.eq_of_beq_eq_true h4, Nat.zero_testBit] at hj
      exact Bool.false_ne_true hj

/-- Check the clauses from number `i` on, with the argument `i + 1`, against a list, and go on with `rest`. -/
noncomputable def start (g : ℕ → ℕ) (rest : ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) rest
    (fun c _ ih j ↦ Nat.rec (motive := fun _ ↦ Bool) false
      (fun i _ ↦ Bool.rec false (Bool.rec false (ih (Nat.succ (Nat.succ i)))
          (Nat.blt c 6277101735386680763835789423207666416102355444464034512896))
        (Nat.beq (g i) c)) j) l

theorem start_sound {M : ℕ → Prop} {g : ℕ → ℕ} {rest : ℕ → Bool}
    (hrest : ∀ i, Known M g i → rest (i + 1) = true → False) (l : List ℕ) (hl : ∀ c ∈ l, Holds M c) :
    ∀ i, Known M g i → start g rest l (i + 1) = true → False := by
  induction l with
  | nil => exact hrest
  | cons c l ih =>
    intro i ht h
    change Bool.rec false (Bool.rec false (start g rest l (i + 1 + 1))
          (Nat.blt c 6277101735386680763835789423207666416102355444464034512896))
        (Nat.beq (g i) c) = true at h
    cases h1 : Nat.beq (g i) c <;> rw [h1] at h
    · exact Bool.false_ne_true h
    cases h2 : Nat.blt c 6277101735386680763835789423207666416102355444464034512896 <;> rw [h2] at h
    · exact Bool.false_ne_true h
    exact ih (fun c hc ↦ hl c (List.mem_cons_of_mem _ hc)) _
      (ht.succ h1 (hl c List.mem_cons_self) (Nat.blt_eq.mp h2)) h

/-! ### Reading clauses by their number

Nothing has to be proved about this part: `start` and `run` compare what is read with the clauses. -/

set_option genCtorIdx false in
/-- A binary tree with numbers at the leaves. -/
inductive Tree
  | leaf (c : ℕ)
  | node (l r : Tree)

/-- The leaf with number `i` of a tree whose left part has `s` leaves. -/
noncomputable def Tree.get (t : Tree) : ℕ → ℕ → ℕ :=
  Tree.rec (motive := fun _ ↦ ℕ → ℕ → ℕ) (fun c _ _ ↦ c)
    (fun _ _ l r s i ↦ Bool.rec (l (Nat.div s 2) i) (r (Nat.div s 2) (Nat.sub i s)) (Nat.ble s i)) t

/-- Combine neighbours in a list of trees. The last one is repeated if it has none. -/
noncomputable def pairs (l : List Tree) : List Tree :=
  List.rec (motive := fun _ ↦ Option Tree → List Tree)
    (fun o ↦ Option.rec [] (fun t ↦ [t.node t]) o)
    (fun t _ ih o ↦ Option.rec (ih (some t)) (fun u ↦ u.node t :: ih none) o) l none

/-- Pack 64 clauses in one number each. The arguments are the number of clauses that fit in the current number, the
position of the next one, and the current number. -/
noncomputable def packs (l : List ℕ) : ℕ → ℕ → ℕ → List Tree :=
  List.rec (motive := fun _ ↦ ℕ → ℕ → ℕ → List Tree) (fun _ _ a ↦ [.leaf a])
    (fun c _ ih n p a ↦ Nat.rec (.leaf a :: ih 63 192 c)
      (fun m _ ↦ ih m (Nat.add p 192) (Nat.lor a (Nat.shiftLeft c p))) n) l

/-- A tree with `2 ^ d` leaves that contains the clauses. -/
noncomputable def Tree.build (d : ℕ) (l : List ℕ) : Tree :=
  List.rec (.leaf 0) (fun t _ _ ↦ t)
    (Nat.rec (motive := fun _ ↦ List Tree) (packs l 64 0 0) (fun _ ih ↦ pairs ih) d : List Tree)

/-- The clause with number `i`. -/
noncomputable def Tree.read (t : Tree) (s i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (Nat.rec (t.get s 0) (fun q _ ↦ t.get s (Nat.succ q)) (Nat.div i 64))
    (Nat.mul 192 (Nat.mod i 64))) 6277101735386680763835789423207666416102355444464034512896

end LeafConnectedness
