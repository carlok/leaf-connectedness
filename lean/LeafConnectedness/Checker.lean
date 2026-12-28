module

public import LeafConnectedness.Sources

/-!
# Checking a shape in Lean's kernel

`check a cs d core lemmas` evaluates a certificate for the shape with a path on `a` vertices and cycles of lengths
`cs`. The numbers in `core` describe clauses (`Sources.lean`). Those in `lemmas` are clauses that follow from earlier
ones by unit propagation; the last one is empty (`Rup.lean`). If the result is `true`, no graph is admissible for this
shape (`not_admissible_of_check`). The certificates are written by `checks/lean_certificates.py`.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {σ : Shape} {G : SimpleGraph σ.Pos}

/-- The skeleton: the path, the edge between its ends, and the cycles, which start at the vertex `s`. -/
def skeleton (a : ℕ) : List ℕ → ℕ → ℕ
  | [], _ => along 0 (List.range' 1 (a - 1)) ||| bit 0 (a - 1)
  | c :: cs, s => alongTo s (List.range' (s + 1) (c - 1)) s ||| skeleton a cs (s + c)

/-! ### Functions for the kernel

`Fast.clause` is `Src.clause`, written with recursors, which the kernel evaluates faster. -/

namespace Fast

/-- `List.length` -/
noncomputable def len {α : Type} (l : List α) : ℕ := List.rec 0 (fun _ _ n ↦ Nat.succ n) l

theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- `l ++ r` -/
noncomputable def app (l r : List ℕ) : List ℕ := List.rec r (fun u _ ih ↦ u :: ih) l

theorem app_eq (l r : List ℕ) : app l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons u _ ih => exact congrArg (List.cons u) ih

/-- `List.flatten` -/
noncomputable def flat (Cs : List (List ℕ)) : List ℕ := List.rec [] (fun C _ ih ↦ app C ih) Cs

theorem flat_eq (Cs : List (List ℕ)) : flat Cs = Cs.flatten := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih =>
    change app C (flat Cs) = _
    rw [app_eq, ih, List.flatten_cons]

/-- `union` -/
noncomputable def uni (l : List ℕ) : ℕ := List.rec 0 (fun u _ x ↦ Nat.lor (Nat.pow 2 u) x) l

theorem uni_eq (l : List ℕ) : uni l = union l := by
  induction l with
  | nil => rfl
  | cons u l ih => exact congrArg (Nat.lor (2 ^ u)) ih

/-- `along` -/
noncomputable def path (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun _ ↦ 0) (fun v _ ih u ↦ Nat.lor (bit u v) (ih v)) l

theorem path_eq (l : List ℕ) (u : ℕ) : path l u = along u l := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih => exact congrArg (Nat.lor (bit u v)) (ih v)

/-- `alongTo` -/
noncomputable def cyc (w : ℕ) (l : List ℕ) : ℕ → ℕ :=
  List.rec (motive := fun _ ↦ ℕ → ℕ) (fun u ↦ bit u w) (fun v _ ih u ↦ Nat.lor (bit u v) (ih v)) l

theorem cyc_eq (w : ℕ) (l : List ℕ) (u : ℕ) : cyc w l u = alongTo u l w := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih => exact congrArg (Nat.lor (bit u v)) (ih v)

/-- `coverEdges` -/
noncomputable def cover (u : ℕ) (l : List ℕ) (Cs : List (List ℕ)) : ℕ :=
  List.rec (path l u) (fun C _ x ↦ Nat.lor (List.rec (motive := fun _ ↦ ℕ) 0 (fun u l _ ↦ cyc u l u) C) x) Cs

theorem cover_eq (u : ℕ) (l : List ℕ) (Cs : List (List ℕ)) : cover u l Cs = coverEdges (u :: l) Cs := by
  induction Cs with
  | nil => exact path_eq l u
  | cons C Cs ih =>
    have h1 : (List.rec (motive := fun _ ↦ ℕ) 0 (fun u l _ ↦ cyc u l u) C : ℕ) = cycleEdges C := by
      cases C with
      | nil => rfl
      | cons u l => exact cyc_eq u l u
    change Nat.lor (List.rec (motive := fun _ ↦ ℕ) 0 (fun u l _ ↦ cyc u l u) C) (cover u l Cs) = _
    rw [h1, ih]
    rfl

/-- All lists have length at least three. -/
noncomputable def three (Cs : List (List ℕ)) : Bool :=
  List.rec true (fun C _ ih ↦ Bool.rec false ih (Nat.ble 3 (len C))) Cs

theorem three_eq (Cs : List (List ℕ)) : three Cs = Cs.all fun C ↦ Nat.ble 3 C.length := by
  induction Cs with
  | nil => rfl
  | cons C Cs ih =>
    change (Bool.rec false (three Cs) (Nat.ble 3 (len C)) : Bool) = _
    rw [List.all_cons, len_eq, ih]
    cases Nat.ble 3 C.length <;> rfl

/-- `Src.clause` -/
noncomputable def clause (n a : ℕ) (cs : List ℕ) (s : Src) : Option (ℕ × ℕ) :=
  Src.rec (fun v x y z ↦ (Src.deg v x y z).clause n a cs) (fun i p j ↦ (Src.rot i p j).clause n a cs)
    (fun p j ↦ (Src.rev p j).clause n a cs)
    (fun I Cs ↦ (fun P ↦ (fun l ↦
      Bool.rec none (Bool.rec none (Bool.rec none (Bool.rec none (some (0, cover 0 P Cs))
        (Nat.blt (len Cs) (len cs) || (Nat.beq (len Cs) (len cs) && Nat.blt (Nat.succ (Nat.succ (len I))) a)))
        (Nat.beq (uni l) (Nat.sub (Nat.pow 2 n) 1)))
        (Nat.beq (len l) n)) (three Cs)) (0 :: app P (flat Cs))) (app I [a - 1]))
    (fun S Gs ↦ (Src.cut S Gs).clause n a cs) none s

theorem clause_eq (n a : ℕ) (cs : List ℕ) (s : Src) : clause n a cs s = s.clause n a cs := by
  cases s with
  | cov I Cs =>
    change (Bool.rec none (Bool.rec none (Bool.rec none (Bool.rec none (some (0, cover 0 (app I [a - 1]) Cs))
        (Nat.blt (len Cs) (len cs) || (Nat.beq (len Cs) (len cs) && Nat.blt (Nat.succ (Nat.succ (len I))) a)))
        (Nat.beq (uni (0 :: app (app I [a - 1]) (flat Cs))) (Nat.sub (Nat.pow 2 n) 1)))
        (Nat.beq (len (0 :: app (app I [a - 1]) (flat Cs))) n)) (three Cs) : Option (ℕ × ℕ)) = _
    rw [Src.clause, three_eq, cover_eq, len_eq, uni_eq, app_eq, app_eq, flat_eq, len_eq, len_eq, len_eq]
    have h1 : 0 :: (I ++ [a - 1] ++ Cs.flatten) = 0 :: (I ++ [a - 1]) ++ Cs.flatten := rfl
    rw [h1]
    change _ = bif Cs.all (fun C ↦ Nat.ble 3 C.length) && Nat.beq (0 :: (I ++ [a - 1]) ++ Cs.flatten).length n &&
      Nat.beq (union (0 :: (I ++ [a - 1]) ++ Cs.flatten)) (Nat.sub (Nat.pow 2 n) 1) &&
      (Nat.blt Cs.length cs.length || (Nat.beq Cs.length cs.length && Nat.blt (Nat.succ (Nat.succ I.length)) a)) then
      some (0, coverEdges (0 :: (I ++ [a - 1])) Cs) else none
    cases (Cs.all fun C ↦ Nat.ble 3 C.length) <;> cases Nat.beq (0 :: (I ++ [a - 1]) ++ Cs.flatten).length n <;>
      cases Nat.beq (union (0 :: (I ++ [a - 1]) ++ Cs.flatten)) (Nat.sub (Nat.pow 2 n) 1) <;>
      cases (Nat.blt Cs.length cs.length || (Nat.beq Cs.length cs.length && Nat.blt (Nat.succ (Nat.succ I.length)) a)) <;> rfl
  | _ => rfl

/-- At most `k` digits of `x` in base 16, each diminished by one. A digit 0 ends the list. -/
noncomputable def digits (k : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ ↦ ℕ → List ℕ) (fun _ ↦ [])
    (fun _ ih x ↦ Nat.rec [] (fun u _ ↦ u :: ih (Nat.div x 16)) (Nat.mod x 16)) k

/-- At most `r` lists. Each starts with its length plus one. -/
noncomputable def lists (r : ℕ) : ℕ → List (List ℕ) :=
  Nat.rec (motive := fun _ ↦ ℕ → List (List ℕ)) (fun _ ↦ [])
    (fun _ ih x ↦ Nat.rec []
      (fun k _ ↦ digits k (Nat.div x 16) :: ih (Nat.div x (Nat.pow 16 (Nat.succ k)))) (Nat.mod x 16)) r

/-- The description of a clause: the lowest digit gives the family. -/
noncomputable def read (x : ℕ) : Src :=
  Nat.rec (List.rec .bad (fun I Cs _ ↦ .cov I Cs) (lists (Nat.mod (Nat.div x 16) 16) (Nat.div x 256)))
    (fun t _ ↦ Nat.rec (List.rec .bad (fun S Gs _ ↦ .cut S Gs) (lists (Nat.mod (Nat.div x 16) 16) (Nat.div x 256)))
      (fun _ _ ↦ match digits 4 (Nat.div x 16) with
        | [v, x, y, z] => .deg v x y z
        | [i, p, j] => .rot i p j
        | [p, j] => .rev p j
        | _ => .bad) t) (Nat.mod x 16)

/-- The clause with a description, as a set of literals; if it is not valid, a clause that is always true. -/
noncomputable def number (n a : ℕ) (cs : List ℕ) (x : ℕ) : ℕ :=
  Option.rec 79228162514264337593543950337 (fun c ↦ Nat.lor c.1 (Nat.shiftLeft c.2 96)) (clause n a cs (read x))

end Fast

theorem holds_of_sat {M : ℕ → Prop} (hM : ∀ e, M e → e < 96) {c : ℕ × ℕ} (h : Sat M c) :
    Holds M (c.1 ||| c.2 <<< 96) := by
  obtain ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · refine ⟨e, by rw [Nat.testBit_or, h1, Bool.true_or], ?_⟩
    rwa [Lit, ite_eq_left (hM e h2)]
  · refine ⟨e + 96, ?_, ?_⟩
    · rw [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.add_sub_cancel, h1]
      simp
    · rwa [Lit, ite_eq_right (by omega), Nat.add_sub_cancel]

theorem holds_number {M : ℕ → Prop} (hM : ∀ e, M e → e < 96) (n a : ℕ) (cs : List ℕ) (x : ℕ)
    (h : ∀ s c, Src.clause n a cs s = some c → Sat M c) : Holds M (Fast.number n a cs x) := by
  unfold Fast.number
  rw [Fast.clause_eq]
  cases hc : (Fast.read x).clause n a cs with
  | none =>
    by_cases h0 : M 0
    · exact ⟨0, by decide, by rwa [Lit, ite_eq_left (by decide)]⟩
    · exact ⟨96, by decide, by rwa [Lit, ite_eq_right (by decide)]⟩
  | some c => exact holds_of_sat hM (h _ _ hc)

/-- Check a certificate for a shape. It has at most `2 ^ (d + 7)` clauses. The numbers in `core` describe clauses of
the families above, those in `lemmas` are the rows for `run`. -/
noncomputable def check (a : ℕ) (cs : List ℕ) (d : ℕ) (core lemmas : List ℕ) : Bool :=
  (fun n ↦ (fun l ↦ (fun t ↦ Nat.ble n 14 &&
      start (t.read (Nat.pow 2 d)) (run (t.read (Nat.pow 2 d)) (Nat.shiftLeft (skeleton a cs a) 96) lemmas) l 1)
    (Tree.build (Nat.succ d) (Fast.app l
      (List.rec [] (fun x _ ih ↦ Nat.mod x 6277101735386680763835789423207666416102355444464034512896 :: ih) lemmas))))
    (List.rec [] (fun x _ ih ↦ Fast.number n a cs x :: ih) core : List ℕ)) (a + cs.sum)

theorem testBit_along {s m e : ℕ} (h : (along s (List.range' (s + 1) m)).testBit e = true) :
    ∃ i < m, eidx (s + i) (s + i + 1) = e := by
  induction m generalizing s with
  | zero => simp [along] at h
  | succ m ih =>
    rw [List.range'_succ, along, Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, Nat.succ_pos m, h⟩
    · obtain ⟨i, hi, h1⟩ := ih h
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
      rwa [← Nat.add_assoc, Nat.add_right_comm s i 1]

theorem testBit_alongTo {s m w e : ℕ} (h : (alongTo s (List.range' (s + 1) m) w).testBit e = true) :
    (∃ i < m, eidx (s + i) (s + i + 1) = e) ∨ eidx (s + m) w = e := by
  induction m generalizing s with
  | zero =>
    rw [List.range'_zero, alongTo, testBit_bit, decide_eq_true_eq] at h
    exact Or.inr h
  | succ m ih =>
    rw [List.range'_succ, alongTo, Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at h
    rcases h with h | h
    · exact Or.inl ⟨0, Nat.succ_pos m, h⟩
    · rcases ih h with ⟨i, hi, h1⟩ | h1
      · refine Or.inl ⟨i + 1, Nat.succ_lt_succ hi, ?_⟩
        rwa [← Nat.add_assoc, Nat.add_right_comm s i 1]
      · refine Or.inr ?_
        rwa [← Nat.add_assoc, Nat.add_right_comm s m 1]

theorem testBit_skeleton {a : ℕ} {cs : List ℕ} {s e : ℕ} (h : (skeleton a cs s).testBit e = true) :
    (∃ i < a - 1, eidx i (i + 1) = e) ∨ eidx 0 (a - 1) = e ∨
      ∃ i c, cs[i]? = some c ∧ ((∃ j < c - 1, eidx (s + (cs.take i).sum + j) (s + (cs.take i).sum + j + 1) = e) ∨
        eidx (s + (cs.take i).sum + (c - 1)) (s + (cs.take i).sum) = e) := by
  induction cs generalizing s with
  | nil =>
    rw [skeleton, Nat.testBit_or, Bool.or_eq_true, testBit_bit, decide_eq_true_eq] at h
    refine h.imp (fun h ↦ ?_) Or.inl
    obtain ⟨i, hi, h1⟩ := testBit_along (s := 0) h
    rw [Nat.zero_add] at h1
    exact ⟨i, hi, h1⟩
  | cons c cs ih =>
    rw [skeleton, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact Or.inr (Or.inr ⟨0, c, rfl, by simpa using testBit_alongTo h⟩)
    · refine (ih h).imp id (Or.imp id ?_)
      rintro ⟨i, c', h1, h2⟩
      refine ⟨i + 1, c', by simpa using h1, ?_⟩
      rwa [List.take_succ_cons, List.sum_cons, ← Nat.add_assoc]

theorem present_skeleton (h : Admissible σ G) (e : ℕ) (he : (skeleton (σ.a + 2) σ.lens (σ.a + 2)).testBit e = true) :
    Present σ G e := by
  have hord := σ.order_eq
  rcases testBit_skeleton he with ⟨i, hi, rfl⟩ | rfl | ⟨i, c, hi, h1⟩
  · have hi : i < σ.a + 1 := hi
    refine present_of_adj (by omega) (by omega) ?_
    have h1 := h.clause_S_path ⟨i, hi⟩
    rwa [← σ.vt_inl, ← σ.vt_inl] at h1
  · refine present_of_adj (by omega) (by omega) ?_
    have h1 := h.clause_S_ends
    rwa [← σ.vt_inl, ← σ.vt_inl] at h1
  · obtain ⟨hik, rfl⟩ := σ.lens_getElem? i c hi
    rcases h1 with ⟨j, hj, rfl⟩ | rfl
    · have hj : j < σ.c ⟨i, hik⟩ + 2 := hj
      have h1 := h.clause_S_cycle ⟨i, hik⟩ ⟨j, by omega⟩
      have h2 : ((⟨j, by omega⟩ : Fin (σ.c ⟨i, hik⟩ + 3)) + 1).val = j + 1 := by
        rw [Fin.val_add_one_of_lt (by rw [Fin.lt_def]; exact hj)]
      have h3 := σ.inr_lt ⟨i, hik⟩ ⟨j, by omega⟩
      have h4 := σ.inr_lt ⟨i, hik⟩ (⟨j, by omega⟩ + 1)
      rw [← σ.vt_inr, ← σ.vt_inr] at h1
      rw [h2] at h1 h4
      exact present_of_adj h3 h4 h1
    · have h1 := h.clause_S_cycle ⟨i, hik⟩ (Fin.last _)
      rw [Fin.last_add_one] at h1
      have h3 := σ.inr_lt ⟨i, hik⟩ (Fin.last _)
      have h4 := σ.inr_lt ⟨i, hik⟩ 0
      rw [← σ.vt_inr, ← σ.vt_inr] at h1
      exact present_of_adj h3 h4 h1

theorem present_lt (hn : σ.order ≤ 14) {e : ℕ} (h : Present σ G e) : e < 96 := by
  obtain ⟨u, v, hu, hv, rfl, h⟩ := h
  have h1 : ∀ {u v : ℕ}, u < v → v < 14 → eidx u v < 96 := by
    intro u v huv hv
    rw [eidx_of_lt huv]
    have h2 : v * (v - 1) / 2 ≤ 13 * 12 / 2 := Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    omega
  have h2 : u ≠ v := fun e ↦ h.ne (by rw [e])
  rcases Nat.lt_or_gt_of_ne h2 with h3 | h3
  · exact h1 h3 (by omega)
  · rw [eidx_comm h2]
    exact h1 h3 (by omega)

/-- **If the check succeeds, no graph is admissible for the shape.** -/
theorem not_admissible_of_check {d : ℕ} {core lemmas : List ℕ}
    (hc : check (σ.a + 2) σ.lens d core lemmas = true) : ¬ Admissible σ G := by
  intro h
  rw [check, σ.order_eq] at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hn, hc⟩ := hc
  have hn := Nat.le_of_ble_eq_true hn
  refine start_sound (M := Present σ G) (fun i ht h1 ↦ run_sound (fun j hj ↦ ?_) lemmas i ht h1) _ ?_ 0
    (fun j hj ↦ absurd hj (Nat.not_lt_zero j)) hc
  · change ((skeleton (σ.a + 2) σ.lens (σ.a + 2)) <<< 96).testBit j = true at hj
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hj
    rw [Lit, ite_eq_right (by omega), not_not]
    exact present_skeleton h _ hj.2
  · clear hc
    intro c hc
    induction core with
    | nil => exact absurd hc List.not_mem_nil
    | cons x core ih =>
      rcases List.mem_cons.1 hc with rfl | hc
      · exact holds_number (fun e ↦ present_lt hn) _ _ _ _ fun s c ↦ s.sat h c
      · exact ih hc

end LeafConnectedness
