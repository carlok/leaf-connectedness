module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Nat.Choose.Basic
public import LeafConnectedness.Clauses
public import LeafConnectedness.ListCover
public import LeafConnectedness.Rup
public import LeafConnectedness.Tough

/-!
# Clauses from short descriptions

`Src` describes a clause of one of the families in `Clauses.lean`: a vertex and three others, a smaller cover, a vertex
cut, and so on. `Src.clause` checks the description and computes the clause, as two sets of edges. `Src.sat` says that
every clause obtained in this way holds in every admissible graph.

The vertices have the numbers `0, …, n - 1`: first the path, then the cycles, one after the other. The edge
between `u < v` has the number `v * (v - 1) / 2 + u`. A set of edges is given by the bits of a number.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

/-! ### Sets of edges as numbers -/

/-- The number of an edge. -/
def eidx (u v : ℕ) : ℕ := bif Nat.blt u v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v

/-- The set that consists of one edge. -/
def bit (u v : ℕ) : ℕ := 2 ^ eidx u v

/-- All edges between two lists of vertices. -/
def star (us vs : List ℕ) : ℕ := us.foldr (fun u x ↦ vs.foldr (fun v y ↦ bit u v ||| y) x) 0

/-- The edges along `u :: l`. -/
def along : ℕ → List ℕ → ℕ
  | _, [] => 0
  | u, v :: l => bit u v ||| along v l

/-- The edges along `u :: l`, and from its last vertex to `w`. -/
def alongTo : ℕ → List ℕ → ℕ → ℕ
  | u, [], w => bit u w
  | u, v :: l, w => bit u v ||| alongTo v l w

/-- All edges between different lists. -/
def stars : List (List ℕ) → ℕ
  | [] => 0
  | g :: gs => star g gs.flatten ||| stars gs

/-- The set of the entries of a list. -/
def union (l : List ℕ) : ℕ := l.foldr (fun u x ↦ 2 ^ u ||| x) 0

theorem testBit_bit (u v e : ℕ) : (bit u v).testBit e = decide (eidx u v = e) := Nat.testBit_two_pow

theorem eidx_comm {u v : ℕ} (h : u ≠ v) : eidx u v = eidx v u := by
  unfold eidx
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · rw [Nat.blt_eq.mpr h1]
    have h2 : Nat.blt v u = false := by
      rw [Bool.eq_false_iff]
      intro h3
      exact absurd (Nat.blt_eq.mp h3) (by omega)
    rw [h2]
    rfl
  · rw [Nat.blt_eq.mpr h1]
    have h2 : Nat.blt u v = false := by
      rw [Bool.eq_false_iff]
      intro h3
      exact absurd (Nat.blt_eq.mp h3) (by omega)
    rw [h2]
    rfl

theorem eidx_of_lt {u v : ℕ} (h : u < v) : eidx u v = v * (v - 1) / 2 + u := by
  unfold eidx
  rw [Nat.blt_eq.mpr h]
  rfl

theorem triangle_mono {b d : ℕ} (h : b < d) : b * (b - 1) / 2 + b ≤ d * (d - 1) / 2 := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [Nat.triangle_succ]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 h) with h1 | rfl
    · have := ih h1
      omega
    · exact le_rfl

theorem eidx_inj_of_lt {a b c d : ℕ} (h1 : a < b) (h2 : c < d) (h : eidx a b = eidx c d) : a = c ∧ b = d := by
  rw [eidx_of_lt h1, eidx_of_lt h2] at h
  rcases lt_trichotomy b d with h3 | rfl | h3
  · have := triangle_mono h3
    omega
  · omega
  · have := triangle_mono h3
    omega

theorem eidx_inj {a b c d : ℕ} (h1 : a ≠ b) (h2 : c ≠ d) (h : eidx a b = eidx c d) :
    a = c ∧ b = d ∨ a = d ∧ b = c := by
  rcases Nat.lt_or_gt_of_ne h1 with h3 | h3 <;> rcases Nat.lt_or_gt_of_ne h2 with h4 | h4
  · exact Or.inl (eidx_inj_of_lt h3 h4 h)
  · rw [eidx_comm h2] at h
    exact Or.inr (eidx_inj_of_lt h3 h4 h)
  · rw [eidx_comm h1] at h
    have := eidx_inj_of_lt h3 h4 h
    exact Or.inr ⟨this.2, this.1⟩
  · rw [eidx_comm h1, eidx_comm h2] at h
    have := eidx_inj_of_lt h3 h4 h
    exact Or.inl ⟨this.2, this.1⟩

theorem testBit_star {us vs : List ℕ} {u v : ℕ} (hu : u ∈ us) (hv : v ∈ vs) :
    (star us vs).testBit (eidx u v) = true := by
  have h1 : ∀ (vs : List ℕ) (x : ℕ), v ∈ vs ∨ x.testBit (eidx u v) = true →
      (vs.foldr (fun v y ↦ bit u v ||| y) x).testBit (eidx u v) = true := by
    intro vs x
    induction vs with
    | nil => exact fun h ↦ h.elim (fun h ↦ absurd h List.not_mem_nil) id
    | cons w vs ih =>
      intro h
      rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl (by rw [testBit_bit]; simp)
        · exact Or.inr (ih (Or.inl h))
      · exact Or.inr (ih (Or.inr h))
  have h2 : ∀ (u' : ℕ) (vs : List ℕ) (x : ℕ), x.testBit (eidx u v) = true →
      (vs.foldr (fun v y ↦ bit u' v ||| y) x).testBit (eidx u v) = true := by
    intro u' vs x h
    induction vs with
    | nil => exact h
    | cons w vs ih => rw [List.foldr_cons, Nat.testBit_or, ih, Bool.or_true]
  unfold star
  induction us with
  | nil => exact absurd hu List.not_mem_nil
  | cons w us ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h1 vs _ (Or.inl hv)
    · exact h2 w vs _ (ih hu)

theorem testBit_stars {Gs : List (List ℕ)} {i j : ℕ} (hij : i < j) (hj : j < Gs.length) {u v : ℕ}
    (hu : u ∈ Gs[i]) (hv : v ∈ Gs[j]) : (stars Gs).testBit (eidx u v) = true := by
  induction Gs generalizing i j with
  | nil => exact absurd hj (by simp)
  | cons g gs ih =>
    rw [stars, Nat.testBit_or, Bool.or_eq_true]
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    cases i with
    | zero => exact Or.inl (testBit_star hu (List.mem_flatten.2 ⟨_, List.getElem_mem _, hv⟩))
    | succ i => exact Or.inr (ih (Nat.lt_of_succ_lt_succ hij) (Nat.lt_of_succ_lt_succ hj) hu hv)

theorem testBit_union (l : List ℕ) (i : ℕ) : (union l).testBit i = true ↔ i ∈ l := by
  unfold union
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq,
      List.mem_cons, eq_comm]

/-- A list of `n` numbers with union `{0, …, n - 1}`. -/
theorem nodup_of_union {l : List ℕ} {n : ℕ} (h1 : union l = 2 ^ n - 1) (h2 : l.length = n) :
    l.Nodup ∧ ∀ i, i ∈ l ↔ i < n := by
  have h3 : ∀ i, i ∈ l ↔ i < n := fun i ↦ by
    rw [← testBit_union, h1, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  refine ⟨?_, h3⟩
  rw [← List.dedup_eq_self]
  refine (List.dedup_sublist l).eq_of_length ?_
  rw [← List.card_toFinset, h2]
  have h4 : l.toFinset = Finset.range n := by
    ext i
    rw [List.mem_toFinset, h3, Finset.mem_range]
  rw [h4, Finset.card_range]

/-! ### The vertices of a shape -/

namespace Shape

variable (σ : Shape)

/-- The numbers of the vertices. -/
def lab : σ.Pos ≃ Fin σ.order :=
  ((Equiv.refl _).sumCongr finSigmaFinEquiv).trans finSumFinEquiv

/-- The vertex with number `u`. -/
def vt (u : ℕ) : σ.Pos := if h : u < σ.order then σ.lab.symm ⟨u, h⟩ else .inl 0

/-- The lengths of the cycles. -/
def lens : List ℕ := List.ofFn fun i ↦ σ.c i + 3

theorem order_eq : σ.a + 2 + σ.lens.sum = σ.order := by
  rw [lens, List.sum_ofFn, order]

theorem vt_lab (p : σ.Pos) : σ.vt (σ.lab p).val = p := by
  unfold vt
  rw [dite_eq_left (σ.lab p).2]
  exact σ.lab.symm_apply_apply p

theorem lab_vt {u : ℕ} (h : u < σ.order) : (σ.lab (σ.vt u)).val = u := by
  unfold vt
  rw [dite_eq_left h, Equiv.apply_symm_apply]

theorem vt_inj {u v : ℕ} (hu : u < σ.order) (hv : v < σ.order) (h : σ.vt u = σ.vt v) : u = v := by
  rw [← σ.lab_vt hu, ← σ.lab_vt hv, h]

theorem vt_inl (i : Fin (σ.a + 2)) : σ.vt i.val = .inl i := by
  have h : (σ.lab (.inl i)).val = i.val := rfl
  rw [← h, vt_lab]

theorem lab_inr (i : Fin σ.k) (j : Fin (σ.c i + 3)) :
    (σ.lab (.inr ⟨i, j⟩)).val = σ.a + 2 + (σ.lens.take i.val).sum + j.val := by
  change (finSumFinEquiv (Sum.inr (finSigmaFinEquiv (⟨i, j⟩ : Σ i : Fin σ.k, Fin (σ.c i + 3)))) :
    Fin (σ.a + 2 + _)).val = _
  rw [finSumFinEquiv_apply_right, Fin.val_natAdd, finSigmaFinEquiv_apply, ← add_assoc, lens,
    ← Fin.ofFn_take_eq_take_ofFn i.2.le, List.sum_ofFn]
  rfl

theorem inr_lt (i : Fin σ.k) (j : Fin (σ.c i + 3)) : σ.a + 2 + (σ.lens.take i.val).sum + j.val < σ.order :=
  σ.lab_inr i j ▸ (σ.lab (.inr ⟨i, j⟩)).2

theorem vt_inr (i : Fin σ.k) (j : Fin (σ.c i + 3)) :
    σ.vt (σ.a + 2 + (σ.lens.take i.val).sum + j.val) = .inr ⟨i, j⟩ := by
  rw [← σ.lab_inr i j, vt_lab]

theorem lens_getElem? (i : ℕ) (c : ℕ) (h : σ.lens[i]? = some c) : ∃ hi : i < σ.k, σ.c ⟨i, hi⟩ + 3 = c := by
  obtain ⟨hi, h1⟩ := List.getElem?_eq_some_iff.1 h
  have hi' : i < σ.k := by simpa [lens] using hi
  refine ⟨hi', ?_⟩
  rw [← h1]
  simp [lens]

theorem lens_length : σ.lens.length = σ.k := by simp [lens]

end Shape

/-! ### Clauses that hold in an admissible graph -/

/-- An element of the first set is present, or an element of the second set is absent. -/
def Sat (M : ℕ → Prop) (c : ℕ × ℕ) : Prop :=
  ∃ e, c.1.testBit e = true ∧ M e ∨ c.2.testBit e = true ∧ ¬ M e

set_option genCtorIdx false in
/-- Where a clause comes from. The families are those of `Clauses.lean`; `cut` is a clause `N` for three vertices of `S`,
given by a vertex cut `S` and the parts that remain. -/
inductive Src
  | deg (v x y z : ℕ)
  | rot (i p j : ℕ)
  | rev (p j : ℕ)
  /-- the inner vertices of a path from the first to the last vertex, and cycles -/
  | cov (I : List ℕ) (Cs : List (List ℕ))
  | cut (S : List ℕ) (Gs : List (List ℕ))
  | bad

/-- The edges of a path. -/
def pathEdges : List ℕ → ℕ
  | [] => 0
  | u :: l => along u l

/-- The edges of a cycle. -/
def cycleEdges : List ℕ → ℕ
  | [] => 0
  | u :: l => alongTo u l u

/-- The edges of a path and cycles. -/
def coverEdges (P : List ℕ) (Cs : List (List ℕ)) : ℕ :=
  Cs.foldr (fun C x ↦ cycleEdges C ||| x) (pathEdges P)

/-- The clause, if it is of one of the families for the shape with path length `a` and cycle lengths `cs`. -/
def Src.clause (n a : ℕ) (cs : List ℕ) : Src → Option (ℕ × ℕ)
  | deg v x y z =>
    bif Nat.blt v n && !(Nat.beq x v || Nat.beq y v || Nat.beq z v) then
      some (without (star [v] ((List.range n).filter fun u ↦ !Nat.beq u v)) (bit v x ||| (bit v y ||| bit v z)), 0)
    else none
  | rot i p j =>
    match cs[i]? with
    | none => none
    | some c =>
      bif Nat.blt p a && Nat.blt j c then
        some (star (List.range p) (List.range' (a + (cs.take i).sum) c) ||| bit p (a + (cs.take i).sum),
          bit p (a + (cs.take i).sum + j))
      else none
  | rev p j =>
    match cs with
    | [] => none
    | c :: _ =>
      bif Nat.blt p a && Nat.blt j c then
        some (star (List.range (p + 1)) (List.range' a c), bit (a - 1 - p) (a + j))
      else none
  | cov I Cs =>
    bif Cs.all (fun C ↦ Nat.ble 3 C.length) && Nat.beq (0 :: (I ++ [a - 1]) ++ Cs.flatten).length n &&
      Nat.beq (union (0 :: (I ++ [a - 1]) ++ Cs.flatten)) (2 ^ n - 1) &&
      (Nat.blt Cs.length cs.length || (Nat.beq Cs.length cs.length && Nat.blt (I.length + 2) a)) then
      some (0, coverEdges (0 :: (I ++ [a - 1])) Cs)
    else none
  | cut S Gs =>
    bif Nat.beq (S ++ Gs.flatten).length n && Nat.beq (union (S ++ Gs.flatten)) (2 ^ n - 1) &&
      Gs.all (fun g ↦ Nat.ble 1 g.length) &&
      ((Nat.beq S.length 3 && Nat.ble 2 Gs.length) || (Nat.ble 4 S.length && Nat.ble S.length Gs.length)) then
      some (stars Gs, 0)
    else none
  | bad => none

section Sound

variable {σ : Shape} {G : SimpleGraph σ.Pos}

/-- The edge with number `e` is present in `G`. -/
def Present (σ : Shape) (G : SimpleGraph σ.Pos) (e : ℕ) : Prop :=
  ∃ u v, u < σ.order ∧ v < σ.order ∧ eidx u v = e ∧ G.Adj (σ.vt u) (σ.vt v)

theorem present_of_adj {u v : ℕ} (hu : u < σ.order) (hv : v < σ.order) (h : G.Adj (σ.vt u) (σ.vt v)) :
    Present σ G (eidx u v) := ⟨u, v, hu, hv, rfl, h⟩

theorem adj_of_present {u v : ℕ} (huv : u ≠ v) (h : Present σ G (eidx u v)) :
    G.Adj (σ.vt u) (σ.vt v) := by
  obtain ⟨u', v', hu', hv', h1, h2⟩ := h
  have h3 : u' ≠ v' := fun e ↦ h2.ne (by rw [e])
  rcases eidx_inj h3 huv h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h2
  · exact h2.symm

theorem isChain_of_along {u : ℕ} {l : List ℕ} (hnd : (u :: l).Nodup)
    (h : ∀ e, (along u l).testBit e = true → Present σ G e) :
    ((u :: l).map σ.vt).IsChain G.Adj := by
  induction l generalizing u with
  | nil => simp
  | cons v l ih =>
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    have h1 : u ≠ v := fun e ↦ (List.nodup_cons.1 hnd).1 (by simp [e])
    simp only [along, Nat.testBit_or, Bool.or_eq_true] at h
    refine ⟨adj_of_present h1 (h _ (Or.inl ?_)), ih (List.nodup_cons.1 hnd).2 fun e he ↦ h e (Or.inr he)⟩
    rw [testBit_bit]
    simp

theorem along_of_alongTo {u : ℕ} {l : List ℕ} {w : ℕ} :
    (∀ e, (along u l).testBit e = true → (alongTo u l w).testBit e = true) ∧
      ∀ z, (u :: l)[l.length]? = some z → (alongTo u l w).testBit (eidx z w) = true := by
  induction l generalizing u with
  | nil =>
    refine ⟨fun e he ↦ by simp [along] at he, fun z hz ↦ ?_⟩
    simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at hz
    rw [← hz, alongTo, testBit_bit]
    simp
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := ih (u := v)
    simp only [along, alongTo, Nat.testBit_or, Bool.or_eq_true]
    refine ⟨fun e he ↦ he.imp id (h1 e), fun z hz ↦ Or.inr (h2 z ?_)⟩
    simpa using hz

theorem coverEdges_path (P : List ℕ) (Cs : List (List ℕ)) {e : ℕ} (h : (pathEdges P).testBit e = true) :
    (coverEdges P Cs).testBit e = true := by
  unfold coverEdges
  induction Cs with
  | nil => exact h
  | cons C Cs ih => rw [List.foldr_cons, Nat.testBit_or, ih, Bool.or_true]

theorem coverEdges_cycle (P : List ℕ) {C : List ℕ} {Cs : List (List ℕ)} (hC : C ∈ Cs) {e : ℕ}
    (h : (cycleEdges C).testBit e = true) : (coverEdges P Cs).testBit e = true := by
  unfold coverEdges
  induction Cs with
  | nil => exact absurd hC List.not_mem_nil
  | cons C' Cs ih =>
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 hC with rfl | hC
    · exact Or.inl h
    · exact Or.inr (ih hC)

/-- The lists of a certificate, as lists of vertices. -/
theorem map_vt {l : List ℕ} (h1 : union l = 2 ^ σ.order - 1) (h2 : l.length = σ.order) :
    (l.map σ.vt).Nodup ∧ ∀ p, p ∈ l.map σ.vt := by
  obtain ⟨h3, h4⟩ := nodup_of_union h1 h2
  refine ⟨List.Nodup.map_on (fun u hu v hv ↦ σ.vt_inj ((h4 u).1 hu) ((h4 v).1 hv)) h3, fun p ↦ ?_⟩
  exact List.mem_map.2 ⟨(σ.lab p).val, (h4 _).2 (σ.lab p).2, σ.vt_lab p⟩

theorem Src.sat_cov (h : Admissible σ G) (I : List ℕ) (Cs : List (List ℕ)) (c : ℕ × ℕ)
    (hc : (Src.cov I Cs).clause σ.order (σ.a + 2) σ.lens = some c) : Sat (Present σ G) c := by
  have hord := σ.order_eq
  rw [Src.clause] at hc
  generalize hP : 0 :: (I ++ [σ.a + 2 - 1]) = P at hc
  have h1 : P.length = I.length + 2 := by rw [← hP]; simp
  have h5 : P[0]? = some 0 := by rw [← hP]; rfl
  have h6 : P[P.length - 1]? = some (σ.a + 2 - 1) := by rw [h1, ← hP]; simp
  rw [← h1] at hc
  replace h1 : 2 ≤ P.length := by omega
  generalize hb : (Cs.all (fun C ↦ Nat.ble 3 C.length) && Nat.beq (P ++ Cs.flatten).length σ.order &&
      Nat.beq (union (P ++ Cs.flatten)) (2 ^ σ.order - 1) &&
      (Nat.blt Cs.length σ.lens.length || (Nat.beq Cs.length σ.lens.length && Nat.blt P.length (σ.a + 2)))) = b at hc
  cases b with
  | false => exact absurd hc (by simp)
  | true =>
    simp only [Bool.cond_true, Option.some.injEq] at hc
    rw [← hc]
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hb
    obtain ⟨⟨⟨h2, h3⟩, h4⟩, h7⟩ := hb
    have h2 : ∀ C ∈ Cs, 3 ≤ C.length := fun C hC ↦ Nat.le_of_ble_eq_true (h2 C hC)
    have h3 := Nat.eq_of_beq_eq_true h3
    have h4 := Nat.eq_of_beq_eq_true h4
    rw [σ.lens_length] at h7
    by_contra hno
    have hpres : ∀ e, (coverEdges P Cs).testBit e = true → Present σ G e := by
      intro e he
      by_contra h8
      exact hno ⟨e, Or.inr ⟨he, h8⟩⟩
    obtain ⟨hnd, -⟩ := nodup_of_union h4 h3
    obtain ⟨hnd', hall⟩ := map_vt (σ := σ) h4 h3
    rw [List.map_append, List.map_flatten] at hnd' hall
    have hndP := (List.nodup_append.1 hnd).1
    have hndC : ∀ C ∈ Cs, C.Nodup := (List.nodup_flatten.1 (List.nodup_append.1 hnd).2.1).1
    obtain ⟨τ, φ, h8, h9, h10⟩ := exists_isCover_of_lists (H := G) (x := .inl 0) (y := .inl (Fin.last _)) (P.map σ.vt)
      (Cs.map (List.map σ.vt)) (by simpa using h1) (fun C hC ↦ by
        obtain ⟨C, hC', rfl⟩ := List.mem_map.1 hC
        simpa using h2 C hC') hnd' hall (by
        rw [List.getElem?_map, h5]
        exact congrArg some (σ.vt_inl 0)) (by
        rw [List.length_map, List.getElem?_map, h6]
        exact congrArg some (σ.vt_inl (Fin.last _))) (by
        cases P with
        | nil => simp at h1
        | cons u l => exact isChain_of_along hndP fun e he ↦ hpres e (coverEdges_path _ Cs he)) (fun C hC ↦ by
        obtain ⟨C, hC', rfl⟩ := List.mem_map.1 hC
        cases C with
        | nil => exact absurd (h2 _ hC') (by simp)
        | cons u l =>
          have h11 := hndC _ hC'
          refine ⟨isChain_of_along h11 fun e he ↦ hpres e (coverEdges_cycle P hC' (along_of_alongTo.1 e he)), ?_⟩
          intro z w hz hw
          rw [List.length_map, List.getElem?_map, Option.map_eq_some_iff] at hz
          rw [List.getElem?_map, Option.map_eq_some_iff] at hw
          obtain ⟨z, hz, rfl⟩ := hz
          obtain ⟨w, hw, rfl⟩ := hw
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hw
          subst hw
          simp only [List.length_cons, Nat.add_sub_cancel] at hz
          have h12 := h2 _ hC'
          simp only [List.length_cons] at h12
          have h13 : z ≠ u := by
            rintro rfl
            obtain ⟨h14, h15⟩ := List.getElem?_eq_some_iff.1 hz
            have h16 : (z :: l)[l.length] = (z :: l)[0] := by rw [h15]; rfl
            have := (List.Nodup.getElem_inj_iff h11).1 h16
            omega
          exact adj_of_present h13 (hpres _ (coverEdges_cycle P hC' (along_of_alongTo.2 z hz))))
    rw [List.length_map] at h8 h9
    have h11 := h.smallest τ φ h10
    rcases h7 with h7 | ⟨h7, h12⟩
    · have := Nat.blt_eq.mp h7
      omega
    · have := Nat.eq_of_beq_eq_true h7
      have := Nat.blt_eq.mp h12
      omega

theorem Src.sat_cut (h : Admissible σ G) (S : List ℕ) (Gs : List (List ℕ)) (c : ℕ × ℕ)
    (hc : (Src.cut S Gs).clause σ.order (σ.a + 2) σ.lens = some c) : Sat (Present σ G) c := by
  classical
  rw [Src.clause] at hc
  generalize hb : (Nat.beq (S ++ Gs.flatten).length σ.order && Nat.beq (union (S ++ Gs.flatten)) (2 ^ σ.order - 1) &&
      Gs.all (fun g ↦ Nat.ble 1 g.length) &&
      ((Nat.beq S.length 3 && Nat.ble 2 Gs.length) || (Nat.ble 4 S.length && Nat.ble S.length Gs.length))) = b at hc
  cases b with
  | false => exact absurd hc (by simp)
  | true =>
    simp only [Bool.cond_true, Option.some.injEq] at hc
    rw [← hc]
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true] at hb
    obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hb
    have h3 := Nat.eq_of_beq_eq_true h3
    have h4 := Nat.eq_of_beq_eq_true h4
    by_contra hno
    obtain ⟨hnd, hmem⟩ := nodup_of_union h4 h3
    rw [List.nodup_append] at hnd
    obtain ⟨hnd1, hnd2, hdis⟩ := hnd
    rw [List.nodup_flatten, List.pairwise_iff_getElem] at hnd2
    obtain ⟨-, hpair⟩ := hnd2
    have hlt : ∀ i (hi : i < Gs.length), ∀ u ∈ Gs[i], u < σ.order := fun i hi u hu ↦
      (hmem u).1 (List.mem_append_right _ (List.mem_flatten.2 ⟨_, List.getElem_mem hi, hu⟩))
    -- the group of a vertex
    let f : σ.Pos → ℕ := fun p ↦ Gs.findIdx fun g ↦ decide ((σ.lab p).val ∈ g)
    let S' : Finset σ.Pos := (S.map σ.vt).toFinset
    have hf1 : ∀ p, p ∉ S' → ∃ hi : f p < Gs.length, (σ.lab p).val ∈ Gs[f p] := by
      intro p hp
      have h7 := (hmem _).2 (σ.lab p).2
      rcases List.mem_append.1 h7 with h8 | h8
      · exact absurd (List.mem_toFinset.2 (List.mem_map.2 ⟨_, h8, σ.vt_lab p⟩)) hp
      · obtain ⟨g, hg, hg'⟩ := List.mem_flatten.1 h8
        have h9 : f p < Gs.length := List.findIdx_lt_length.2 ⟨g, hg, by simpa using hg'⟩
        exact ⟨h9, by simpa using List.findIdx_getElem (w := h9)⟩
    have hf2 : ∀ i j (hi : i < Gs.length) (hj : j < Gs.length) (u : ℕ), u ∈ Gs[i] → u ∈ Gs[j] → i = j := by
      intro i j hi hj u hu hu'
      rcases lt_trichotomy i j with h7 | h7 | h7
      · exact absurd hu' (hpair i j hi hj h7 hu)
      · exact h7
      · exact absurd hu (hpair j i hj hi h7 hu')
    have hcross : ∀ i j (hi : i < Gs.length) (hj : j < Gs.length), i < j → ∀ u ∈ Gs[i], ∀ v ∈ Gs[j],
        ¬ G.Adj (σ.vt u) (σ.vt v) := fun i j hi hj hij u hu v hv hadj ↦
      hno ⟨eidx u v, Or.inl ⟨testBit_stars hij hj hu hv, present_of_adj (hlt i hi u hu) (hlt j hj v hv) hadj⟩⟩
    have hf : ∀ p q, p ∉ S' → q ∉ S' → G.Adj p q → f p = f q := by
      intro p q hp hq hpq
      obtain ⟨h7, h8⟩ := hf1 p hp
      obtain ⟨h9, h10⟩ := hf1 q hq
      rw [← σ.vt_lab p, ← σ.vt_lab q] at hpq
      rcases lt_trichotomy (f p) (f q) with h11 | h11 | h11
      · exact absurd hpq (hcross _ _ h7 h9 h11 _ h8 _ h10)
      · exact h11
      · exact absurd hpq.symm (hcross _ _ h9 h7 h11 _ h10 _ h8)
    have hS' : #S' = S.length := by
      rw [List.toFinset_card_of_nodup, List.length_map]
      exact List.Nodup.map_on (fun u hu v hv ↦ σ.vt_inj ((hmem u).1 (List.mem_append_left _ hu))
        ((hmem v).1 (List.mem_append_left _ hv))) hnd1
    have himage : Gs.length ≤ #((univ \ S').image f) := by
      rw [← Finset.card_range Gs.length]
      refine card_le_card fun i hi ↦ ?_
      have hi := Finset.mem_range.1 hi
      have h7 : 0 < Gs[i].length := Nat.le_of_ble_eq_true (h5 _ (List.getElem_mem hi))
      have hu := List.getElem_mem h7
      set u := Gs[i][0] with hudef
      have hun := hlt i hi u hu
      have hp : σ.vt u ∉ S' := by
        intro h8
        obtain ⟨w, hw, hw'⟩ := List.mem_map.1 (List.mem_toFinset.1 h8)
        have h9 := σ.vt_inj ((hmem w).1 (List.mem_append_left _ hw)) hun hw'
        exact hdis w hw u (List.mem_flatten.2 ⟨_, List.getElem_mem hi, hu⟩) h9
      obtain ⟨h8, h9⟩ := hf1 _ hp
      rw [σ.lab_vt hun] at h9
      exact mem_image.2 ⟨σ.vt u, by simp [hp], hf2 _ _ h8 hi u h9 hu⟩
    have h7 := h.leaf.card_image_le (S := S') (by
      rw [hS']
      rcases h6 with h6 | h6
      · rw [Nat.eq_of_beq_eq_true h6.1]
      · have := Nat.le_of_ble_eq_true h6.1
        omega) hf
    rw [hS'] at h7
    rcases h6 with h6 | h6
    · have := Nat.eq_of_beq_eq_true h6.1
      have := Nat.le_of_ble_eq_true h6.2
      omega
    · have := Nat.le_of_ble_eq_true h6.1
      have := Nat.le_of_ble_eq_true h6.2
      omega

/-- **Every clause that `Src.clause` returns holds in every admissible graph.** -/
theorem Src.sat (h : Admissible σ G) (s : Src) (c : ℕ × ℕ)
    (hc : s.clause σ.order (σ.a + 2) σ.lens = some c) : Sat (Present σ G) c := by
  classical
  have hord := σ.order_eq
  cases s with
  | deg v x y z =>
    simp only [clause] at hc
    cases hv : Nat.blt v σ.order && !(Nat.beq x v || Nat.beq y v || Nat.beq z v) <;> rw [hv] at hc <;>
      simp only [Bool.cond_true, Bool.cond_false, reduceCtorEq, Option.some.injEq] at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hv
    obtain ⟨hv', ⟨hx, hy⟩, hz⟩ := hv
    have hv' : v < σ.order := Nat.blt_eq.mp hv'
    have hne : ∀ {u w : ℕ}, Nat.beq u w = false → w ≠ u := by
      rintro u w h1 rfl
      rw [Nat.beq_refl] at h1
      exact absurd h1 (by simp)
    rw [← hc]
    by_contra hno
    have h1 : G.neighborSet (σ.vt v) ⊆ ({σ.vt x, σ.vt y, σ.vt z} : Finset σ.Pos) := by
      intro p hp
      have hp' : G.Adj (σ.vt v) p := hp
      by_contra hp2
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hp2
      have h2 := (σ.lab p).2
      rw [← σ.vt_lab p] at hp' hp2
      have hvp : v ≠ (σ.lab p).val := fun e ↦ hp'.ne (by rw [← e])
      have h3 : ∀ w, Nat.beq w v = false → σ.vt (σ.lab p).val ≠ σ.vt w →
          (bit v w).testBit (eidx v (σ.lab p).val) = false := by
        intro w hw hw'
        rw [testBit_bit, decide_eq_false_iff_not]
        intro h4
        rcases eidx_inj (hne hw) hvp h4 with ⟨-, h5⟩ | ⟨h5, -⟩
        · exact hw' (by rw [h5])
        · exact hvp h5
      refine hno ⟨eidx v (σ.lab p).val, Or.inl ⟨?_, present_of_adj hv' h2 hp'⟩⟩
      rw [testBit_without, Nat.testBit_or, Nat.testBit_or, h3 x hx hp2.1, h3 y hy hp2.2.1, h3 z hz hp2.2.2,
        testBit_star (List.mem_singleton_self v)]
      · rfl
      · rw [List.mem_filter, List.mem_range]
        refine ⟨h2, ?_⟩
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        exact fun h4 ↦ hvp (Nat.eq_of_beq_eq_true h4).symm
    have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    have h3 := card_le_three (a := σ.vt x) (b := σ.vt y) (c := σ.vt z)
    have h4 := h.degree (σ.vt v)
    omega
  | rot i p j =>
    simp only [clause] at hc
    cases hi : σ.lens[i]? with
    | none => rw [hi] at hc; exact absurd hc (by simp)
    | some c' =>
      rw [hi] at hc
      obtain ⟨hik, hc'⟩ := σ.lens_getElem? i c' hi
      simp only at hc
      cases h1 : Nat.blt p (σ.a + 2) && Nat.blt j c' <;> rw [h1] at hc <;> simp only [Bool.cond_true, Bool.cond_false,
        reduceCtorEq, Option.some.injEq] at hc
      rw [Bool.and_eq_true] at h1
      have hp : p < σ.a + 2 := Nat.blt_eq.mp h1.1
      have hj : j < σ.c ⟨i, hik⟩ + 3 := by rw [hc']; exact Nat.blt_eq.mp h1.2
      rw [← hc]
      have hvt : ∀ (q : Fin (σ.a + 2)) (j' : Fin (σ.c ⟨i, hik⟩ + 3)), G.Adj (.inl q) (.inr ⟨⟨i, hik⟩, j'⟩) →
          Present σ G (eidx q.val (σ.a + 2 + (σ.lens.take i).sum + j'.val)) := by
        intro q j' hq
        refine present_of_adj (by have := q.2; omega) (σ.inr_lt ⟨i, hik⟩ j') ?_
        rw [σ.vt_inl, σ.vt_inr ⟨i, hik⟩ j']
        exact hq
      rcases h.clause_B_rotate ⟨i, hik⟩ ⟨p, hp⟩ ⟨j, hj⟩ with ⟨q, hq, j', h2⟩ | h2 | h2
      · refine ⟨_, Or.inl ⟨?_, hvt q j' h2⟩⟩
        rw [Nat.testBit_or, Bool.or_eq_true]
        refine Or.inl (testBit_star (List.mem_range.2 hq) ?_)
        rw [List.mem_range'_1]
        have := j'.2
        omega
      · refine ⟨_, Or.inl ⟨?_, hvt ⟨p, hp⟩ 0 h2⟩⟩
        rw [Nat.testBit_or, Bool.or_eq_true]
        refine Or.inr ?_
        rw [testBit_bit]
        simp
      · refine ⟨eidx p (σ.a + 2 + (σ.lens.take i).sum + j), Or.inr ⟨by rw [testBit_bit]; simp, fun h3 ↦ h2 ?_⟩⟩
        have h4 := adj_of_present (by omega) h3
        rwa [σ.vt_inl ⟨p, hp⟩, σ.vt_inr ⟨i, hik⟩ ⟨j, hj⟩] at h4
  | rev p j =>
    simp only [clause] at hc
    cases hl : σ.lens with
    | nil => rw [hl] at hc; exact absurd hc (by simp)
    | cons c' cs =>
      rw [hl] at hc
      have hi : σ.lens[0]? = some c' := by rw [hl]; rfl
      obtain ⟨hik, hc'⟩ := σ.lens_getElem? 0 c' hi
      simp only at hc
      cases h1 : Nat.blt p (σ.a + 2) && Nat.blt j c' <;> rw [h1] at hc <;> simp only [Bool.cond_true, Bool.cond_false,
        reduceCtorEq, Option.some.injEq] at hc
      rw [Bool.and_eq_true] at h1
      have hp : p < σ.a + 2 := Nat.blt_eq.mp h1.1
      have hj : j < σ.c ⟨0, hik⟩ + 3 := by rw [hc']; exact Nat.blt_eq.mp h1.2
      rw [← hc]
      rw [hl, List.sum_cons] at hord
      have hvt : ∀ (q : Fin (σ.a + 2)) (j' : Fin (σ.c ⟨0, hik⟩ + 3)), G.Adj (.inl q) (.inr ⟨⟨0, hik⟩, j'⟩) ↔
          G.Adj (σ.vt q.val) (σ.vt (σ.a + 2 + j'.val)) := by
        intro q j'
        have h2 := σ.vt_inr ⟨0, hik⟩ j'
        simp only [List.take_zero, List.sum_nil, add_zero] at h2
        rw [σ.vt_inl, h2]
      rcases h.clause_B_reverse ⟨0, hik⟩ rfl ⟨p, hp⟩ ⟨j, hj⟩ with ⟨q, hq, j', h2⟩ | ⟨j', h2⟩ | h2
      · refine ⟨_, Or.inl ⟨testBit_star ?_ ?_, present_of_adj ?_ ?_ ((hvt q j').1 h2)⟩⟩
        · have : q.val < p := hq
          exact List.mem_range.2 (by omega)
        · rw [List.mem_range'_1]
          have := j'.2
          omega
        · have := q.2
          omega
        · have := j'.2
          omega
      · refine ⟨_, Or.inl ⟨testBit_star ?_ ?_, present_of_adj ?_ ?_ ((hvt ⟨p, hp⟩ j').1 h2)⟩⟩
        · exact List.mem_range.2 (Nat.lt_succ_self p)
        · rw [List.mem_range'_1]
          have := j'.2
          omega
        · change p < σ.order
          omega
        · have := j'.2
          omega
      · refine ⟨eidx (σ.a + 2 - 1 - p) (σ.a + 2 + j), Or.inr ⟨by rw [testBit_bit]; simp, fun h3 ↦ h2 ?_⟩⟩
        have h4 := adj_of_present (by omega) h3
        rw [hvt]
        have h5 : ((⟨p, hp⟩ : Fin (σ.a + 2)).rev).val = σ.a + 2 - 1 - p := by
          rw [Fin.val_rev]
          change σ.a + 2 - (p + 1) = _
          omega
        rw [h5]
        exact h4
  | cov I Cs => exact sat_cov h I Cs c hc
  | cut S Gs => exact sat_cut h S Gs c hc
  | bad => simp [clause] at hc

end Sound

end LeafConnectedness
