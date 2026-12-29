module

public import LeafConnectedness.General

/-!
# Fewer leaves, and one more

If two leaves of a spanning tree are adjacent in `G`, the tree can be changed so that both are lost and
at most one new leaf appears (`exists_exchange`). Consequences for a `k`-leaf-connected graph `G`, all due to
de Azevedo, Colucci and Wakabayashi (arXiv:2612.38278, 5.1, 6.2, 6.3 and 5.2):

* `LeafConnected.weaklyLeafConnected_pred`: for `k ≥ 3` it is weakly `(k - 1)`-leaf-connected. So a
  3-leaf-connected graph has a Hamiltonian path starting at every vertex (`homogeneouslyTraceable`).
* `LeafConnected.exists_few_leaves`: for `k ≥ 3` it has a spanning tree with at most `⌈k / 2⌉` leaves. So
  a 4-leaf-connected graph has a Hamiltonian path (`traceable`).
* `LeafConnected.weaklyLeafConnected_succ`: with at least `k + 2` vertices it is weakly
  `(k + 1)`-leaf-connected.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} [Fintype V] {G T : SimpleGraph V} {k : ℕ}

/-- `G` is weakly `k`-leaf-connected: it has more than `k` vertices, and any `k - 1` of them are leaves of a
spanning tree with exactly `k` leaves. -/
def WeaklyLeafConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ X : Finset V, #X + 1 = k → ∃ T ≤ G, T.IsTree ∧ X ⊆ leaves T ∧ #(leaves T) = k

/-- **The exchange.** Let `a` and `b` be two leaves of a spanning tree `T` with at least three leaves, and
let them be adjacent in `G`. On the path from `a` to `b` let `d` be the last vertex before the first branch
vertex. Add the edge `ab` and remove the edge after `d`. Then `d` is a leaf instead of `a` and `b`. -/
theorem exists_exchange [DecidableEq V] (hT : T ≤ G) (hT1 : T.IsTree) {a b : V} (ha : a ∈ leaves T)
    (hb : b ∈ leaves T) (hab : G.Adj a b) (h3 : 3 ≤ #(leaves T)) :
    ∃ T' ≤ G, T'.IsTree ∧ ∃ d, d ∉ ((leaves T).erase a).erase b ∧
      leaves T' = insert d (((leaves T).erase a).erase b) := by
  obtain ⟨par, rk, hR, hp, hrk⟩ := exists_rooted hT1 b
  have hne : a ≠ b := hab.ne
  have ha' : ∀ u, u ≠ b → par u ≠ a := (hp.leaf_iff hR hne).1 (mem_leaves.1 ha)
  -- `b` has exactly one child
  obtain ⟨c, hc, hc'⟩ := mem_leaves.1 hb
  obtain ⟨hcb, hcp⟩ := hp.adj_root.1 hc
  have hb1 : ∀ u, u ≠ b → par u = b → u = c := fun u hu hu' ↦ hc' u (hp.adj_root.2 ⟨hu, hu'⟩)
  -- the way from `a` to `b`
  let p : ℕ → V := fun j ↦ par^[j] a
  have p0 : p 0 = a := rfl
  have ps : ∀ j, p (j + 1) = par (p j) := fun j ↦ Function.iterate_succ_apply' par j a
  let Branch : V → Prop := fun v ↦ ∃ u u', u ≠ u' ∧ u ≠ b ∧ u' ≠ b ∧ par u = v ∧ par u' = v
  have hreach : ∃ j, p j = b := by
    by_contra hno
    push Not at hno
    have h1 : ∀ j, rk (p j) + j ≤ rk a := by
      intro j
      induction j with
      | zero => exact le_rfl
      | succ j ih =>
        have := hR.lt (p j) (hno j)
        rw [ps]
        omega
    have := h1 (rk a + 1)
    omega
  have hex : ∃ i, (∀ j ≤ i, p j ≠ b) ∧ Branch (p i) := by
    by_contra hno
    push Not at hno
    -- otherwise all vertices are on the way from `a` to `b`
    have h1 : ∀ n v, rk v ≤ n → ∃ j, (∀ l < j, p l ≠ b) ∧ p j = v := by
      intro n
      induction n with
      | zero =>
        intro v hv
        obtain rfl : v = b := by
          by_contra hvb
          have := hR.lt v hvb
          omega
        classical
        exact ⟨Nat.find hreach, fun l hl ↦ Nat.find_min hreach hl, Nat.find_spec hreach⟩
      | succ n ih =>
        intro v hv
        by_cases hvb : v = b
        · subst hvb
          classical
          exact ⟨Nat.find hreach, fun l hl ↦ Nat.find_min hreach hl, Nat.find_spec hreach⟩
        · obtain ⟨j, hj, hj'⟩ := ih (par v) (by have := hR.lt v hvb; omega)
          cases j with
          | zero => exact absurd hj'.symm (ha' v hvb)
          | succ l =>
            by_cases hvl : p l = v
            · exact ⟨l, fun l' hl' ↦ hj l' (by omega), hvl⟩
            · exfalso
              have h2 : par (p l) = par v := by rw [← ps, hj']
              have h3 : p l ≠ b := hj l (by omega)
              refine hno (l + 1) (fun j hjl ↦ ?_) ⟨p l, v, hvl, h3, hvb, (ps l).symm, hj'.symm⟩
              rcases Nat.lt_or_eq_of_le hjl with h4 | rfl
              · exact hj j h4
              · intro h4
                rw [hj'] at h4
                exact hvl ((hb1 _ h3 (h2.trans h4)).trans (hb1 v hvb h4).symm)
    have h2 : leaves T ⊆ {a, b} := by
      intro v hv
      rw [mem_insert, mem_singleton]
      by_contra hno'
      push Not at hno'
      obtain ⟨j, hj, hj'⟩ := h1 _ v le_rfl
      cases j with
      | zero => exact hno'.1 hj'.symm
      | succ l =>
        exact (hp.leaf_iff hR hno'.2).1 (mem_leaves.1 hv) (p l) (hj l (by omega)) (by rw [← ps, hj'])
    have := (card_le_card h2).trans card_le_two
    omega
  -- `i` is the index of the first branch vertex
  classical
  obtain ⟨i, hi, hiB, himin⟩ : ∃ i, (∀ j ≤ i, p j ≠ b) ∧ Branch (p i) ∧ ∀ j < i, ¬ Branch (p j) := by
    obtain ⟨i, hi, hi'⟩ := hex
    have h1 : ∃ i, Branch (p i) := ⟨i, hi'⟩
    exact ⟨Nat.find h1, fun j hj ↦ hi j (hj.trans (Nat.find_min' h1 hi')), Nat.find_spec h1,
      fun j hj ↦ Nat.find_min h1 hj⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    obtain ⟨u, -, -, hu, -, hu', -⟩ := hiB
    exact ha' u hu hu'
  have hdec : ∀ j l, j < l → l ≤ i → rk (p l) < rk (p j) := by
    intro j l hjl
    induction l with
    | zero => omega
    | succ l ih =>
      intro hl
      have h1 := hR.lt (p l) (hi l (by omega))
      rw [← ps] at h1
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hjl) with h2 | rfl
      · exact h1.trans (ih h2 (by omega))
      · exact h1
  have hinj : ∀ j l, j ≤ i → l ≤ i → p j = p l → j = l := by
    intro j l hj hl hjl
    rcases lt_trichotomy j l with h1 | h1 | h1
    · have := hdec j l h1 hl
      rw [hjl] at this
      exact absurd this (lt_irrefl _)
    · exact h1
    · have := hdec l j h1 hj
      rw [hjl] at this
      exact absurd this (lt_irrefl _)
  -- the only child of a vertex between `a` and the branch vertex
  have huniq : ∀ j, j + 1 < i → ∀ u, u ≠ b → par u = p (j + 1) → u = p j := by
    intro j hj u hu hu'
    by_contra hne'
    exact himin (j + 1) hj ⟨u, p j, hne', hu, hi j (by omega), hu', (ps j).symm⟩
  -- the position on the way, `i` for all other vertices
  obtain ⟨idx, hidx, hidx', hidx''⟩ : ∃ idx : V → ℕ, (∀ j < i, idx (p j) = j) ∧
      (∀ v, idx v ≤ i) ∧ ∀ v, idx v < i → p (idx v) = v := by
    refine ⟨fun v ↦ if h : ∃ j < i, p j = v then h.choose else i, fun j hj ↦ ?_, fun v ↦ ?_,
      fun v hv ↦ ?_⟩
    · have h1 : ∃ l < i, p l = p j := ⟨j, hj, rfl⟩
      simp only [h1, dite_true]
      exact hinj _ _ h1.choose_spec.1.le hj.le h1.choose_spec.2
    · by_cases h1 : ∃ j < i, p j = v
      · simp only [h1, dite_true]
        exact h1.choose_spec.1.le
      · simp only [h1, dite_false]
        exact le_rfl
    · by_cases h1 : ∃ j < i, p j = v
      · simp only [h1, dite_true]
        exact h1.choose_spec.2
      · simp only [h1, dite_false] at hv
        exact absurd hv (lt_irrefl _)
  have hidxb : idx b = i := by
    by_contra h1
    have h2 := lt_of_le_of_ne (hidx' b) h1
    exact hi _ h2.le (hidx'' b h2)
  -- a vertex that is not on the way has no parent on the way
  have hpar : ∀ v, v ≠ b → idx v = i → idx (par v) = i := by
    intro v hv hvi
    by_contra h1
    have h2 := lt_of_le_of_ne (hidx' (par v)) h1
    have h3 := hidx'' _ h2
    cases h4 : idx (par v) with
    | zero =>
      rw [h4] at h3
      exact ha' v hv h3.symm
    | succ j =>
      rw [h4] at h3 h2
      have h5 := huniq j h2 v hv h3.symm
      rw [h5, hidx j (by omega)] at hvi
      omega
  -- the new tree
  let par' : V → V := fun v ↦ if idx v = i then par v else if idx v = 0 then b else p (idx v - 1)
  let rk' : V → ℕ := fun v ↦ if idx v = i then rk v else 1 + idx v
  have par1 : ∀ v, idx v = i → par' v = par v := fun v hv ↦ ite_eq_left hv
  have par2 : par' a = b := by
    have h1 : idx a = 0 := hidx 0 (by omega)
    simp only [par', h1]
    rw [ite_eq_right (Ne.symm hi0)]
    exact ite_eq_left trivial
  have par3 : ∀ j, j + 1 < i → par' (p (j + 1)) = p j := by
    intro j hj
    simp only [par', hidx _ hj]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]
  have hcases : ∀ v, idx v = i ∨ v = a ∨ ∃ j, j + 1 < i ∧ v = p (j + 1) := by
    intro v
    by_cases h1 : idx v = i
    · exact Or.inl h1
    · have h2 := lt_of_le_of_ne (hidx' v) h1
      have h3 := hidx'' v h2
      cases h4 : idx v with
      | zero =>
        rw [h4] at h3
        exact Or.inr (Or.inl h3.symm)
      | succ j =>
        rw [h4] at h3 h2
        exact Or.inr (Or.inr ⟨j, h2, h3.symm⟩)
  have hR' : Rooted G b par' rk' := by
    constructor
    · intro v hv
      rcases hcases v with h1 | rfl | ⟨j, hj, rfl⟩
      · rw [par1 v h1]
        exact hT (hR.adj v hv)
      · rw [par2]
        exact hab
      · rw [par3 j hj, ps]
        exact (hT (hR.adj (p j) (hi j (by omega)))).symm
    · intro v hv
      rcases hcases v with h1 | rfl | ⟨j, hj, rfl⟩
      · rw [par1 v h1]
        simp only [rk', h1, hpar v hv h1, ite_true]
        exact hR.lt v hv
      · rw [par2]
        have h1 : idx v = 0 := hidx 0 (by omega)
        simp only [rk', hidxb, h1, ite_true, hrk, Ne.symm hi0, ite_false]
        omega
      · rw [par3 j hj]
        simp only [rk', hidx _ hj, hidx j (by omega)]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
  obtain ⟨T', hT', hT1', hp'⟩ := hR'.exists_isTree
  have hcidx : idx c = i := by
    by_contra h1
    have h2 := lt_of_le_of_ne (hidx' c) h1
    have h3 := hidx'' c h2
    refine hi (idx c + 1) (by omega) ?_
    rw [ps, h3, hcp]
  have hai : idx (p (i - 1)) = i - 1 := hidx _ (by omega)
  refine ⟨T', hT', hT1', p (i - 1), ?_, ?_⟩
  · -- the new leaf was not a leaf, or it is `a`
    rw [mem_erase, mem_erase, not_and, not_and]
    intro h1 h2 h3
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by
      have : i - 1 ≠ 0 := fun h ↦ h2 (by rw [h, p0])
      omega⟩
    exact (hp.leaf_iff hR h1).1 (mem_leaves.1 h3) (p j) (hi j (by omega)) (ps j).symm
  · ext v
    rw [mem_insert, mem_erase, mem_erase, mem_leaves]
    by_cases hvb : v = b
    · -- the root has the children `a` and `c`
      subst hvb
      have h1 : v ≠ p (i - 1) := (hi _ (by omega)).symm
      have h2 : a ≠ c := fun h ↦ hi0 (by rw [← hcidx, ← h]; exact hidx 0 (by omega))
      simp only [h1, ne_eq, not_true_eq_false, false_and, or_false, iff_false]
      exact hp'.root_not_leaf h2 hne hcb par2 (by rw [par1 c hcidx, hcp])
    · rw [hp'.leaf_iff hR' hvb]
      by_cases hvi : v = p (i - 1)
      · -- the new leaf
        simp only [hvi, true_or, iff_true]
        intro u hu hu'
        rcases hcases u with h1 | rfl | ⟨j, hj, rfl⟩
        · have h2 := hpar u hu h1
          rw [par1 u h1] at hu'
          rw [hu', hai] at h2
          omega
        · rw [par2] at hu'
          exact hi _ (by omega) hu'.symm
        · rw [par3 j hj] at hu'
          have := hinj _ _ (by omega) (by omega) hu'
          omega
      · simp only [hvi, false_or, ne_eq, hvb, not_false_iff, true_and]
        rcases hcases v with h1 | rfl | ⟨j, hj, rfl⟩
        · -- a vertex that is not on the way
          have hva : v ≠ a := by
            rintro rfl
            have : idx v = 0 := hidx 0 (by omega)
            omega
          simp only [hva, not_false_iff, true_and]
          rw [mem_leaves, hp.leaf_iff hR hvb]
          constructor
          · intro h2 u hu hu'
            by_cases h3 : idx u = i
            · exact h2 u hu (by rw [par1 u h3, hu'])
            · -- `u` is the vertex before the branch vertex, which has another child
              have h4 := lt_of_le_of_ne (hidx' u) h3
              have h5 := hidx'' u h4
              have h6 : p (idx u + 1) = v := by rw [ps, h5, hu']
              have h7 : idx u + 1 = i := by
                by_contra h8
                have h9 := hidx (idx u + 1) (by omega)
                rw [h6, h1] at h9
                omega
              rw [h7] at h6
              obtain ⟨w, w', hww', hw, hw', pw, pw'⟩ := hiB
              have h10 : ∀ w, w ≠ b → par w = p i → w ≠ u → False := by
                intro w hw pw hwu
                by_cases h11 : idx w = i
                · exact h2 w hw (by rw [par1 w h11, pw, h6])
                · have h12 := lt_of_le_of_ne (hidx' w) h11
                  have h13 := hidx'' w h12
                  have h14 : p (idx w + 1) = p i := by rw [ps, h13, pw]
                  have h15 := hinj _ _ (by omega) le_rfl h14
                  exact hwu (by rw [← h13, ← h5]; congr 1; omega)
              by_cases h16 : w = u
              · exact h10 w' hw' pw' fun h ↦ hww' (h16.trans h.symm)
              · exact h10 w hw pw h16
          · intro h2 u hu hu'
            rcases hcases u with h3 | rfl | ⟨j, hj, rfl⟩
            · exact h2 u hu (by rw [← par1 u h3, hu'])
            · exact hvb (by rw [← hu', par2])
            · rw [par3 j hj] at hu'
              rw [← hu', hidx j (by omega)] at h1
              omega
        · -- `a` is the parent of the next vertex
          simp only [not_true_eq_false, false_and, iff_false, not_forall]
          have h1 : 1 < i := by
            by_contra h2
            have h3 : i = 1 := by omega
            exact hvi (by rw [h3]; rfl)
          exact ⟨p 1, hi 1 (by omega), fun h ↦ h (par3 0 (by omega))⟩
        · -- and so are the other vertices on the way
          have h1 : p (j + 1) ∉ leaves T := fun h ↦
            (hp.leaf_iff hR hvb).1 (mem_leaves.1 h) (p j) (hi j (by omega)) (ps j).symm
          simp only [h1, and_false, iff_false, not_forall]
          have h2 : j + 2 < i := by
            by_contra h3
            have h4 : i - 1 = j + 1 := by omega
            exact hvi (by rw [h4])
          exact ⟨p (j + 2), hi _ (by omega), fun h ↦ h (par3 (j + 1) h2)⟩

/-- A tree with at least two vertices has at least two leaves. -/
theorem two_le_card_leaves (hT1 : T.IsTree) (hn : 2 ≤ Fintype.card V) : 2 ≤ #(leaves T) := by
  have := (tree_degrees hT1 (X := leaves T) (fun _ ↦ mem_leaves) hn).2.2
  omega

/-- In a `k`-leaf-connected graph, a vertex has a neighbour outside every set of fewer than `k` vertices. -/
theorem LeafConnected.exists_adj_notMem [DecidableEq V] (h : LeafConnected G k) {A : Finset V} (hA : #A < k)
    (a : V) : ∃ b, b ∉ A ∧ G.Adj a b := by
  by_contra hno
  push Not at hno
  by_cases hn : k + 2 ≤ Fintype.card V
  · have h1 := h.le_nb hn a
    have h2 : nb G a univ ≤ #A := by
      classical
      rw [nb_def]
      refine card_le_card fun b hb ↦ ?_
      by_contra hbA
      exact hno b hbA (mem_filter.1 hb).2
    omega
  · have h1 := h.1
    obtain ⟨b, hb⟩ := exists_notMem_of_card_lt (insert a A)
      ((card_insert_le _ _).trans_lt (by omega))
    rw [mem_insert, not_or] at hb
    exact hno b hb.2 (h.adj_of_card_eq (by omega) (Ne.symm hb.1))

/-- **Every `k`-leaf-connected graph, `k ≥ 3`, is weakly `(k - 1)`-leaf-connected.** -/
theorem LeafConnected.weaklyLeafConnected_pred (hk : 3 ≤ k) (h : LeafConnected G k) :
    WeaklyLeafConnected G (k - 1) := by
  classical
  have hn := h.1
  refine ⟨by omega, fun X hX ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_notMem_of_card_lt X (by omega)
  obtain ⟨b, hb, hab⟩ := h.exists_adj_notMem (A := X) (by omega) a
  have h1 : #(insert a (insert b X)) = k := by
    rw [card_insert_of_notMem (by simp [hab.ne, ha]), card_insert_of_notMem hb]
    omega
  obtain ⟨T, hT, hT1, hT2⟩ := h.2 _ h1
  have h2 : leaves T = insert a (insert b X) := by
    ext v
    rw [mem_leaves, hT2]
  obtain ⟨T', hT', hT1', d, hd, hd'⟩ := exists_exchange hT hT1 (a := a) (b := b) (by simp [h2])
    (by simp [h2]) hab (by rw [h2, h1]; exact hk)
  have h3 : ((leaves T).erase a).erase b = X := by
    rw [h2, erase_insert (by simp [hab.ne, ha]), erase_insert hb]
  rw [h3] at hd hd'
  refine ⟨T', hT', hT1', ?_, ?_⟩
  · rw [hd']
    exact subset_insert _ _
  · rw [hd', card_insert_of_notMem hd]
    omega

/-- **Every 3-leaf-connected graph is homogeneously traceable**: every vertex is an end of a Hamiltonian
path. -/
theorem LeafConnected.homogeneouslyTraceable [DecidableEq V] (h : LeafConnected G 3) (x : V) :
    ∃ y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have hn := h.1
  obtain ⟨T, hT, hT1, hx, hcard⟩ := (h.weaklyLeafConnected_pred le_rfl).2 {x} (by simp)
  obtain ⟨u, v, huv, huv'⟩ := card_eq_two.1 hcard
  have h1 : ∀ w, w ∈ ({u, v} : Finset V) ↔ ∃! z, T.Adj w z := fun w ↦ by rw [← huv', mem_leaves]
  have h2 : x ∈ ({u, v} : Finset V) := by
    rw [← huv']
    exact hx (mem_singleton_self x)
  rw [mem_insert, mem_singleton] at h2
  rcases h2 with rfl | rfl
  · exact ⟨v, exists_isHamiltonian_of_isTree (by omega) hT hT1 huv h1⟩
  · exact ⟨u, exists_isHamiltonian_of_isTree (by omega) hT hT1 huv.symm fun w ↦ by rw [pair_comm, h1]⟩

/-- Pairs of adjacent leaves can be used up one after the other. -/
theorem exists_few_leaves_of_pairs [DecidableEq V] (l : List (V × V)) :
    (∀ q ∈ l, G.Adj q.1 q.2) → (l.flatMap fun q ↦ [q.1, q.2]).Nodup → ∀ T ≤ G, T.IsTree →
      (∀ v ∈ l.flatMap fun q ↦ [q.1, q.2], v ∈ leaves T) →
      ∃ T' ≤ G, T'.IsTree ∧ #(leaves T') ≤ max 2 (#(leaves T) - l.length) := by
  induction l with
  | nil => exact fun _ _ T hT hT1 _ ↦ ⟨T, hT, hT1, by simp⟩
  | cons q l ih =>
    obtain ⟨a, b⟩ := q
    intro hadj hnd T hT hT1 hl
    by_cases h3 : 3 ≤ #(leaves T)
    · have hab : G.Adj a b := hadj (a, b) (by simp)
      have hnd' : ([a, b] ++ l.flatMap fun q ↦ [q.1, q.2]).Nodup := by simpa using hnd
      rw [List.nodup_append] at hnd'
      obtain ⟨-, hnd1, hdis⟩ := hnd'
      obtain ⟨T₁, hT₁, hT₁', d, hd, hd'⟩ := exists_exchange hT hT1 (a := a) (b := b)
        (hl a (by simp)) (hl b (by simp)) hab h3
      obtain ⟨T', hT', hT1', h4⟩ := ih (fun q hq ↦ hadj q (by simp [hq])) hnd1 T₁ hT₁ hT₁' fun v hv ↦ by
        rw [hd']
        refine mem_insert_of_mem (mem_erase.2 ⟨fun e ↦ ?_, mem_erase.2 ⟨fun e ↦ ?_, hl v ?_⟩⟩)
        · exact hdis b (by simp) v hv e.symm
        · exact hdis a (by simp) v hv e.symm
        · rw [List.flatMap_cons]
          exact List.mem_append_right _ hv
      refine ⟨T', hT', hT1', h4.trans ?_⟩
      rw [hd', card_insert_of_notMem hd, card_erase_of_mem (mem_erase.2 ⟨hab.ne', hl b (by simp)⟩),
        card_erase_of_mem (hl a (by simp)), List.length_cons]
      omega
    · exact ⟨T, hT, hT1, by omega⟩

/-- A `k`-leaf-connected graph has `s` disjoint edges, if `2 * s ≤ k`. -/
theorem LeafConnected.exists_pairs [DecidableEq V] (h : LeafConnected G k) (s : ℕ) (hs : 2 * s ≤ k) :
    ∃ l : List (V × V), l.length = s ∧ (∀ q ∈ l, G.Adj q.1 q.2) ∧
      (l.flatMap fun q ↦ [q.1, q.2]).Nodup ∧ (l.flatMap fun q ↦ [q.1, q.2]).length = 2 * s := by
  have hn := h.1
  induction s with
  | zero => exact ⟨[], rfl, by simp, by simp, rfl⟩
  | succ s ih =>
    obtain ⟨l, h1, h2, h3, h4⟩ := ih (by omega)
    set A := (l.flatMap fun q ↦ [q.1, q.2]).toFinset with hA
    have hA1 : #A = 2 * s := by rw [hA, List.toFinset_card_of_nodup h3, h4]
    obtain ⟨a, ha⟩ := exists_notMem_of_card_lt A (by omega)
    obtain ⟨b, hb, hab⟩ := h.exists_adj_notMem (A := A) (by omega) a
    rw [hA, List.mem_toFinset] at ha hb
    refine ⟨(a, b) :: l, by rw [List.length_cons, h1], fun q hq ↦ ?_, ?_, ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact hab
      · exact h2 q hq
    · rw [List.flatMap_cons]
      change (a :: b :: l.flatMap fun q ↦ [q.1, q.2]).Nodup
      rw [List.nodup_cons, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hab.ne, ha⟩, hb, h3⟩
    · rw [List.flatMap_cons, List.length_append, h4]
      change 2 + 2 * s = _
      omega

/-- **Every `k`-leaf-connected graph, `k ≥ 3`, has a spanning tree with at most `⌈k / 2⌉` leaves.** -/
theorem LeafConnected.exists_few_leaves (hk : 3 ≤ k) (h : LeafConnected G k) :
    ∃ T ≤ G, T.IsTree ∧ #(leaves T) ≤ (k + 1) / 2 := by
  classical
  have hn := h.1
  obtain ⟨l, h1, h2, h3, h4⟩ := h.exists_pairs (k / 2) (by omega)
  have h5 : #(l.flatMap fun q ↦ [q.1, q.2]).toFinset = 2 * (k / 2) := by
    rw [List.toFinset_card_of_nodup h3, h4]
  obtain ⟨X, hX, hX'⟩ := exists_superset_card_eq (s := (l.flatMap fun q ↦ [q.1, q.2]).toFinset)
    (n := k) (by omega) hn.le
  obtain ⟨T, hT, hT1, hT2⟩ := h.2 X hX'
  have h6 : leaves T = X := by
    ext v
    rw [mem_leaves, hT2]
  obtain ⟨T', hT', hT1', h7⟩ := exists_few_leaves_of_pairs l h2 h3 T hT hT1 fun v hv ↦ by
    rw [h6]
    exact hX (List.mem_toFinset.2 hv)
  refine ⟨T', hT', hT1', h7.trans ?_⟩
  rw [h6, hX', h1]
  omega

/-- **Every 4-leaf-connected graph is traceable**: it has a Hamiltonian path. -/
theorem LeafConnected.traceable [DecidableEq V] (h : LeafConnected G 4) :
    ∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian := by
  have hn := h.1
  obtain ⟨T, hT, hT1, h1⟩ := h.exists_few_leaves (by decide)
  have h2 := two_le_card_leaves hT1 (by omega)
  obtain ⟨x, y, hxy, hxy'⟩ := card_eq_two.1 (show #(leaves T) = 2 by omega)
  exact ⟨x, y, exists_isHamiltonian_of_isTree (by omega) hT hT1 hxy fun w ↦ by rw [← hxy', mem_leaves]⟩

/-- **Every `k`-leaf-connected graph with at least `k + 2` vertices is weakly `(k + 1)`-leaf-connected.**
Take a tree with the given leaves and an inner vertex `x` all of whose children are leaves, and
hang these children elsewhere. -/
theorem LeafConnected.weaklyLeafConnected_succ (h : LeafConnected G k)
    (hn : k + 2 ≤ Fintype.card V) : WeaklyLeafConnected G (k + 1) := by
  classical
  refine ⟨by omega, fun X hX ↦ ?_⟩
  have hX' : #X = k := by omega
  obtain ⟨T, hT, hT1, hT2⟩ := h.2 X hX'
  have hl : leaves T = X := by
    ext v
    rw [mem_leaves, hT2]
  -- two inner vertices, one of them the root, the other as far away from it as possible
  obtain ⟨d, hd⟩ := exists_notMem_of_card_lt X (by omega)
  obtain ⟨par, rk, hR, hp, -⟩ := exists_rooted hT1 d
  have hne : ((univ \ X).erase d).Nonempty := by
    rw [← card_pos, card_erase_of_mem (by simp [hd]), card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  obtain ⟨x, hx, hxmax⟩ := exists_max_image _ rk hne
  have hxd : x ≠ d := (mem_erase.1 hx).1
  have hxX : x ∉ X := by simpa using (mem_erase.1 hx).2
  have hchild : ∀ u, u ≠ d → par u = x → u ∈ X := by
    intro u hu hu'
    by_contra huX
    have h1 := hxmax u (mem_erase.2 ⟨hu, by simp [huX]⟩)
    have h2 := hR.lt u hu
    rw [hu'] at h2
    omega
  have hXc : ∀ v ∈ X, ∀ u, u ≠ d → par u ≠ v := fun v hv ↦
    (hp.leaf_iff hR fun e ↦ hd (e ▸ hv)).1 (mem_leaves.1 (hl ▸ hv))
  -- a new place for the children of `x`
  have hg : ∀ u, ∃ w, u ∈ X → w ∉ X ∧ w ≠ x ∧ G.Adj u w := by
    intro u
    by_cases hu : u ∈ X
    · by_contra hno
      push Not at hno
      have h1 := h.le_nb hn u
      have h2 : nb G u univ ≤ #((insert x X).erase u) := by
        rw [nb_def]
        refine card_le_card fun w hw ↦ mem_erase.2 ⟨(mem_filter.1 hw).2.ne', ?_⟩
        by_contra hwX
        rw [mem_insert, not_or] at hwX
        exact (hno w).2 hwX.2 hwX.1 (mem_filter.1 hw).2
      rw [card_erase_of_mem (mem_insert_of_mem hu), card_insert_of_notMem hxX] at h2
      omega
    · exact ⟨u, fun h ↦ absurd h hu⟩
  choose g hg using hg
  obtain ⟨M, hM⟩ : ∃ M, ∀ v, rk v ≤ M := by
    obtain ⟨M, hM⟩ := (Set.finite_range rk).bddAbove
    exact ⟨M, fun v ↦ hM ⟨v, rfl⟩⟩
  let par' : V → V := fun v ↦ if par v = x then g v else par v
  let rk' : V → ℕ := fun v ↦ if v ≠ d ∧ par v = x then M + 1 else rk v
  have hR' : Rooted G d par' rk' := by
    constructor
    · intro v hv
      by_cases h1 : par v = x
      · simp only [par', h1, ite_true]
        exact (hg v (hchild v hv h1)).2.2
      · simp only [par', h1, ite_false]
        exact hT (hR.adj v hv)
    · intro v hv
      by_cases h1 : par v = x
      · have h2 := hg v (hchild v hv h1)
        have h3 : ¬ (g v ≠ d ∧ par (g v) = x) := fun h3 ↦ h2.1 (hchild _ h3.1 h3.2)
        simp only [par', rk', h1, h3, hv, ite_true, ite_false, ne_eq, not_false_iff, and_self]
        exact Nat.lt_succ_of_le (hM _)
      · have h2 : ¬ (par v ≠ d ∧ par (par v) = x) := fun h2 ↦
          hXc _ (hchild _ h2.1 h2.2) v hv rfl
        simp only [par', rk', h1, h2, ite_false, and_false]
        exact hR.lt v hv
  obtain ⟨T', hT', hT1', hp'⟩ := hR'.exists_isTree
  have h1 : insert x X ⊆ leaves T' := by
    intro v hv
    have hvd : v ≠ d := by
      rintro rfl
      rcases mem_insert.1 hv with h1 | h1
      · exact hxd h1.symm
      · exact hd h1
    rw [mem_leaves, hp'.leaf_iff hR' hvd]
    intro u hu hu'
    by_cases h2 : par u = x
    · simp only [par', h2, ite_true] at hu'
      have h3 := hg u (hchild u hu h2)
      rcases mem_insert.1 hv with h4 | h4
      · exact h3.2.1 (hu'.trans h4)
      · exact h3.1 (hu' ▸ h4)
    · simp only [par', h2, ite_false] at hu'
      rcases mem_insert.1 hv with h4 | h4
      · exact h2 (hu'.trans h4)
      · exact hXc v h4 u hu hu'
  have h2 : leaves T' ⊆ insert x X := by
    refine hp'.leaves_subset hR' _ (fun v hv hvd ↦ ?_) ?_
    · rw [mem_insert, not_or] at hv
      have h3 : ¬ ∀ u, u ≠ d → par u ≠ v := by
        rw [← hp.leaf_iff hR hvd, ← mem_leaves, hl]
        exact hv.2
      push Not at h3
      obtain ⟨u, hu, hu'⟩ := h3
      exact ⟨u, hu, by simp only [par', hu', hv.1, ite_false]⟩
    · -- the root has two children
      have h3 : ¬ ∃! w, T.Adj d w := by
        rw [← mem_leaves, hl]
        exact hd
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      obtain ⟨a, ha⟩ := hT1.connected.preconnected.exists_adj_of_nontrivial d
      obtain ⟨b, hb, hab⟩ : ∃ b, T.Adj d b ∧ b ≠ a := by
        by_contra hno
        push Not at hno
        exact h3 ⟨a, ha, hno⟩
      obtain ⟨ha1, ha2⟩ := hp.adj_root.1 ha
      obtain ⟨hb1, hb2⟩ := hp.adj_root.1 hb
      exact ⟨a, b, hab.symm, ha1, hb1, by simp only [par', ha2, hxd.symm, ite_false],
        by simp only [par', hb2, hxd.symm, ite_false]⟩
  refine ⟨T', hT', hT1', (subset_insert _ _).trans h1, ?_⟩
  rw [subset_antisymm h2 h1, card_insert_of_notMem hxX, hX']

end LeafConnectedness
