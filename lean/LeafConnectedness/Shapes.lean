module

public import LeafConnectedness.Checker

/-!
# All shapes of a given order

`shapes n` lists the shapes of order `n`, each given by the number of vertices of its path and the lengths of its
cycles. For the orders 7 to 12 the files in `Certificates/` contain a certificate for every one of them.
-/

@[expose] public section

namespace LeafConnectedness

/-- There is a certificate for the shape with a path on `a` vertices and cycles of lengths `cs`. -/
def Excluded (a : ℕ) (cs : List ℕ) : Prop := ∃ d core lemmas, check a cs d core lemmas = true

/-- The nondecreasing lists of at most `k` numbers, all at least `c`, with sum `m`. -/
def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, m => if m = 0 then [[]] else []
  | k + 1, c, m => if m = 0 then [[]] else
      ((List.range (m + 1)).filter (c ≤ ·)).flatMap fun d ↦ (partitions k d (m - d)).map (d :: ·)

theorem mem_partitions {l : List ℕ} {k c : ℕ} (hk : l.length ≤ k) (hl : l.Pairwise (· ≤ ·)) (hc : ∀ d ∈ l, c ≤ d)
    (hc0 : 0 < c) : l ∈ partitions k c l.sum := by
  induction l generalizing k c with
  | nil => cases k <;> simp [partitions]
  | cons d l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    have hd : c ≤ d := hc d List.mem_cons_self
    rw [List.pairwise_cons] at hl
    have h1 := ih (k := k) (c := d) (by simpa using hk) hl.2 hl.1 (by omega)
    rw [partitions, List.sum_cons, ite_eq_right (by omega), List.mem_flatMap]
    refine ⟨d, ?_, List.mem_map.2 ⟨l, ?_, rfl⟩⟩
    · rw [List.mem_filter, List.mem_range]
      exact ⟨by omega, by simpa using hd⟩
    · rwa [Nat.add_sub_cancel_left]

/-- The shapes of order `n ≤ 14` with at least one cycle, and with the cycles sorted by length. -/
def shapes (n : ℕ) : List (ℕ × List ℕ) :=
  (List.range' 2 (n - 4)).flatMap fun a ↦ (partitions 4 3 (n - a)).map fun cs ↦ (a, cs)

theorem mem_shapes {σ : Shape} (hn : σ.order ≤ 14) (hk : 1 ≤ σ.k) (hc : Monotone σ.c) :
    (σ.a + 2, σ.lens) ∈ shapes σ.order := by
  have h1 := σ.order_eq
  have h2 : ∀ d ∈ σ.lens, 3 ≤ d := by
    intro d hd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hd
    exact Nat.le_add_left 3 _
  have h3 : σ.lens.length * 3 ≤ σ.lens.sum := by
    simpa using List.length_nsmul_le_sum σ.lens 3 h2
  rw [σ.lens_length] at h3
  rw [shapes, List.mem_flatMap]
  refine ⟨σ.a + 2, ?_, List.mem_map.2 ⟨σ.lens, ?_, rfl⟩⟩
  · rw [List.mem_range'_1]
    omega
  · have h4 : σ.order - (σ.a + 2) = σ.lens.sum := by omega
    rw [h4]
    refine mem_partitions (by rw [σ.lens_length]; omega) ?_ h2 (by decide)
    rw [Shape.lens, List.pairwise_ofFn]
    exact fun i j hij ↦ Nat.add_le_add_right (hc hij.le) 3

/-- If all shapes of an order are excluded, no graph is admissible for a shape of this order. -/
theorem not_admissible_of_excluded {σ : Shape} (hn : σ.order ≤ 14) (hk : 1 ≤ σ.k) (hc : Monotone σ.c)
    (h : ∀ s ∈ shapes σ.order, Excluded s.1 s.2) (G : SimpleGraph σ.Pos) : ¬ Admissible σ G := by
  obtain ⟨d, core, lemmas, h1⟩ := h _ (mem_shapes hn hk hc)
  exact not_admissible_of_check h1

end LeafConnectedness
