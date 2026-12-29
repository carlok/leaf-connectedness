module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.ChainOfFn
public import LeafConnectedness.Cover

/-!
# The search by skeleton is complete

Section 4 of `PROOFS.md`. `Admissible σ G` lists the constraints that the SAT search (`src/bin/cegar.rs`,
re-checked by `checks/certify.py`) puts on a graph `G` whose vertices are the positions of the shape `σ`.
`exists_admissible`: an example on 5 to 19 vertices gives a graph that satisfies all of them, for some
shape of the same order with at least one cycle and cycles sorted by length.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

/-- The constraints of the search for the shape `σ`, with the letters of the clause families. The vertices
are the positions of the skeleton, so the skeleton is in place. -/
structure Admissible (σ : Shape) (G : SimpleGraph σ.Pos) : Prop where
  /-- `S`: the edges of the skeleton are present, -/
  skeleton : IsCover G (.inl 0) (.inl (Fin.last _)) σ (Equiv.refl _)
  /-- `S`: and so is the edge between the two ends of the path. -/
  ends : G.Adj (.inl 0) (.inl (Fin.last _))
  /-- `D`: every vertex has at least four neighbours. -/
  degree : ∀ v, 4 ≤ (G.neighborSet v).ncard
  /-- `H` and `C`: no cover with the same ends has fewer cycles, or equally many cycles and a shorter
  path. A Hamiltonian path is a cover without cycles. -/
  smallest : ∀ τ ψ, IsCover G (.inl 0) (.inl (Fin.last _)) τ ψ →
    σ.k < τ.k ∨ σ.k = τ.k ∧ σ.a ≤ τ.a
  /-- `N`: every triple is the leaf set of a spanning tree. -/
  leaf : LeafConnected G 3
  /-- `B`: if a vertex of the path is adjacent to a cycle, then it is adjacent to the first vertex of that
  cycle, or an earlier vertex of the path is adjacent to the cycle. -/
  rotate : ∀ (i : Fin σ.k) (p : Fin (σ.a + 2)) (j : Fin (σ.c i + 3)), G.Adj (.inl p) (.inr ⟨i, j⟩) →
    G.Adj (.inl p) (.inr ⟨i, 0⟩) ∨ ∃ q < p, ∃ j', G.Adj (.inl q) (.inr ⟨i, j'⟩)
  /-- `B`: if the `p`-th vertex of the path from the end is adjacent to the first cycle, then so is one of
  the first `p` vertices. -/
  reverse : ∀ i : Fin σ.k, i.val = 0 → ∀ (p : Fin (σ.a + 2)) (j : Fin (σ.c i + 3)),
    G.Adj (.inl p.rev) (.inr ⟨i, j⟩) → ∃ q ≤ p, ∃ j', G.Adj (.inl q) (.inr ⟨i, j'⟩)

/-! ### Transport -/

/-- `k`-leaf-connectedness is invariant under relabelling. -/
theorem LeafConnected.comap {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {k : ℕ}
    (h : LeafConnected G k) (φ : W ≃ V) : LeafConnected (G.comap φ) k := by
  refine ⟨by rw [Fintype.card_congr φ]; exact h.1, fun X hX ↦ ?_⟩
  obtain ⟨T, hT, hT1, hT2⟩ := h.2 (X.map φ.toEmbedding) (by rw [card_map, hX])
  refine ⟨T.comap φ, fun u v huv ↦ hT huv, (Iso.comap φ T).isTree_iff.2 hT1, fun v ↦ ?_⟩
  have h1 : v ∈ X ↔ φ v ∈ X.map φ.toEmbedding := by simp
  rw [h1, hT2]
  constructor
  · rintro ⟨w, hw, hw'⟩
    refine ⟨φ.symm w, ?_, fun u hu ↦ ?_⟩
    · simpa using hw
    · rw [Equiv.eq_symm_apply]
      exact hw' _ hu
  · rintro ⟨w, hw, hw'⟩
    refine ⟨φ w, hw, fun u hu ↦ ?_⟩
    rw [← Equiv.symm_apply_eq]
    refine hw' _ ?_
    simpa using hu

variable {V : Type*} {G : SimpleGraph V} {x y : V} {σ : Shape} {φ : σ.Pos ≃ V}

/-- A cover of the relabelled graph is a cover of the graph. -/
theorem IsCover.of_comap {W : Type*} {φ : W ≃ V} {u v : W} {τ : Shape} {ψ : τ.Pos ≃ W}
    (h : IsCover (G.comap φ) u v τ ψ) : IsCover G (φ u) (φ v) τ (ψ.trans φ) where
  first := by simp [h.first]
  last := by simp [h.last]
  path i := h.path i
  cycle i j := h.cycle i j

/-- The positions in the opposite direction of the path. -/
def revPos (σ : Shape) : σ.Pos ≃ σ.Pos := Equiv.sumCongr Fin.revPerm (Equiv.refl _)

/-- Walking the path backwards. -/
theorem IsCover.rev (h : IsCover G x y σ φ) : IsCover G y x σ ((revPos σ).trans φ) where
  first := by simpa [revPos] using h.last
  last := by simpa [revPos] using h.first
  path i := by
    have := (h.path i.rev).symm
    simpa [revPos, Fin.rev_castSucc, Fin.rev_succ] using this
  cycle i j := h.cycle i j

/-- The positions with each cycle rotated. -/
def rotPos (σ : Shape) (r : ∀ i, Fin (σ.c i + 3)) : σ.Pos ≃ σ.Pos :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun i ↦ Equiv.addRight (r i))

/-- Rotating the cycles. -/
theorem IsCover.rot (h : IsCover G x y σ φ) (r : ∀ i, Fin (σ.c i + 3)) :
    IsCover G x y σ ((rotPos σ r).trans φ) where
  first := h.first
  last := h.last
  path i := h.path i
  cycle i j := by
    have := h.cycle i (j + r i)
    change G.Adj (φ (.inr ⟨i, j + r i⟩)) (φ (.inr ⟨i, j + 1 + r i⟩))
    rwa [add_right_comm]

/-- The cycles can be sorted by length. -/
theorem IsCover.sort (h : IsCover G x y σ φ) :
    ∃ τ ψ, IsCover G x y τ ψ ∧ τ.k = σ.k ∧ τ.a = σ.a ∧ Monotone τ.c := by
  refine ⟨⟨σ.a, σ.k, σ.c ∘ Tuple.sort σ.c⟩,
    (Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaCongrLeft (β := fun i ↦ Fin (σ.c i + 3))
      (Tuple.sort σ.c))).trans φ, ⟨h.first, h.last, h.path, fun i j ↦ h.cycle _ j⟩, rfl, rfl,
    Tuple.monotone_sort σ.c⟩

/-- A cover without cycles is a Hamiltonian path. -/
theorem IsCover.isHamiltonian [DecidableEq V] (h : IsCover G x y σ φ) (hk : σ.k = 0) :
    ∃ p : G.Walk x y, p.IsHamiltonian := by
  let l : List V := List.ofFn fun i : Fin (σ.a + 2) ↦ φ (.inl i)
  have hne : l ≠ [] := by simp [l]
  have hch : l.IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i hi
    exact h.path ⟨i, by omega⟩
  have hx : l.head hne = x := by
    rw [← h.first]
    simp [l]
  have hy : l.getLast hne = y := by
    rw [← h.last]
    simp only [l, List.getLast_ofFn]
    rfl
  refine ⟨(Walk.ofSupport l hne hch).copy hx hy, ?_⟩
  rw [Walk.isHamiltonian_copy, Walk.isHamiltonian_iff_isPath_and_forall_mem_support,
    Walk.isPath_def, Walk.support_ofSupport]
  refine ⟨List.nodup_ofFn.2 fun i j hij ↦ by simpa using hij, fun v ↦ ?_⟩
  rw [List.mem_ofFn]
  obtain ⟨p, rfl⟩ := φ.surjective v
  rcases p with i | ⟨i, _⟩
  · exact ⟨i, rfl⟩
  · exact absurd i.2 (by omega)

/-! ### Symmetry breaking -/

/-- The path vertex `p` is adjacent to the cycle `i`. -/
def Attached (G : SimpleGraph V) (φ : σ.Pos ≃ V) (i : Fin σ.k) (p : Fin (σ.a + 2)) : Prop :=
  ∃ j, G.Adj (φ (.inl p)) (φ (.inr ⟨i, j⟩))

/-- Walk the path in one direction or in the other: then the first cycle is attached early. -/
theorem exists_reverse (G : SimpleGraph V) (φ : σ.Pos ≃ V) (i : Fin σ.k) :
    (∀ p : Fin (σ.a + 2), Attached G φ i p.rev → ∃ q ≤ p, Attached G φ i q) ∨
      ∀ p : Fin (σ.a + 2), Attached G ((revPos σ).trans φ) i p.rev →
        ∃ q ≤ p, Attached G ((revPos σ).trans φ) i q := by
  classical
  have hr : ∀ p, Attached G ((revPos σ).trans φ) i p ↔ Attached G φ i p.rev := fun p ↦ Iff.rfl
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨p, hp, hp'⟩, q, hq, hq'⟩ := hcon
  rw [hr, Fin.rev_rev] at hq
  have h1 : p < q := by
    by_contra h2
    exact hp' q (not_lt.1 h2) hq
  exact hq' p h1.le ((hr p).2 hp)

/-- Rotate each cycle so that its first vertex is adjacent to the first path vertex that is adjacent to
the cycle at all. -/
theorem exists_rotation (G : SimpleGraph V) (φ : σ.Pos ≃ V) : ∃ r : ∀ i, Fin (σ.c i + 3),
    ∀ i p, Attached G φ i p → (∀ q < p, ¬ Attached G φ i q) →
      G.Adj (φ (.inl p)) (φ (.inr ⟨i, r i⟩)) := by
  classical
  have : ∀ i, ∃ r : Fin (σ.c i + 3), ∀ p, Attached G φ i p → (∀ q < p, ¬ Attached G φ i q) →
      G.Adj (φ (.inl p)) (φ (.inr ⟨i, r⟩)) := by
    intro i
    by_cases hex : ∃ p, Attached G φ i p ∧ ∀ q < p, ¬ Attached G φ i q
    · obtain ⟨p, ⟨j, hj⟩, hp⟩ := hex
      refine ⟨j, fun q hq hq' ↦ ?_⟩
      obtain rfl : q = p := le_antisymm (not_lt.1 fun h ↦ hq' p h ⟨j, hj⟩) (not_lt.1 fun h ↦ hp q h hq)
      exact hj
    · exact ⟨0, fun q hq hq' ↦ absurd ⟨q, hq, hq'⟩ hex⟩
  choose r hr using this
  exact ⟨r, hr⟩

/-! ### Completeness -/

variable [Fintype V] [DecidableEq V]

/-- Adding the edge `xy` creates no Hamiltonian `x`–`y` path on three or more vertices. -/
theorem no_isHamiltonian_sup_edge (hn : 3 ≤ Fintype.card V)
    (hham : ¬ ∃ p : G.Walk x y, p.IsHamiltonian) (h : IsCover (G ⊔ edge x y) x y σ φ) : σ.k ≠ 0 := by
  intro hk
  refine hham (IsCover.isHamiltonian (σ := σ) (φ := φ) ⟨h.first, h.last, fun i ↦ ?_, fun i ↦ ?_⟩ hk)
  · rcases h.path i with h1 | h1
    · exact h1
    · exfalso
      have hcard : σ.a + 2 = Fintype.card V := by
        rw [← Fintype.card_congr φ, σ.card_pos, Shape.order]
        have : IsEmpty (Fin σ.k) := by rw [hk]; infer_instance
        simp
      rw [edge_adj, ← h.first, ← h.last] at h1
      simp only [φ.injective.eq_iff, Sum.inl.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
        Fin.val_zero, Fin.val_last] at h1
      omega
  · exact absurd i.2 (by omega)

/-- Section 4: an example on 5 to 19 vertices gives an admissible graph for some shape. -/
theorem exists_admissible (h : LeafConnected G 3) (hn5 : 5 ≤ Fintype.card V)
    (hn20 : Fintype.card V < 20) (hxy : x ≠ y) (hham : ¬ ∃ p : G.Walk x y, p.IsHamiltonian) :
    ∃ σ : Shape, σ.order = Fintype.card V ∧ 1 ≤ σ.k ∧ Monotone σ.c ∧
      ∃ G' : SimpleGraph σ.Pos, Admissible σ G' := by
  classical
  set G₁ := G ⊔ edge x y with hG₁
  have h₁ : LeafConnected G₁ 3 := h.mono le_sup_left
  have hxy₁ : G₁.Adj x y := Or.inr (by simp [edge_adj, hxy])
  -- Theorem 3.1: there is a cover
  have hex : HasCover G₁ x y := by
    rw [hasCover_iff hxy]
    by_contra hno
    exact absurd (ten_mul_le_card le_rfl h₁ hn5 hxy hno) (by omega)
  -- a smallest one
  have hex1 : ∃ k, ∃ σ φ, IsCover G₁ x y σ φ ∧ σ.k = k := by
    obtain ⟨σ, φ, hσ⟩ := hex
    exact ⟨_, σ, φ, hσ, rfl⟩
  have hex2 : ∃ a, ∃ σ φ, IsCover G₁ x y σ φ ∧ σ.k = Nat.find hex1 ∧ σ.a = a := by
    obtain ⟨σ, φ, hσ, hk⟩ := Nat.find_spec hex1
    exact ⟨_, σ, φ, hσ, hk, rfl⟩
  obtain ⟨σ₀, φ₀, hσ₀, hk₀, ha₀⟩ := Nat.find_spec hex2
  have hmin₀ : ∀ τ ψ, IsCover G₁ x y τ ψ → σ₀.k < τ.k ∨ σ₀.k = τ.k ∧ σ₀.a ≤ τ.a := by
    intro τ ψ hτ
    have h2 : Nat.find hex1 ≤ τ.k := Nat.find_min' hex1 ⟨τ, ψ, hτ, rfl⟩
    rcases h2.lt_or_eq with h3 | h3
    · exact Or.inl (hk₀ ▸ h3)
    · refine Or.inr ⟨hk₀.trans h3, ?_⟩
      rw [ha₀]
      exact Nat.find_min' hex2 ⟨τ, ψ, hτ, h3.symm, rfl⟩
  -- with its cycles sorted by length
  obtain ⟨σ, φ₁, hσ₁, hk₁, ha₁, hmono⟩ := hσ₀.sort
  have hmin₁ : ∀ τ ψ, IsCover G₁ x y τ ψ → σ.k < τ.k ∨ σ.k = τ.k ∧ σ.a ≤ τ.a := by
    rw [hk₁, ha₁]
    exact hmin₀
  have hk : σ.k ≠ 0 := no_isHamiltonian_sup_edge (by omega) hham hσ₁
  let i₀ : Fin σ.k := ⟨0, Nat.pos_of_ne_zero hk⟩
  -- walked in the right direction
  have hdir : ∃ u v φ₂, IsCover G₁ u v σ φ₂ ∧ G₁.Adj u v ∧
      (∀ τ ψ, IsCover G₁ u v τ ψ → σ.k < τ.k ∨ σ.k = τ.k ∧ σ.a ≤ τ.a) ∧
      ∀ p : Fin (σ.a + 2), Attached G₁ φ₂ i₀ p.rev → ∃ q ≤ p, Attached G₁ φ₂ i₀ q := by
    rcases exists_reverse G₁ φ₁ i₀ with h2 | h2
    · exact ⟨x, y, φ₁, hσ₁, hxy₁, hmin₁, h2⟩
    · exact ⟨y, x, _, hσ₁.rev, hxy₁.symm, fun τ ψ hτ ↦ hmin₁ τ _ hτ.rev, h2⟩
  obtain ⟨u, v, φ₂, hσ₂, huv, hmin₂, hrev⟩ := hdir
  -- and with each cycle rotated
  obtain ⟨r, hr⟩ := exists_rotation G₁ φ₂
  set φ := (rotPos σ r).trans φ₂ with hφ
  have hσ : IsCover G₁ u v σ φ := hσ₂.rot r
  have hatt : ∀ i p, Attached G₁ φ i p ↔ Attached G₁ φ₂ i p := by
    intro i p
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j + r i, hj⟩
    · rintro ⟨j, hj⟩
      refine ⟨j - r i, ?_⟩
      change G₁.Adj (φ₂ (.inl p)) (φ₂ (.inr ⟨i, j - r i + r i⟩))
      rwa [sub_add_cancel]
  have hleaf : LeafConnected (G₁.comap φ) 3 := h₁.comap φ
  have hcard : σ.order = Fintype.card V := by rw [← σ.card_pos, Fintype.card_congr φ]
  refine ⟨σ, hcard, Nat.pos_of_ne_zero hk, hmono, G₁.comap φ, ?_, ?_, ?_, ?_, hleaf, ?_, ?_⟩
  · exact ⟨rfl, rfl, hσ.path, hσ.cycle⟩
  · change G₁.Adj (φ (.inl 0)) (φ (.inl (Fin.last _)))
    rwa [hσ.first, hσ.last]
  · intro w
    rw [← nb_univ_eq_ncard]
    exact hleaf.le_nb (by rw [Fintype.card_congr φ]; exact hn5) w
  · intro τ ψ hτ
    have h2 := hτ.of_comap
    rw [hσ.first, hσ.last] at h2
    exact hmin₂ τ _ h2
  · intro i p j hj
    by_cases hp : ∃ q < p, Attached G₁ φ i q
    · obtain ⟨q, hq, j', hj'⟩ := hp
      exact Or.inr ⟨q, hq, j', hj'⟩
    · push Not at hp
      left
      have h2 := hr i p ((hatt i p).1 ⟨j, hj⟩) fun q hq hq' ↦ hp q hq ((hatt i q).2 hq')
      change G₁.Adj (φ₂ (.inl p)) (φ₂ (.inr ⟨i, 0 + r i⟩))
      rwa [zero_add]
  · intro i hi p j hj
    obtain rfl : i = i₀ := Fin.ext hi
    obtain ⟨q, hq, hq'⟩ := hrev p ((hatt i₀ p.rev).1 ⟨j, hj⟩)
    obtain ⟨j', hj'⟩ := (hatt i₀ q).2 hq'
    exact ⟨q, hq, j', hj'⟩

end LeafConnectedness
