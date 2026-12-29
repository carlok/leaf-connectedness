module

public import LeafConnectedness.General
public import LeafConnectedness.UpToTwelve

/-!
# The smallest order is 20

* `structure_theorem`: Theorem 3.1 of `PROOFS.md`, with no hypothesis beyond its own.
* `smallest_order`: a graph that is 3-leaf-connected but not Hamilton-connected has at least 20 vertices,
  and there is one with 20. The only hypothesis is `SearchResult`, the outcome of the SAT search: no graph is
  admissible for a shape of order 13 to 19. For the orders 7 to 12 this is proved in `UpToTwelve.lean`.
* `searchResult_iff`: this hypothesis is equivalent to the lower bound, so it asks for no more than is
  needed.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

/-- **Theorem 3.1.** Let `G` be 3-leaf-connected with fewer than 20 vertices, and let `x` and `y` be two
vertices with no Hamiltonian path between them. Then `G` contains an `x`–`y` path and at least one cycle,
all disjoint, that together contain every vertex. -/
theorem structure_theorem {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (h : LeafConnected G 3) (hn : Fintype.card V < 20) {x y : V} (hxy : x ≠ y)
    (hham : ¬ ∃ p : G.Walk x y, p.IsHamiltonian) : ∃ σ φ, 1 ≤ σ.k ∧ IsCover G x y σ φ := by
  obtain ⟨σ, φ, hσ⟩ := h.hasCover le_rfl hn hxy
  exact ⟨σ, φ, Nat.pos_of_ne_zero fun hk ↦ hham (hσ.isHamiltonian hk), hσ⟩

/-- What the SAT search shows beyond order 12: for each shape of order 13 to 19 with at least one cycle, and with
its cycles sorted by length, no graph satisfies the constraints of the search. -/
def SearchResult : Prop :=
  ∀ σ : Shape, 13 ≤ σ.order → σ.order ≤ 19 → 1 ≤ σ.k → Monotone σ.c →
    ∀ G : SimpleGraph σ.Pos, ¬ Admissible σ G

/-- Below 20 vertices, 3-leaf-connected graphs are Hamilton-connected. -/
theorem LeafConnected.hamiltonConnected (hsat : SearchResult) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h : LeafConnected G 3) (hn : Fintype.card V < 20) : HamiltonConnected G := by
  by_cases h12 : Fintype.card V ≤ 12
  · exact h.hamiltonConnected_of_card_le_twelve h12
  intro x y hxy
  by_contra hham
  obtain ⟨σ, hσ, hk, hc, G', hG'⟩ := exists_admissible h (by omega) hn hxy hham
  exact hsat σ (by omega) (by omega) hk hc G' hG'

/-- A Hamiltonian path is a cover without cycles. -/
theorem exists_isCover_of_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {x y : V} (hxy : x ≠ y) {p : G.Walk x y} (hp : p.IsHamiltonian) :
    ∃ σ φ, σ.k = 0 ∧ IsCover G x y σ φ := by
  have hlen := hp.length_eq
  have h0 : p.length ≠ 0 := fun h0 ↦ hxy (Walk.eq_of_length_eq_zero h0)
  obtain ⟨a, ha⟩ : ∃ a, p.length = a + 1 := ⟨p.length - 1, by omega⟩
  let g : Fin (a + 2) → V := fun i ↦ p.getVert i
  have hg : g.Bijective := by
    refine (Fintype.bijective_iff_injective_and_card g).2 ⟨fun i j hij ↦ Fin.ext ?_, ?_⟩
    · exact hp.isPath.getVert_injOn (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) hij
    · rw [Fintype.card_fin]
      omega
  refine ⟨⟨a, 0, Fin.elim0⟩, (Equiv.sumEmpty _ _).trans (Equiv.ofBijective g hg), rfl,
    p.getVert_zero, ?_, fun i ↦ p.adj_getVert_succ (by
      have h1 : i.val < a + 1 := i.2
      change i.val < p.length
      omega),
    fun i ↦ i.elim0⟩
  change p.getVert (Fin.last (a + 1)).val = y
  rw [Fin.val_last, ← ha, p.getVert_length]

/-- The hypothesis `SearchResult` is equivalent to the lower bound. -/
theorem searchResult_iff : SearchResult ↔
    ∀ n < 20, ∀ G : SimpleGraph (Fin n), LeafConnected G 3 → HamiltonConnected G := by
  refine ⟨fun h n hn G hG ↦ hG.hamiltonConnected h (by simpa using hn), fun h σ _ hσ hk _ G hG ↦ ?_⟩
  let e : Fin σ.order ≃ σ.Pos := (Fintype.equivFinOfCardEq σ.card_pos).symm
  have hne : e.symm (.inl 0) ≠ e.symm (.inl (Fin.last _)) := e.symm.injective.ne (by simp [Fin.ext_iff])
  obtain ⟨p, hp⟩ := h _ (by omega) _ (hG.leaf.comap e) _ _ hne
  obtain ⟨τ, ψ, hτ, hτ'⟩ := exists_isCover_of_isHamiltonian hne hp
  have h1 := hτ'.of_comap
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
  have h2 := hG.smallest τ _ h1
  omega

/-- **The smallest order of a graph that is 3-leaf-connected but not Hamilton-connected is 20**, given the
outcome of the SAT search. -/
theorem smallest_order (hsat : SearchResult) :
    IsLeast {n | ∃ G : SimpleGraph (Fin n), LeafConnected G 3 ∧ ¬ HamiltonConnected G} 20 := by
  refine ⟨exists_not_hamiltonConnected le_rfl, ?_⟩
  rintro n ⟨G, hG, hG'⟩
  by_contra hn
  exact hG' (hG.hamiltonConnected hsat (by simpa using hn))

/-- The 20-vertex graph of de Azevedo, Colucci and Wakabayashi is 3-leaf-connected and not
Hamilton-connected. -/
theorem paperGraph_example :
    LeafConnected (join (inflate tetra) 2) 3 ∧ ¬ HamiltonConnected (join (inflate tetra) 2) := by
  obtain ⟨h1, h2, h3, -⟩ := inflate_extremal (k := 3) (by decide) tetra_connected (by decide)
  exact ⟨h2, fun h ↦ h3 2 (by decide) ((hamiltonConnected_iff (by rw [h1]; decide)).1 h)⟩

end LeafConnectedness
