module

public import LeafConnectedness.Certificates.Order20
public import LeafConnectedness.Classification
public import LeafConnectedness.TwoExamples

/-!
# The list of the graphs on 20 vertices

Let `e` be one of the two connected cubic multigraphs without a bridge on four vertices, `tetra` or `ring 1`. A graph
that contains `core e 2`, and in which each port is adjacent to at least one of the two hubs, is 3-leaf-connected
(`leafConnected_tetra`, `leafConnected_ring`). So for `k = 3` the necessary conditions in `LeafConnected.exists_core` are
sufficient. The complete list is `twenty_iff` in `FourVertices.lean`.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

instance {ι τ : Type*} [DecidableEq ι] [DecidableEq τ] (e : ι × Fin 3 ≃ τ × Bool) (m : ℕ) :
    DecidableRel (core e m).Adj := fun p q ↦
  match p, q with
  | .inl a, .inl b => inferInstanceAs (Decidable ((inflate e).Adj a b))
  | .inl (.inr _), .inr _ => inferInstanceAs (Decidable True)
  | .inr _, .inl (.inr _) => inferInstanceAs (Decidable True)
  | .inl (.inl _), .inr _ => inferInstanceAs (Decidable False)
  | .inr _, .inl (.inl _) => inferInstanceAs (Decidable False)
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- The numbering of the vertices that the certificates use, for `tetra`. -/
def numTetra : Fin 20 ≃ ((Fin 4 × Fin 3) ⊕ Fin 6) ⊕ Fin 2 :=
  ((((finProdFinEquiv (m := 4) (n := 3)).sumCongr (Equiv.refl (Fin 6))).trans finSumFinEquiv).sumCongr
    (Equiv.refl (Fin 2)) |>.trans (finSumFinEquiv (m := 4 * 3 + 6) (n := 2))).symm

/-- The numbering of the vertices that the certificates use, for `ring 1`. -/
def numRing : Fin 20 ≃ (((Fin 2 × Bool) × Fin 3) ⊕ (Fin 2 × Fin 3)) ⊕ Fin 2 :=
  ((((((Equiv.refl (Fin 2)).prodCongr finTwoEquiv.symm).trans (finProdFinEquiv (m := 2) (n := 2))).prodCongr
    (Equiv.refl (Fin 3))).trans (finProdFinEquiv (m := 2 * 2) (n := 3))).sumCongr
      (finProdFinEquiv (m := 2) (n := 3)) |>.trans finSumFinEquiv |>.sumCongr
        (Equiv.refl (Fin 2)) |>.trans (finSumFinEquiv (m := 2 * 2 * 3 + 2 * 3) (n := 2))).symm

theorem core_tetra : ∀ u v : Fin 20, u ≠ v → tetraCore.testBit (eidx u v) = true →
    (core tetra 2).Adj (numTetra u) (numTetra v) := by decide +kernel

theorem core_ring : ∀ u v : Fin 20, u ≠ v → ringCore.testBit (eidx u v) = true →
    (core (ring 1) 2).Adj (numRing u) (numRing v) := by decide +kernel

/-- Every graph in the list for `K₄` is 3-leaf-connected. -/
theorem leafConnected_tetra {G : SimpleGraph (((Fin 4 × Fin 3) ⊕ Fin 6) ⊕ Fin 2)} (h : core tetra 2 ≤ G)
    (hp : ∀ p, G.Adj (.inl (.inl p)) (.inr 0) ∨ G.Adj (.inl (.inl p)) (.inr 1)) : LeafConnected G 3 := by
  obtain ⟨l, hl⟩ := checkAll_tetra
  have h1 : LeafConnected (G.comap numTetra) 3 := by
    refine Twenty.leafConnected_of_checkAll hl (fun u v huv h2 ↦ h (core_tetra u v huv h2)) fun p hp' ↦ ?_
    have h2 : ∀ p : Fin 20, p.val < 12 → ∃ q, numTetra p = .inl (.inl q) := by decide +kernel
    obtain ⟨q, hq⟩ := h2 p hp'
    simp only [comap_adj, hq]
    exact hp q
  have h2 := h1.comap numTetra.symm
  have h3 : (G.comap numTetra).comap numTetra.symm = G := by ext; simp
  rwa [h3] at h2

/-- Every graph in the list for the ring is 3-leaf-connected. -/
theorem leafConnected_ring {G : SimpleGraph ((((Fin 2 × Bool) × Fin 3) ⊕ (Fin 2 × Fin 3)) ⊕ Fin 2)}
    (h : core (ring 1) 2 ≤ G)
    (hp : ∀ p, G.Adj (.inl (.inl p)) (.inr 0) ∨ G.Adj (.inl (.inl p)) (.inr 1)) : LeafConnected G 3 := by
  obtain ⟨l, hl⟩ := checkAll_ring
  have h1 : LeafConnected (G.comap numRing) 3 := by
    refine Twenty.leafConnected_of_checkAll hl (fun u v huv h2 ↦ h (core_ring u v huv h2)) fun p hp' ↦ ?_
    have h2 : ∀ p : Fin 20, p.val < 12 → ∃ q, numRing p = .inl (.inl q) := by decide +kernel
    obtain ⟨q, hq⟩ := h2 p hp'
    simp only [comap_adj, hq]
    exact hp q
  have h2 := h1.comap numRing.symm
  have h3 : (G.comap numRing).comap numRing.symm = G := by ext; simp
  rwa [h3] at h2

end LeafConnectedness
