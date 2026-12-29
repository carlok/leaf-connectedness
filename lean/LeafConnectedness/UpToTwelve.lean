module

public import LeafConnectedness.Certificates.Order07
public import LeafConnectedness.Certificates.Order08
public import LeafConnectedness.Certificates.Order09
public import LeafConnectedness.Certificates.Order10
public import LeafConnectedness.Certificates.Order11
public import LeafConnectedness.Certificates.Order12
public import LeafConnectedness.Small

/-!
# Up to twelve vertices

For the orders 7 to 12 the result of the SAT search is a theorem: Lean's kernel has checked a certificate for every
shape. So a 3-leaf-connected graph on at most twelve vertices is Hamilton-connected.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

/-- No graph is admissible for a shape of order 7 to 12. -/
theorem not_admissible_of_order_le_twelve {σ : Shape} (h7 : 7 ≤ σ.order) (h12 : σ.order ≤ 12) (hk : 1 ≤ σ.k)
    (hc : Monotone σ.c) (G : SimpleGraph σ.Pos) : ¬ Admissible σ G := by
  refine not_admissible_of_excluded (by omega) hk hc ?_ G
  obtain h | h | h | h | h | h : σ.order = 7 ∨ σ.order = 8 ∨ σ.order = 9 ∨ σ.order = 10 ∨ σ.order = 11 ∨
      σ.order = 12 := by omega
  all_goals rw [h]
  exacts [excluded_order_7, excluded_order_8, excluded_order_9, excluded_order_10, excluded_order_11, excluded_order_12]

/-- Up to twelve vertices, 3-leaf-connected graphs are Hamilton-connected. -/
theorem LeafConnected.hamiltonConnected_of_card_le_twelve {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (h : LeafConnected G 3) (hn : Fintype.card V ≤ 12) : HamiltonConnected G := by
  by_cases h6 : Fintype.card V ≤ 6
  · exact h.hamiltonConnected_of_card_le_six h6
  intro x y hxy
  by_contra hham
  obtain ⟨σ, hσ, hk, hc, G', hG'⟩ := exists_admissible h (by omega) (by omega) hxy hham
  exact not_admissible_of_order_le_twelve (by omega) (by omega) hk hc G' hG'

end LeafConnectedness
