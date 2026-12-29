module

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# `k`-leaf-connected graphs

The two definitions of the project. Everything else is a theorem about them.
-/

@[expose] public section

open SimpleGraph

namespace LeafConnectedness

variable {V : Type*}

/-- `G` is `k`-leaf-connected: it has more than `k` vertices, and every set of `k` vertices is
exactly the set of leaves of some spanning tree of `G`. (A leaf is a vertex with exactly one
neighbour in the tree.) -/
def LeafConnected [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧
    ∀ X : Finset V, X.card = k → ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ X ↔ ∃! w, T.Adj v w

/-- `G` is Hamilton-connected: any two different vertices are the ends of a Hamiltonian path. -/
def HamiltonConnected [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ x y, x ≠ y → ∃ p : G.Walk x y, p.IsHamiltonian

theorem LeafConnected.mono [Fintype V] {G G' : SimpleGraph V} {k : ℕ} (h : LeafConnected G k)
    (hle : G ≤ G') : LeafConnected G' k :=
  ⟨h.1, fun X hX ↦ let ⟨T, hT, h1⟩ := h.2 X hX; ⟨T, hT.trans hle, h1⟩⟩

end LeafConnectedness
