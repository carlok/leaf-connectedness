module

public import LeafConnectedness.Search

/-!
# The clauses of the search

`checks/certify.py` accepts a clause only if it belongs to one of six families (`check_lines`). Here is each
family for an admissible graph `G`, so every clause that the certifier accepts holds in `G`. The variables are
the pairs of vertices; "present" means adjacent in `G`. In the program, the vertices of the path are
`0, 2, 3, …, a - 1, 1`, and the cycles are the blocks after them; here they are the positions of the shape.

| tag | clause | theorem |
|---|---|---|
| `S` | an edge of the skeleton, or the edge `01`, is present | `clause_S_path`, `clause_S_cycle`, `clause_S_ends` |
| `D` | one of `n - 4` edges at a vertex is present | `clause_D` |
| `H`, `C` | an edge of a smaller cover, or of a Hamiltonian path, is absent | `clause_HC` |
| `B` | symmetry breaking | `clause_B_rotate`, `clause_B_reverse` |
| `N` | a non-edge of a graph `F` without some 3-leaf tree is present | `clause_N` |
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

namespace Admissible

variable {σ : Shape} {G : SimpleGraph σ.Pos}

theorem clause_S_path (h : Admissible σ G) (i : Fin (σ.a + 1)) :
    G.Adj (.inl i.castSucc) (.inl i.succ) := h.skeleton.path i

theorem clause_S_cycle (h : Admissible σ G) (i : Fin σ.k) (j : Fin (σ.c i + 3)) :
    G.Adj (.inr ⟨i, j⟩) (.inr ⟨i, j + 1⟩) := h.skeleton.cycle i j

theorem clause_S_ends (h : Admissible σ G) : G.Adj (.inl 0) (.inl (Fin.last _)) := h.ends

/-- `D`: a vertex has a neighbour among any `n - 4` other vertices. -/
theorem clause_D (h : Admissible σ G) (v : σ.Pos) (A : Finset σ.Pos) (hv : v ∉ A)
    (hA : #A + 4 = σ.order) : ∃ a ∈ A, G.Adj v a := by
  classical
  by_contra hno
  push Not at hno
  have h1 := h.degree v
  rw [← nb_univ_eq_ncard, nb_def] at h1
  have h2 : Disjoint (insert v A) ({u | G.Adj v u} : Finset σ.Pos) := by
    rw [Finset.disjoint_left]
    intro u hu hu'
    rcases mem_insert.1 hu with rfl | hu
    · exact G.loopless.irrefl _ (mem_filter.1 hu').2
    · exact hno u hu (mem_filter.1 hu').2
  have h3 := card_le_univ (insert v A ∪ ({u | G.Adj v u} : Finset σ.Pos))
  rw [card_union_of_disjoint h2, card_insert_of_notMem hv, σ.card_pos] at h3
  omega

/-- `H` and `C`: let `ψ` place a path between the two ends and cycles, together all vertices, with fewer
cycles than the skeleton or equally many and a shorter path. Then one of these edges is absent. The program
leaves out the edges of the skeleton, which are present. -/
theorem clause_HC (h : Admissible σ G) (τ : Shape) (ψ : τ.Pos ≃ σ.Pos)
    (hends : ψ (.inl 0) = .inl 0 ∧ ψ (.inl (Fin.last _)) = .inl (Fin.last _) ∨
      ψ (.inl 0) = .inl (Fin.last _) ∧ ψ (.inl (Fin.last _)) = .inl 0)
    (hlt : τ.k < σ.k ∨ τ.k = σ.k ∧ τ.a < σ.a) :
    (∃ i : Fin (τ.a + 1), ¬ G.Adj (ψ (.inl i.castSucc)) (ψ (.inl i.succ))) ∨
      ∃ (i : Fin τ.k) (j : Fin (τ.c i + 3)), ¬ G.Adj (ψ (.inr ⟨i, j⟩)) (ψ (.inr ⟨i, j + 1⟩)) := by
  by_contra hno
  push Not at hno
  have h1 : σ.k < τ.k ∨ σ.k = τ.k ∧ σ.a ≤ τ.a := by
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h.smallest τ ψ ⟨h1, h2, hno.1, hno.2⟩
    · exact h.smallest τ _ (IsCover.rev ⟨h1, h2, hno.1, hno.2⟩)
  omega

/-- `B`: an edge from the `p`-th vertex of the path to a cycle needs an edge from it to the first vertex of
the cycle, or an edge from an earlier vertex of the path to the cycle. -/
theorem clause_B_rotate (h : Admissible σ G) (i : Fin σ.k) (p : Fin (σ.a + 2)) (j : Fin (σ.c i + 3)) :
    (∃ q < p, ∃ j', G.Adj (.inl q) (.inr ⟨i, j'⟩)) ∨ G.Adj (.inl p) (.inr ⟨i, 0⟩) ∨
      ¬ G.Adj (.inl p) (.inr ⟨i, j⟩) := by
  by_cases h1 : G.Adj (.inl p) (.inr ⟨i, j⟩)
  · rcases h.rotate i p j h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl h2
  · exact Or.inr (Or.inr h1)

/-- `B`: an edge from the `p`-th vertex from the end of the path to the first cycle needs an edge from one of
the first `p` vertices to it. -/
theorem clause_B_reverse (h : Admissible σ G) (i : Fin σ.k) (hi : i.val = 0) (p : Fin (σ.a + 2))
    (j : Fin (σ.c i + 3)) : (∃ q < p, ∃ j', G.Adj (.inl q) (.inr ⟨i, j'⟩)) ∨
      (∃ j', G.Adj (.inl p) (.inr ⟨i, j'⟩)) ∨ ¬ G.Adj (.inl p.rev) (.inr ⟨i, j⟩) := by
  by_cases h1 : G.Adj (.inl p.rev) (.inr ⟨i, j⟩)
  · obtain ⟨q, hq, h2⟩ := h.reverse i hi p j h1
    rcases hq.lt_or_eq with h3 | rfl
    · exact Or.inl ⟨q, h3, h2⟩
    · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h1)

/-- `N`: if the three vertices `X` are not the leaves of a spanning tree of `F`, then `G` has an edge that `F`
does not have. -/
theorem clause_N (h : Admissible σ G) (F : SimpleGraph σ.Pos) (X : Finset σ.Pos) (hX : #X = 3)
    (hF : ¬ ∃ T ≤ F, T.IsTree ∧ ∀ v, v ∈ X ↔ ∃! w, T.Adj v w) :
    ∃ u v, u ≠ v ∧ ¬ F.Adj u v ∧ G.Adj u v := by
  by_contra hno
  push Not at hno
  obtain ⟨T, hT, hT'⟩ := h.leaf.2 X hX
  refine hF ⟨T, fun u v huv ↦ ?_, hT'⟩
  by_contra h1
  exact hno u v huv.ne h1 (hT huv)

end Admissible

end LeafConnectedness
