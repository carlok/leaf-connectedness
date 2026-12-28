module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import LeafConnectedness.Defs
public import LeafConnectedness.FFactor.Nec

/-!
# Counting neighbours in a set
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*}

open Classical in
/-- The number of neighbours of `v` in `A`. -/
noncomputable def nb (H : SimpleGraph V) (v : V) (A : Finset V) : ℕ := #{u ∈ A | H.Adj v u}

/-- `nb` with any decision procedure for adjacency. -/
theorem nb_def (H : SimpleGraph V) (v : V) (A : Finset V) [DecidablePred (H.Adj v)] :
    nb H v A = #{u ∈ A | H.Adj v u} := by
  unfold nb
  congr

theorem nb_le_card (H : SimpleGraph V) (v : V) (A : Finset V) : nb H v A ≤ #A := by
  classical
  exact card_filter_le _ _

theorem nb_eq_zero {H : SimpleGraph V} {v : V} {A : Finset V} :
    nb H v A = 0 ↔ ∀ u ∈ A, ¬ H.Adj v u := by
  classical
  rw [nb, card_eq_zero, filter_eq_empty_iff]

theorem nb_pos {H : SimpleGraph V} {v : V} {A : Finset V} :
    0 < nb H v A ↔ ∃ u ∈ A, H.Adj v u := by
  classical
  rw [nb, card_pos]
  simp [Finset.Nonempty]

theorem nb_union [DecidableEq V] (H : SimpleGraph V) (v : V) {A B : Finset V} (h : Disjoint A B) :
    nb H v (A ∪ B) = nb H v A + nb H v B := by
  classical
  rw [nb, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]
  rfl

theorem nb_congr (H : SimpleGraph V) (v : V) {A B : Finset V}
    (h : ∀ u, H.Adj v u → (u ∈ A ↔ u ∈ B)) : nb H v A = nb H v B := by
  classical
  unfold nb
  congr 1
  ext u
  simp only [mem_filter]
  exact ⟨fun ⟨a, b⟩ ↦ ⟨(h u b).1 a, b⟩, fun ⟨a, b⟩ ↦ ⟨(h u b).2 a, b⟩⟩

theorem sum_nb_comm (H : SimpleGraph V) (A B : Finset V) :
    ∑ a ∈ A, nb H a B = ∑ b ∈ B, nb H b A := by
  classical
  have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := B) (H.Adj)
  simp only [bipartiteAbove, bipartiteBelow] at this
  unfold nb
  rw [this]
  refine sum_congr rfl fun b _ ↦ ?_
  congr 1
  ext a
  simp [H.adj_comm]

theorem nb_sdiff {R G : SimpleGraph V} (h : R ≤ G) (v : V) (A : Finset V) :
    nb G v A = nb R v A + nb (G \ R) v A := by
  classical
  have h1 : ({u ∈ A | G.Adj v u} : Finset V) =
      ({u ∈ A | R.Adj v u} : Finset V) ∪ ({u ∈ A | (G \ R).Adj v u} : Finset V) := by
    ext u
    simp only [mem_filter, mem_union, sdiff_adj]
    have := @h v u
    tauto
  rw [nb_def, nb_def, nb_def, h1, card_union_of_disjoint]
  rw [disjoint_filter]
  intro u _ h1 h2
  exact h2.2 h1

theorem even_sum_nb (H : SimpleGraph V) (A : Finset V) : Even (∑ a ∈ A, nb H a A) := by
  classical
  exact FFactor.even_sum_card_adj H A

theorem nb_eq_one {H : SimpleGraph V} [Fintype V] {v : V} :
    nb H v univ = 1 ↔ ∃! w, H.Adj v w := by
  classical
  rw [nb, card_eq_one]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_, fun u hu ↦ ?_⟩
    · have : w ∈ ({w} : Finset V) := mem_singleton_self w
      rw [← hw] at this
      simpa using this
    · have : u ∈ ({u ∈ univ | H.Adj v u} : Finset V) := by simpa using hu
      rw [hw] at this
      simpa using this
  · rintro ⟨w, hw, h⟩
    refine ⟨w, ?_⟩
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun hu ↦ h u hu, fun hu ↦ hu ▸ hw⟩

theorem sum_nb_univ [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    ∑ v, nb H v univ = 2 * H.edgeSet.ncard := by
  classical
  have h1 := H.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v, H.degree v = nb H v univ := by
    intro v
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rfl
  simp only [h2] at h1
  rw [h1, ← coe_edgeFinset, Set.ncard_coe_finset]

end LeafConnectedness
