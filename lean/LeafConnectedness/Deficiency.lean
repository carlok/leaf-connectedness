module

public import LeafConnectedness.Tree
public import LeafConnectedness.FFactor.Tutte

/-!
# Tutte's criterion and one spanning tree

`S` and `T` are disjoint vertex sets of `G`, and `R` is a spanning subgraph of `G`, for instance a tree.
`main_identity` compares the degrees of `R` with a degree function `f`, and measures how far `(S, T)` is
from violating Tutte's criterion for `f`. It contains Steps 1 and 4 of the proof of Theorem 3.1 in
`PROOFS.md`.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} [Fintype V] [DecidableEq V] {G R : SimpleGraph V} {S T : Finset V}

/-- The components of `G - S - T`. -/
abbrev Comp (G : SimpleGraph V) (S T : Finset V) :=
  (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).ConnectedComponent

noncomputable instance : Fintype (Comp G S T) := Fintype.ofFinite _

open Classical in
/-- The vertices of a component of `G - S - T`. -/
noncomputable def cs (c : Comp G S T) : Finset V :=
  {u | ∃ h : u ∈ ((S ∪ T : Finset V) : Set V)ᶜ,
    (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk ⟨u, h⟩ = c}

theorem mem_cs {c : Comp G S T} {u : V} : u ∈ cs c ↔ ∃ h : u ∈ ((S ∪ T : Finset V) : Set V)ᶜ,
    (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk ⟨u, h⟩ = c := by
  classical
  simp [cs]

theorem notMem_of_mem_cs {c : Comp G S T} {u : V} (hu : u ∈ cs c) : u ∉ S ∪ T := by
  obtain ⟨h, -⟩ := mem_cs.1 hu
  simpa using h

theorem eq_of_mem_cs {c c' : Comp G S T} {u : V} (hu : u ∈ cs c) (hu' : u ∈ cs c') : c = c' := by
  obtain ⟨h, h1⟩ := mem_cs.1 hu
  obtain ⟨h', h1'⟩ := mem_cs.1 hu'
  exact h1.symm.trans h1'

theorem exists_mem_cs (c : Comp G S T) : ∃ u, u ∈ cs c := by
  obtain ⟨⟨u, h⟩, rfl⟩ := c.exists_rep
  exact ⟨u, mem_cs.2 ⟨h, rfl⟩⟩

theorem exists_cs {u : V} (hu : u ∉ S ∪ T) : ∃ c : Comp G S T, u ∈ cs c :=
  ⟨_, mem_cs.2 ⟨by simpa using hu, rfl⟩⟩

theorem mem_cs_of_adj {c : Comp G S T} {u w : V} (hu : u ∈ cs c) (h : G.Adj u w)
    (hw : w ∉ S ∪ T) : w ∈ cs c := by
  obtain ⟨h1, h2⟩ := mem_cs.1 hu
  have h3 : w ∈ ((S ∪ T : Finset V) : Set V)ᶜ := by simpa using hw
  refine mem_cs.2 ⟨h3, h2 ▸ ?_⟩
  refine ConnectedComponent.sound (Adj.reachable ?_)
  simpa using h.symm

theorem sum_cs (F : V → ℕ) : ∑ c : Comp G S T, ∑ u ∈ cs c, F u = ∑ u ∈ (S ∪ T)ᶜ, F u := by
  classical
  rw [← sum_biUnion]
  · congr 1
    ext u
    simp only [mem_biUnion, mem_univ, true_and, mem_compl]
    exact ⟨fun ⟨c, hc⟩ ↦ notMem_of_mem_cs hc, fun hu ↦ exists_cs hu⟩
  · intro c _ c' _ hcc
    rw [Function.onFun, Finset.disjoint_left]
    exact fun u hu hu' ↦ hcc (eq_of_mem_cs hu hu')

open Classical in
/-- The number of components that count in Tutte's criterion. -/
noncomputable def odd (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) : ℕ :=
  #{c : Comp G S T | Odd (∑ u ∈ cs c, (f u + nb G u T))}

theorem oddCount_eq (G : SimpleGraph V) (f : V → ℕ) (S T : Finset V) :
    FFactor.oddCount G f S T = odd G f S T := by
  classical
  unfold FFactor.oddCount odd
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  have : ∑ u ∈ cs c, (f u + nb G u T) =
      ∑ w ∈ univ.filter (fun w : ↥(((S ∪ T : Finset V) : Set V)ᶜ) ↦
        (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).connectedComponentMk w = c),
        (f w + #{t ∈ T | G.Adj w t}) := by
    symm
    refine sum_bij (fun w _ ↦ w.1) ?_ ?_ ?_ ?_
    · intro w hw
      exact mem_cs.2 ⟨w.2, by simpa using hw⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro u hu
      obtain ⟨h, h1⟩ := mem_cs.1 hu
      exact ⟨⟨u, h⟩, by simpa using h1, rfl⟩
    · intro w _
      unfold nb
      congr
  rw [this]

theorem nb_univ_split (H : SimpleGraph V) (u : V) (hST : Disjoint S T) :
    nb H u univ = nb H u S + nb H u T + nb H u (S ∪ T)ᶜ := by
  rw [← nb_union _ _ hST, ← nb_union _ _ disjoint_compl_right, union_compl]

/-- A vertex of a component has its neighbours in `S`, in `T` and in the component. -/
theorem nb_univ_of_mem_cs (hR : R ≤ G) (hST : Disjoint S T) {c : Comp G S T} {u : V}
    (hu : u ∈ cs c) : nb R u univ = nb R u S + nb R u T + nb R u (cs c) := by
  rw [nb_univ_split R u hST]
  congr 1
  refine nb_congr R u fun w hw ↦ ?_
  rw [mem_compl]
  exact ⟨fun h ↦ mem_cs_of_adj hu (hR hw) h, fun h ↦ notMem_of_mem_cs h⟩

/-- Counting the edges of `R` at `S` and the edges of `G` at `T`. -/
theorem count_edges (hR : R ≤ G) (hST : Disjoint S T) :
    ∑ s ∈ S, nb R s univ + ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) =
      ∑ t ∈ T, nb R t univ + ∑ s ∈ S, nb R s S + ∑ t ∈ T, nb (G \ R) t T +
        ∑ u ∈ (S ∪ T)ᶜ, (nb R u S + nb (G \ R) u T) := by
  simp only [nb_univ_split R _ hST, nb_sdiff hR, sum_add_distrib]
  rw [sum_nb_comm R S T, sum_nb_comm R S (S ∪ T)ᶜ, sum_nb_comm (G \ R) T (S ∪ T)ᶜ]
  omega

theorem odd_comp_iff (hR : R ≤ G) (hST : Disjoint S T) (c : Comp G S T) :
    Odd (∑ u ∈ cs c, (nb R u univ + nb G u T)) ↔
      Odd (∑ u ∈ cs c, (nb R u S + nb (G \ R) u T)) := by
  have h : ∑ u ∈ cs c, (nb R u univ + nb G u T) =
      ∑ u ∈ cs c, (nb R u S + nb (G \ R) u T) + 2 * ∑ u ∈ cs c, nb R u T +
        ∑ u ∈ cs c, nb R u (cs c) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun u hu ↦ ?_
    rw [nb_univ_of_mem_cs hR hST hu, nb_sdiff hR]
    ring
  obtain ⟨k, hk⟩ := even_sum_nb R (cs c)
  rw [h, hk, Nat.odd_iff, Nat.odd_iff]
  omega

omit [Fintype V] in
theorem sum_ite_mem (A : Finset V) (v : V) :
    ∑ u ∈ A, (if u = v then 1 else 0) = if v ∈ A then 1 else 0 := by
  simp

omit [Fintype V] in
theorem sum_ite_mem_finset (A L : Finset V) :
    ∑ u ∈ A, (if u ∈ L then 1 else 0) = #(A ∩ L) := by
  rw [← card_filter, filter_mem_eq_inter]

/-- **The main identity.** The degrees of `R` are `f` with `1` subtracted on `L` and `b` added, and `b` has
the same sum as `L`. Then, up to twice a number that is at least `b(T) + |S ∩ L|`, the difference of the
two sides of Tutte's criterion for `f` is `2 |L|`. The number `m c` is the part that belongs to the
component `c`. -/
theorem main_identity (hR : R ≤ G) (hST : Disjoint S T) {f b : V → ℕ} {L : Finset V}
    (hf : ∀ u, nb R u univ + (if u ∈ L then 1 else 0) = f u + b u) (hb : ∑ u, b u = #L) :
    ∃ (m : Comp G S T → ℕ) (r : ℕ),
      ∑ s ∈ S, f s + ∑ t ∈ T, (nb G t T + nb G t (S ∪ T)ᶜ) + 2 * #L =
        ∑ t ∈ T, f t + odd G f S T + 2 * (∑ c, m c + r + #(S ∩ L)) ∧
      ∀ c : Comp G S T, ∑ u ∈ cs c, (nb R u S + nb (G \ R) u T) + #(cs c ∩ L) + ∑ u ∈ cs c, b u =
        (if Odd (∑ u ∈ cs c, (f u + nb G u T)) then 1 else 0) + 2 * m c := by
  classical
  have hA : ∀ A : Finset V, ∑ u ∈ A, nb R u univ + #(A ∩ L) = ∑ u ∈ A, f u + ∑ u ∈ A, b u := by
    intro A
    rw [← sum_ite_mem_finset, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ ↦ hf u
  have hc : ∀ c : Comp G S T, ∃ m, ∑ u ∈ cs c, (nb R u S + nb (G \ R) u T) + #(cs c ∩ L) +
      ∑ u ∈ cs c, b u = (if Odd (∑ u ∈ cs c, (f u + nb G u T)) then 1 else 0) + 2 * m := by
    intro c
    have h1 := odd_comp_iff hR hST c
    have h2 := hA (cs c)
    simp only [sum_add_distrib, Nat.odd_iff] at h1 h2 ⊢
    refine ⟨(∑ u ∈ cs c, nb R u S + ∑ u ∈ cs c, nb (G \ R) u T + #(cs c ∩ L) +
      ∑ u ∈ cs c, b u) / 2, ?_⟩
    split_ifs <;> omega
  choose m hm using hc
  -- sum over the components
  have hsum := sum_congr (rfl : (univ : Finset (Comp G S T)) = univ) fun c _ ↦ hm c
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_cs, sum_cs, ← mul_sum] at hsum
  have hL : ∑ c : Comp G S T, #(cs c ∩ L) = #((S ∪ T)ᶜ ∩ L) := by
    rw [← sum_ite_mem_finset, ← sum_cs (G := G)]
    exact sum_congr rfl fun c _ ↦ (sum_ite_mem_finset _ _).symm
  have hodd : ∑ c : Comp G S T, (if Odd (∑ u ∈ cs c, (f u + nb G u T)) then 1 else 0) =
      odd G f S T := by
    rw [odd, card_filter]
  rw [hL, hodd] at hsum
  -- split `L` and `b` over `S`, `T` and the rest
  have split : ∀ g : V → ℕ, ∑ u, g u = ∑ u ∈ S, g u + ∑ u ∈ T, g u + ∑ u ∈ (S ∪ T)ᶜ, g u := by
    intro g
    rw [← sum_union hST, sum_add_sum_compl]
  have hLs : #L = #(S ∩ L) + #(T ∩ L) + #((S ∪ T)ᶜ ∩ L) := by
    have := split fun u ↦ if u ∈ L then 1 else 0
    rwa [sum_ite_mem_finset, sum_ite_mem_finset, sum_ite_mem_finset, sum_ite_mem_finset,
      univ_inter] at this
  have hbs := split b
  have h1 := count_edges hR hST
  have h2 := hA S
  have h3 := hA T
  obtain ⟨p, hp⟩ := even_sum_nb R S
  obtain ⟨q, hq⟩ := even_sum_nb (G \ R) T
  refine ⟨m, p + q + ∑ u ∈ T, b u, ?_, hm⟩
  omega

end LeafConnectedness
