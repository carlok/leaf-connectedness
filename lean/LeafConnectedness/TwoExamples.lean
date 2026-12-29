module

public import LeafConnectedness.Main

/-!
# The example on 20 vertices is not unique

There are two connected cubic multigraphs without a bridge on four vertices: the complete graph `tetra`, and
the ring `ring 1` with two double edges. Both give a graph on 20 vertices that is 3-leaf-connected and not
Hamilton-connected. They are not isomorphic (`two_examples`): the second has an induced cycle of length 6,
through two parallel edges, and the first has none.
-/

@[expose] public section

open SimpleGraph

namespace LeafConnectedness

/-- `c` is an induced cycle of length 6. -/
def IsInducedHexagon {V : Type*} (G : SimpleGraph V) (c : Fin 6 → V) : Prop :=
  ∀ i j, G.Adj (c i) (c j) ↔ j = i + 1 ∨ i = j + 1

instance {ι τ : Type*} [DecidableEq ι] [DecidableEq τ] (e : ι × Fin 3 ≃ τ × Bool) :
    DecidableRel (inflate e).Adj := fun p q ↦
  match p, q with
  | .inl p, .inl q => inferInstanceAs (Decidable (p.1 = q.1 ∧ p.2 ≠ q.2))
  | .inl p, .inr t => inferInstanceAs (Decidable ((e p).1 = t))
  | .inr t, .inl p => inferInstanceAs (Decidable ((e p).1 = t))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- An induced cycle of length 6 contains no vertex that is adjacent to all others. -/
theorem IsInducedHexagon.exists_inl {U : Type*} {H : SimpleGraph U} {m : ℕ} {c : Fin 6 → U ⊕ Fin m}
    (h : IsInducedHexagon (join H m) c) : ∃ d : Fin 6 → U, IsInducedHexagon H d := by
  have hinj : Function.Injective c := by
    intro i j hij
    have h1 : ∀ i j : Fin 6, i ≠ j → ∃ l, (l = i + 1 ∨ i = l + 1) ∧ ¬ (l = j + 1 ∨ j = l + 1) := by decide
    by_contra hne
    obtain ⟨l, h2, h3⟩ := h1 i j hne
    exact h3 ((h j l).1 (hij ▸ (h i l).2 h2))
  have h1 : ∀ i, ∃ u, c i = .inl u := by
    intro i
    cases hi : c i with
    | inl u => exact ⟨u, rfl⟩
    | inr a =>
      exfalso
      have h2 : ∀ i : Fin 6, ∃ j, j ≠ i ∧ ¬ (j = i + 1 ∨ i = j + 1) := by decide
      obtain ⟨j, hj, hj'⟩ := h2 i
      refine hj' ((h i j).1 ⟨fun e ↦ hj (hinj e).symm, fun a b ha _ ↦ ?_⟩)
      rw [hi] at ha
      exact absurd ha Sum.inr_ne_inl
  choose d hd using h1
  refine ⟨d, fun i j ↦ ?_⟩
  rw [← h i j, hd, hd]
  constructor
  · intro h2
    refine ⟨fun e ↦ h2.ne (Sum.inl.inj e), ?_⟩
    rintro a b ha hb
    rwa [← Sum.inl.inj ha, ← Sum.inl.inj hb]
  · exact fun h2 ↦ h2.2 _ _ rfl rfl

set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- The graph of the complete graph on four vertices has no induced cycle of length 6. -/
theorem no_hexagon_tetra (d : Fin 6 → (Fin 4 × Fin 3) ⊕ Fin 6) : ¬ IsInducedHexagon (inflate tetra) d := by
  have key : ∀ a b, (inflate tetra).Adj a b → ∀ c, (inflate tetra).Adj b c → c ≠ a →
      ¬ (inflate tetra).Adj a c → ∀ d, (inflate tetra).Adj c d → d ≠ b → ¬ (inflate tetra).Adj b d →
      ∀ e, (inflate tetra).Adj d e → e ≠ c → ¬ (inflate tetra).Adj c e → ∀ f, (inflate tetra).Adj e f →
      f ≠ d → ¬ (inflate tetra).Adj d f → ¬ (inflate tetra).Adj f a := by decide +kernel
  intro h
  have hne : ∀ i j : Fin 6, ¬ (j = i + 1 ∨ i = j + 1) → i ≠ j → d j ≠ d i := by
    intro i j _ hij he
    have h1 : ∀ i j : Fin 6, i ≠ j → ∃ l, (l = i + 1 ∨ i = l + 1) ∧ ¬ (l = j + 1 ∨ j = l + 1) := by decide
    obtain ⟨l, h2, h3⟩ := h1 i j hij
    exact h3 ((h j l).1 (he ▸ (h i l).2 h2))
  exact key (d 0) (d 1) ((h _ _).2 (by decide)) (d 2) ((h _ _).2 (by decide)) (hne _ _ (by decide) (by decide))
    (fun h1 ↦ absurd ((h _ _).1 h1) (by decide)) (d 3) ((h _ _).2 (by decide))
    (hne _ _ (by decide) (by decide)) (fun h1 ↦ absurd ((h _ _).1 h1) (by decide)) (d 4)
    ((h _ _).2 (by decide)) (hne _ _ (by decide) (by decide))
    (fun h1 ↦ absurd ((h _ _).1 h1) (by decide)) (d 5) ((h _ _).2 (by decide))
    (hne _ _ (by decide) (by decide)) (fun h1 ↦ absurd ((h _ _).1 h1) (by decide))
    ((h _ _).2 (by decide))

/-- The graph of the ring has one, through two parallel edges. -/
theorem hexagon_ring : IsInducedHexagon (join (inflate (ring 1)) 2) (.inl ∘
    ![.inr (0, 0), .inl ((0, false), 0), .inl ((0, false), 1), .inr (0, 1), .inl ((0, true), 1),
      .inl ((0, true), 0)]) := by
  have h1 : ∀ a b, (join (inflate (ring 1)) 2).Adj (.inl a) (.inl b) ↔ (inflate (ring 1)).Adj a b := by
    intro a b
    refine ⟨fun h ↦ h.2 a b rfl rfl, fun h ↦ ⟨fun e ↦ h.ne (Sum.inl.inj e), ?_⟩⟩
    rintro a' b' ha hb
    rwa [← Sum.inl.inj ha, ← Sum.inl.inj hb]
  intro i j
  rw [Function.comp_apply, Function.comp_apply, h1]
  revert i j
  decide

/-- **There are two examples on 20 vertices** that are not isomorphic: graphs that are 3-leaf-connected and not
Hamilton-connected. -/
theorem two_examples : ∃ G₁ G₂ : SimpleGraph (Fin 20), (LeafConnected G₁ 3 ∧ ¬ HamiltonConnected G₁) ∧
    (LeafConnected G₂ 3 ∧ ¬ HamiltonConnected G₂) ∧ IsEmpty (G₁ ≃g G₂) := by
  classical
  have hex : ∀ {ι τ : Type} [Fintype ι] [Fintype τ] (e : ι × Fin 3 ≃ τ × Bool),
      (∀ t, (withoutEdge e t).Connected) → Fintype.card ι = 2 * (3 - 1) →
      ∃ φ : Fin 20 ≃ ((ι × Fin 3) ⊕ τ) ⊕ Fin 2, LeafConnected ((join (inflate e) 2).comap φ) 3 ∧
        ¬ HamiltonConnected ((join (inflate e) 2).comap φ) := by
    intro ι τ _ _ e hbr hι
    obtain ⟨h1, h2, h3, -⟩ := inflate_extremal (k := 3) (by decide) hbr hι
    let φ : Fin 20 ≃ ((ι × Fin 3) ⊕ τ) ⊕ Fin 2 := (Fintype.equivFinOfCardEq h1).symm
    refine ⟨φ, h2.comap φ, fun h ↦ h3 2 (by decide) ?_⟩
    have h4 := ((hamiltonConnected_iff (by rw [Fintype.card_fin]; decide)).1 h).comap φ.symm
    have h5 : ((join (inflate e) 2).comap φ).comap φ.symm = join (inflate e) 2 := by
      rw [SimpleGraph.comap_comap]
      ext u v
      simp
    rwa [h5] at h4
  obtain ⟨φ₁, h1⟩ := hex tetra tetra_connected (by decide)
  obtain ⟨φ₂, h2⟩ := hex (ring 1) (ring_connected 1) (by decide)
  refine ⟨_, _, h1, h2, ⟨fun f ↦ ?_⟩⟩
  -- pull the cycle back
  let c := fun i ↦ φ₁ (f.symm (φ₂.symm ((Sum.inl ∘
    ![.inr (0, 0), .inl ((0, false), 0), .inl ((0, false), 1), .inr (0, 1), .inl ((0, true), 1),
      .inl ((0, true), 0)] : Fin 6 → ((Fin 2 × Bool) × Fin 3 ⊕ Fin 2 × Fin 3) ⊕ Fin 2) i)))
  have hc : IsInducedHexagon (join (inflate tetra) 2) c := by
    intro i j
    rw [← hexagon_ring i j]
    have h3 := f.symm.map_adj_iff (v := φ₂.symm ((Sum.inl ∘
      ![.inr (0, 0), .inl ((0, false), 0), .inl ((0, false), 1), .inr (0, 1), .inl ((0, true), 1),
        .inl ((0, true), 0)] : Fin 6 → ((Fin 2 × Bool) × Fin 3 ⊕ Fin 2 × Fin 3) ⊕ Fin 2) i))
      (w := φ₂.symm ((Sum.inl ∘
      ![.inr (0, 0), .inl ((0, false), 0), .inl ((0, false), 1), .inr (0, 1), .inl ((0, true), 1),
        .inl ((0, true), 0)] : Fin 6 → ((Fin 2 × Bool) × Fin 3 ⊕ Fin 2 × Fin 3) ⊕ Fin 2) j))
    rw [comap_adj, comap_adj, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3
    exact h3
  obtain ⟨d, hd⟩ := hc.exists_inl
  exact no_hexagon_tetra d hd

end LeafConnectedness
