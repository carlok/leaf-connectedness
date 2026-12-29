module

public import LeafConnectedness.Extremal
public import LeafConnectedness.Small

/-!
# The general statements

Let `k ≥ 3`.

* `LeafConnected.hasCover`: in a `k`-leaf-connected graph with fewer than `10 * (k - 1)` vertices, any two
  vertices `x`, `y` are joined by a path that together with disjoint cycles contains every vertex.
* `LeafConnected.not_hasCover_iff`: if there is no such path, then an explicit obstruction shows why.
  Such a graph is not `l`-leaf-connected for any `l < k` (`not_leafConnected_of_not_hasCover`).
* `inflate_extremal`: connected cubic multigraphs without a bridge give graphs that attain the bound. The construction
  is due to de Azevedo, Colucci and Wakabayashi.
* `least_order_without_cover`: the bound `10 * (k - 1)` is best possible, for every `k`.
* `exists_leafConnected_only`: on `10 * (k - 1)` vertices there is a graph that is `k`-leaf-connected but not
  `l`-leaf-connected for any `l < k`. For `l = k - 1` this is their result.
* `LeafConnected.structure_of_card_eq`: what the graphs on `10 * (k - 1)` vertices without a cover look like.
* `hamiltonConnected_iff`: Hamilton-connected means 2-leaf-connected.
-/

@[expose] public section

open Finset SimpleGraph

namespace LeafConnectedness

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

/-! ### Hamilton-connected means 2-leaf-connected -/

/-- A Hamiltonian path is a spanning tree with two leaves. -/
theorem exists_isTree_of_isHamiltonian {x y : V} (hxy : x ≠ y) {p : G.Walk x y} (hp : p.IsHamiltonian) :
    ∃ T ≤ G, T.IsTree ∧ ∀ v, v ∈ ({x, y} : Finset V) ↔ ∃! w, T.Adj v w := by
  -- number the vertices along the path
  have hget : ∀ v, ∃ i, i ≤ p.length ∧ p.getVert i = v := fun v ↦ by
    obtain ⟨i, hi, hi'⟩ := Walk.mem_support_iff_exists_getVert.1 (hp.mem_support v)
    exact ⟨i, hi', hi⟩
  choose rk hrk hrk' using hget
  have hinj := hp.isPath.getVert_injOn
  have hrk2 : ∀ i, i ≤ p.length → rk (p.getVert i) = i := fun i hi ↦
    hinj (Set.mem_Iic.2 (hrk _)) (Set.mem_Iic.2 hi) (hrk' _)
  have hx : rk x = 0 := by simpa using hrk2 0 (Nat.zero_le _)
  have hy : rk y = p.length := by simpa using hrk2 p.length le_rfl
  have hpos : ∀ v, v ≠ x → rk v ≠ 0 := fun v hv h0 ↦ hv (by rw [← hrk' v, h0, p.getVert_zero])
  let par : V → V := fun v ↦ p.getVert (rk v - 1)
  have hpar : ∀ v, rk (par v) = rk v - 1 := fun v ↦ hrk2 _ (by have := hrk v; omega)
  have hR : Rooted G x par rk := by
    constructor
    · intro v hv
      have h1 := hpos v hv
      have h2 := hrk v
      have h3 := p.adj_getVert_succ (i := rk v - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega), hrk' v] at h3
      exact h3.symm
    · intro v hv
      have h1 := hpos v hv
      rw [hpar]
      omega
  obtain ⟨T, hT, hT1, hp'⟩ := hR.exists_isTree
  have hlen : p.length ≠ 0 := fun h0 ↦ hxy (Walk.eq_of_length_eq_zero h0)
  refine ⟨T, hT, hT1, fun v ↦ ?_⟩
  rw [mem_insert, mem_singleton]
  by_cases hvx : v = x
  · subst hvx
    simp only [true_or, true_iff]
    -- the only child of the root is the second vertex
    refine ⟨p.getVert 1, hp'.adj_root.2 ⟨fun e ↦ ?_, ?_⟩, fun w hw ↦ ?_⟩
    · have := hrk2 1 (by omega)
      rw [e, hx] at this
      omega
    · change p.getVert (rk (p.getVert 1) - 1) = v
      rw [hrk2 1 (by omega)]
      exact p.getVert_zero
    · obtain ⟨h1, h2⟩ := hp'.adj_root.1 hw
      have h3 := hpar w
      rw [h2, hx] at h3
      have h4 := hpos w h1
      rw [← hrk' w]
      congr 1
      omega
  · rw [hp'.leaf_iff hR hvx]
    simp only [hvx, false_or]
    constructor
    · rintro rfl u hu huv
      have h1 := hpar u
      have h2 := hpos u hu
      have h3 := hrk u
      rw [huv, hy] at h1
      omega
    · intro h1
      by_contra hvy
      have h2 : rk v ≠ p.length := fun e ↦ hvy (by rw [← hrk' v, e, p.getVert_length])
      have h3 := hrk v
      have h4 := hrk2 (rk v + 1) (by omega)
      refine h1 (p.getVert (rk v + 1)) (fun e ↦ ?_) ?_
      · rw [e, hx] at h4
        omega
      · change p.getVert (rk (p.getVert (rk v + 1)) - 1) = v
        rw [h4, Nat.add_sub_cancel]
        exact hrk' v

/-- A spanning tree with exactly the leaves `x` and `y` is a Hamiltonian path. -/
theorem exists_isHamiltonian_of_isTree (hn : 2 ≤ Fintype.card V) {T : SimpleGraph V} (hT : T ≤ G)
    (hT1 : T.IsTree) {x y : V} (hxy : x ≠ y) (hT2 : ∀ v, v ∈ ({x, y} : Finset V) ↔ ∃! w, T.Adj v w) :
    ∃ p : G.Walk x y, p.IsHamiltonian := by
  obtain ⟨h1, h2, h3⟩ := tree_degrees hT1 hT2 hn
  rw [card_pair hxy] at h3
  have h4 : ∑ v, (nb T v univ - 2) = 0 := by omega
  have hdeg : ∀ v, nb T v univ = coverDeg x y v := by
    intro v
    by_cases hv : v ∈ ({x, y} : Finset V)
    · rw [h1 v hv]
      simp only [mem_insert, mem_singleton] at hv
      simp [coverDeg, hv]
    · have h5 := h2 v hv
      have h6 := sum_eq_zero_iff.1 h4 v (mem_univ v)
      simp only [mem_insert, mem_singleton, not_or] at hv
      rw [coverDeg_of_ne hv.1 hv.2]
      omega
  obtain ⟨p, hp⟩ := (hT1.connected.preconnected x y).exists_isPath
  refine ⟨p.mapLe hT, Walk.isHamiltonian_iff_isPath_and_forall_mem_support.2
    ⟨(Walk.isPath_mapLe hT).2 hp, fun v ↦ ?_⟩⟩
  rw [Walk.support_mapLe_eq_support]
  obtain ⟨q⟩ := hT1.connected.preconnected x v
  have h5 : ∀ {u w : V} (q : T.Walk u w), u ∈ p.support → w ∈ p.support := by
    intro u w q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun hu ↦ ih (mem_support_of_adj hxy hdeg hp hu hadj)
  exact h5 q p.start_mem_support

/-- A graph with at least three vertices is Hamilton-connected if and only if it is 2-leaf-connected. -/
theorem hamiltonConnected_iff (hn : 3 ≤ Fintype.card V) : HamiltonConnected G ↔ LeafConnected G 2 := by
  constructor
  · refine fun h ↦ ⟨by omega, fun X hX ↦ ?_⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hX
    obtain ⟨p, hp⟩ := h x y hxy
    exact exists_isTree_of_isHamiltonian hxy hp
  · intro h x y hxy
    obtain ⟨T, hT, hT1, hT2⟩ := h.2 {x, y} (card_pair hxy)
    exact exists_isHamiltonian_of_isTree (by omega) hT hT1 hxy hT2

/-! ### Covers -/

/-- **The bound.** Let `k ≥ 3`, let `G` be `k`-leaf-connected with fewer than `10 * (k - 1)` vertices, and let
`x` and `y` be two vertices. Then `G` contains an `x`–`y` path and disjoint cycles (possibly none) that
together contain every vertex. -/
theorem LeafConnected.hasCover (hk : 3 ≤ k) (h : LeafConnected G k)
    (hn : Fintype.card V < 10 * (k - 1)) {x y : V} (hxy : x ≠ y) : HasCover G x y := by
  rw [hasCover_iff hxy]
  by_cases hn' : k + 2 ≤ Fintype.card V
  · by_contra hno
    exact absurd (ten_mul_le_card hk h hn' hxy hno) (by omega)
  · have h1 := h.1
    obtain ⟨p, hp⟩ := hamiltonConnected_of_complete
      (fun u w huw ↦ h.adj_of_card_eq (by omega) huw) x y hxy
    exact cover_of_isHamiltonian hxy hp

/-- **The structure theorem.** Let `k ≥ 3`, and let `G` be `k`-leaf-connected. Two vertices `x` and `y` have no
cover if and only if there is an obstruction with `k - 1` vertices in `S`, among them `x` and `y`. -/
theorem LeafConnected.not_hasCover_iff (hk : 3 ≤ k) (h : LeafConnected G k) {x y : V} (hxy : x ≠ y) :
    ¬ HasCover G x y ↔ ∃ S T : Finset V, Obstruction G S T ∧ #S + 1 = k ∧ x ∈ S ∧ y ∈ S := by
  constructor
  · intro hno
    refine exists_obstruction hk h ?_ hxy (by rwa [hasCover_iff hxy] at hno)
    by_contra hn
    have h1 := h.1
    exact hno (h.hasCover hk (by omega) hxy)
  · rintro ⟨S, T, hST, -, hx, hy⟩
    rw [hasCover_iff hxy]
    exact hST.no_cover hxy hx hy

/-- If a `k`-leaf-connected graph, `k ≥ 3`, has two vertices without a cover, then it is not
`l`-leaf-connected for any `l < k`. -/
theorem LeafConnected.not_leafConnected_of_not_hasCover (hk : 3 ≤ k) (h : LeafConnected G k) {x y : V}
    (hxy : x ≠ y) (hno : ¬ HasCover G x y) {l : ℕ} (hl : l < k) : ¬ LeafConnected G l := by
  obtain ⟨S, T, hST, hS, -⟩ := (h.not_hasCover_iff hk hxy).1 hno
  exact hST.not_leafConnected (by have := h.1; omega) (by omega)

/-- **The graphs of order `10 * (k - 1)`.** Let `k ≥ 3`, and let `G` be `k`-leaf-connected with
`10 * (k - 1)` vertices, two of which, `x` and `y`, have no cover. Then the vertices of `G` can be divided
into `k - 1` vertices `S`, among them `x` and `y`, `3 * (k - 1)` vertices `T`, and the rest, such that

* no two vertices of `T` are adjacent, and each has exactly two neighbours in the rest;
* each vertex of the rest has exactly one neighbour in `T`;
* the components of the graph on the rest have three vertices each.

So `G - S` comes from a cubic multigraph on `2 * (k - 1)` vertices by subdividing every edge and replacing
every vertex by three. -/
theorem LeafConnected.structure_of_card_eq (hk : 3 ≤ k) (h : LeafConnected G k)
    (hn : Fintype.card V = 10 * (k - 1)) {x y : V} (hxy : x ≠ y) (hno : ¬ HasCover G x y) :
    ∃ S T : Finset V, Disjoint S T ∧ #S = k - 1 ∧ #T = 3 * (k - 1) ∧ x ∈ S ∧ y ∈ S ∧
      (∀ t ∈ T, nb G t T = 0 ∧ nb G t (S ∪ T)ᶜ = 2) ∧
      (∀ u, u ∉ S ∪ T → nb G u T = 1) ∧
      ∀ c : (G.induce ((S ∪ T : Finset V) : Set V)ᶜ).ConnectedComponent, c.supp.ncard = 3 := by
  obtain ⟨S, T, hST, hS, hx, hy⟩ := (h.not_hasCover_iff hk hxy).1 hno
  have hS' : #S = k - 1 := by omega
  obtain ⟨h1, h2, h3⟩ := hST.of_card_eq (by rw [hn, hS'])
  refine ⟨S, T, hST.disjoint, hS', by rw [h1, hS'], hx, hy, h2, fun u hu ↦ ?_, fun c ↦ ?_⟩
  · obtain ⟨c, hc⟩ := exists_cs (G := G) hu
    exact (h3 c).2 u hc
  · rw [← (h3 c).1, ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    ext u
    simp only [Set.mem_image, ConnectedComponent.mem_supp_iff, mem_coe, mem_cs]
    constructor
    · rintro ⟨⟨u, hu⟩, h4, rfl⟩
      exact ⟨hu, h4⟩
    · rintro ⟨hu, h4⟩
      exact ⟨⟨u, hu⟩, h4, rfl⟩

/-- **The graphs for which the bound is attained.** Let `e` be a connected cubic multigraph without a bridge
on `2 * (k - 1)` vertices, `k ≥ 2`. Subdivide its edges, replace its vertices by triangles, and add `k - 1`
vertices ("hubs") adjacent to everything. The result has `10 * (k - 1)` vertices, it is `k`-leaf-connected,
it is not `l`-leaf-connected for any `l < k`, and two hubs have no cover. -/
theorem inflate_extremal {ι τ : Type*} [Fintype ι] [Fintype τ] {e : ι × Fin 3 ≃ τ × Bool} (hk : 2 ≤ k)
    (hbr : ∀ t, (withoutEdge e t).Connected) (hι : Fintype.card ι = 2 * (k - 1)) :
    Fintype.card (((ι × Fin 3) ⊕ τ) ⊕ Fin (k - 1)) = 10 * (k - 1) ∧
      LeafConnected (join (inflate e) (k - 1)) k ∧
      (∀ l < k, ¬ LeafConnected (join (inflate e) (k - 1)) l) ∧
      ∀ i j, i ≠ j → ¬ HasCover (join (inflate e) (k - 1)) (.inr i) (.inr j) := by
  classical
  have h1 := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h1
  have h2 : Fintype.card (((ι × Fin 3) ⊕ τ) ⊕ Fin (k - 1)) = 10 * (k - 1) := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  have h3 := obstruction_inflate (e := e) hι
  have h4 : #(hubs ((ι × Fin 3) ⊕ τ) (k - 1)) = k - 1 := by simp [hubs]
  refine ⟨h2, ?_, fun l hl ↦ ?_, fun i j hij ↦ ?_⟩
  · have h5 := leafConnected_inflate hbr hι (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at h5
  · exact h3.not_leafConnected (by omega) (by omega)
  · have hij' : (Sum.inr i : ((ι × Fin 3) ⊕ τ) ⊕ Fin (k - 1)) ≠ .inr j := fun h ↦ hij (Sum.inr.inj h)
    rw [hasCover_iff hij']
    exact h3.no_cover hij' (mem_hubs.2 ⟨i, rfl⟩) (mem_hubs.2 ⟨j, rfl⟩)

/-- Such a graph on the vertices `0, …, 10 * (k - 1) - 1`, for every `k ≥ 3`. -/
theorem exists_graph (hk : 3 ≤ k) : ∃ G : SimpleGraph (Fin (10 * (k - 1))), LeafConnected G k ∧
    (∀ l < k, ¬ LeafConnected G l) ∧ ∃ x y, x ≠ y ∧ ¬ HasCover G x y := by
  obtain ⟨h1, h2, h3, h4⟩ := inflate_extremal (k := k) (by omega) (ring_connected (k - 2))
    (by rw [card_ring]; omega)
  let φ := (Fintype.equivFinOfCardEq h1).symm
  have hback : ((join (inflate (ring (k - 2))) (k - 1)).comap φ).comap φ.symm =
      join (inflate (ring (k - 2))) (k - 1) := by
    rw [SimpleGraph.comap_comap]
    ext u v
    simp
  refine ⟨(join (inflate (ring (k - 2))) (k - 1)).comap φ, h2.comap φ, fun l hl h ↦ h3 l hl ?_,
    φ.symm (.inr ⟨0, by omega⟩), φ.symm (.inr ⟨1, by omega⟩), by simp, ?_⟩
  · have := h.comap φ.symm
    rwa [hback] at this
  · rintro ⟨σ, ψ, h⟩
    have h5 := h.of_comap
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h5
    exact h4 _ _ (by simp) ⟨σ, _, h5⟩

/-- **The bound is best possible, for every `k ≥ 3`**: `10 * (k - 1)` is the least order of a
`k`-leaf-connected graph in which some two vertices have no cover. -/
theorem least_order_without_cover (hk : 3 ≤ k) :
    IsLeast {n | ∃ G : SimpleGraph (Fin n), LeafConnected G k ∧ ∃ x y, x ≠ y ∧ ¬ HasCover G x y}
      (10 * (k - 1)) := by
  constructor
  · obtain ⟨G, hG, -, hG'⟩ := exists_graph hk
    exact ⟨G, hG, hG'⟩
  · rintro n ⟨G, hG, x, y, hxy, hno⟩
    by_contra hn
    exact hno (hG.hasCover hk (by simpa using hn) hxy)

/-- **`k`-leaf-connectedness does not go down**: for every `k ≥ 3` there is a graph on `10 * (k - 1)`
vertices that is `k`-leaf-connected but not `l`-leaf-connected for any `l < k`. -/
theorem exists_leafConnected_only (hk : 3 ≤ k) : ∃ G : SimpleGraph (Fin (10 * (k - 1))),
    LeafConnected G k ∧ ∀ l < k, ¬ LeafConnected G l := by
  obtain ⟨G, hG, hG', -⟩ := exists_graph hk
  exact ⟨G, hG, hG'⟩

/-- For every `k ≥ 3` there is a `k`-leaf-connected graph on `10 * (k - 1)` vertices that is not
Hamilton-connected. -/
theorem exists_not_hamiltonConnected (hk : 3 ≤ k) : ∃ G : SimpleGraph (Fin (10 * (k - 1))),
    LeafConnected G k ∧ ¬ HamiltonConnected G := by
  obtain ⟨G, hG, hG'⟩ := exists_leafConnected_only hk
  refine ⟨G, hG, fun h ↦ hG' 2 (by omega) ((hamiltonConnected_iff ?_).1 h)⟩
  rw [Fintype.card_fin]
  omega

end LeafConnectedness
