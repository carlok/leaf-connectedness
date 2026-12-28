import LeafConnectedness

/-! Axioms of the main theorems. Run `lake env lean Audit.lean`. Every line should list only
`propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms LeafConnectedness.structure_theorem
#print axioms LeafConnectedness.exists_admissible
#print axioms LeafConnectedness.searchResult_iff
#print axioms LeafConnectedness.smallest_order
#print axioms LeafConnectedness.paperGraph_example
#print axioms LeafConnectedness.LeafConnected.hamiltonConnected_of_card_le_twelve
#print axioms LeafConnectedness.not_admissible_of_order_le_twelve
#print axioms LeafConnectedness.not_admissible_of_check
#print axioms LeafConnectedness.mem_shapes
#print axioms LeafConnectedness.inflate_tetra_adj
#print axioms LeafConnectedness.two_examples
#print axioms LeafConnectedness.LeafConnected.hasCover
#print axioms LeafConnectedness.LeafConnected.not_hasCover_iff
#print axioms LeafConnectedness.Obstruction.ten_mul_le
#print axioms LeafConnectedness.Obstruction.of_card_eq
#print axioms LeafConnectedness.Obstruction.exists_leaf
#print axioms LeafConnectedness.main_identity
#print axioms LeafConnectedness.LeafConnected.not_leafConnected_of_not_hasCover
#print axioms LeafConnectedness.LeafConnected.structure_of_card_eq
#print axioms LeafConnectedness.LeafGuaranteed.succ
#print axioms LeafConnectedness.leafTree_inflate
#print axioms LeafConnectedness.inflate_extremal
#print axioms LeafConnectedness.least_order_without_cover
#print axioms LeafConnectedness.exists_leafConnected_only
#print axioms LeafConnectedness.exists_not_hamiltonConnected
#print axioms LeafConnectedness.LeafConnected.exists_leaf_degrees
#print axioms LeafConnectedness.Obstruction.not_hasLeafDegrees
#print axioms LeafConnectedness.exists_graph_without_leaf_degrees
#print axioms LeafConnectedness.LeafConnected.extremal_iff
#print axioms LeafConnectedness.hamiltonConnected_iff
#print axioms LeafConnectedness.hasCover_iff
#print axioms LeafConnectedness.LeafConnected.weaklyLeafConnected_pred
#print axioms LeafConnectedness.LeafConnected.weaklyLeafConnected_succ
#print axioms LeafConnectedness.LeafConnected.homogeneouslyTraceable
#print axioms LeafConnectedness.LeafConnected.exists_few_leaves
#print axioms LeafConnectedness.LeafConnected.traceable
#print axioms LeafConnectedness.Admissible.clause_S_path
#print axioms LeafConnectedness.Admissible.clause_S_cycle
#print axioms LeafConnectedness.Admissible.clause_S_ends
#print axioms LeafConnectedness.Admissible.clause_D
#print axioms LeafConnectedness.Admissible.clause_HC
#print axioms LeafConnectedness.Admissible.clause_B_rotate
#print axioms LeafConnectedness.Admissible.clause_B_reverse
#print axioms LeafConnectedness.Admissible.clause_N
#print axioms LeafConnectedness.exists_graph_leaf_sets
#print axioms LeafConnectedness.exists_path_and_cycles
#print axioms LeafConnectedness.exists_graph_without_path_and_cycles
#print axioms LeafConnectedness.exists_graph_twenty
#print axioms LeafConnectedness.exists_isHamiltonian_of_card_le_twelve
