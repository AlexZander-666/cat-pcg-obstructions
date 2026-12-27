import Cat52

/-! Types, definitions and dependencies of all named declarations. -/

#print Cat52.gap
#print Cat52.Band
#print Cat52.Labels
#print Cat52.DiffAt
#print Cat52.Difference
#print Cat52.Leaf
#print Cat52.Frame
#print Cat52.TreeAt
#print Cat52.Literal
#print Cat52.Property
#print Cat52.MinForbidden
#print Cat52.Graph
#print Cat52.InfinitelyMany
#print Cat52.Forbids
#print Cat52.FiniteBasis
#print Cat52.exampleGraph
#print Cat52.Problem52
#print Cat52.cutPos
#print Cat52.cyclePos
#print Cat52.afterCliqueCut
#print Cat52.obstruction
#print Cat52.comb
#print Cat52.six
#print Cat52.five

#check Cat52.gap_comm
#check Cat52.band_comm
#check Cat52.band_ordered
#check Cat52.path_bound_ordered
#check Cat52.path_bound
#check Cat52.clique_bound
#check Cat52.sub_one
#check Cat52.cycle_edges
#check Cat52.cycle_shift
#check Cat52.cycle_bound
#check Cat52.Labels.pull
#check Cat52.hereditary
#check Cat52.not_difference
#check Cat52.cutPos_pos
#check Cat52.cut_edges
#check Cat52.cyclePos_pos
#check Cat52.cyclePos_edges
#check Cat52.afterCliqueCut_bounds
#check Cat52.afterCliqueCut_adj
#check Cat52.off_vertex
#check Cat52.missing_cycle
#check Cat52.missing_clique
#check Cat52.example_minimal
#check Cat52.Forbids.down
#check Cat52.small_embedding
#check Cat52.bounded_test
#check Cat52.obstruction_order
#check Cat52.infinitely_many
#check Cat52.no_finite_basis
#check Cat52.leaf_iff_degree_one
#check Cat52.Leaf.agree
#check Cat52.adjacent_leaves
#check Cat52.leaf_distance
#check Cat52.potential_distance
#check Cat52.Frame.isLeaf
#check Cat52.Frame.notLeaf
#check Cat52.Frame.different
#check Cat52.Frame.attached
#check Cat52.Frame.projection
#check Cat52.Frame.spine_upper
#check Cat52.Frame.spine_distance
#check Cat52.Frame.leaf_formula
#check Cat52.acyclic_of_rank
#check Cat52.comb_leaf
#check Cat52.comb_tree
#check Cat52.comb_spine
#check Cat52.comb_frame
#check Cat52.DiffAt.toTree
#check Cat52.edgeless_at
#check Cat52.difference_small
#check Cat52.empty_tree
#check Cat52.Frame.empty_spine_dist
#check Cat52.TreeAt.unshift
#check Cat52.TreeAt.below_two
#check Cat52.Literal.toDifference
#check Cat52.TreeAt.not_singleton
#check Cat52.Literal.not_singleton
#check Cat52.shifted_iff
#check Cat52.literal_iff
#check Cat52.singleton_type_iso
#check Cat52.literal_minimal_iff
#check Cat52.literal_not_infinite
#check Cat52.literal_two
#check Cat52.literal_no_family
#check Cat52.literal_no_finite_basis
#check Cat52.answer
#check Cat52.six_positive
#check Cat52.four_positive
#check Cat52.four_negative
#check Cat52.six_joint_negative
#check Cat52.five_joint_positive
#check Cat52.zero_clique
#check Cat52.six_zero_impossible
#check Cat52.singleton_control
#check Cat52.one_edge_allowed
#check Cat52.one_edge_excluded
#check Cat52.edgeless_star
#print Cat52.Statement
#check Cat52.verified

#print axioms Cat52.gap
#print axioms Cat52.Band
#print axioms Cat52.Labels
#print axioms Cat52.DiffAt
#print axioms Cat52.Difference
#print axioms Cat52.Leaf
#print axioms Cat52.Frame
#print axioms Cat52.TreeAt
#print axioms Cat52.Literal
#print axioms Cat52.Property
#print axioms Cat52.MinForbidden
#print axioms Cat52.Graph
#print axioms Cat52.InfinitelyMany
#print axioms Cat52.Forbids
#print axioms Cat52.FiniteBasis
#print axioms Cat52.exampleGraph
#print axioms Cat52.Problem52
#print axioms Cat52.gap_comm
#print axioms Cat52.band_comm
#print axioms Cat52.band_ordered
#print axioms Cat52.path_bound_ordered
#print axioms Cat52.path_bound
#print axioms Cat52.clique_bound
#print axioms Cat52.sub_one
#print axioms Cat52.cycle_edges
#print axioms Cat52.cycle_shift
#print axioms Cat52.cycle_bound
#print axioms Cat52.Labels.pull
#print axioms Cat52.hereditary
#print axioms Cat52.not_difference
#print axioms Cat52.cutPos
#print axioms Cat52.cutPos_pos
#print axioms Cat52.cut_edges
#print axioms Cat52.cyclePos
#print axioms Cat52.cyclePos_pos
#print axioms Cat52.cyclePos_edges
#print axioms Cat52.afterCliqueCut
#print axioms Cat52.afterCliqueCut_bounds
#print axioms Cat52.afterCliqueCut_adj
#print axioms Cat52.off_vertex
#print axioms Cat52.missing_cycle
#print axioms Cat52.missing_clique
#print axioms Cat52.example_minimal
#print axioms Cat52.Forbids.down
#print axioms Cat52.small_embedding
#print axioms Cat52.bounded_test
#print axioms Cat52.obstruction
#print axioms Cat52.obstruction_order
#print axioms Cat52.infinitely_many
#print axioms Cat52.no_finite_basis
#print axioms Cat52.leaf_iff_degree_one
#print axioms Cat52.Leaf.agree
#print axioms Cat52.adjacent_leaves
#print axioms Cat52.leaf_distance
#print axioms Cat52.potential_distance
#print axioms Cat52.Frame.isLeaf
#print axioms Cat52.Frame.notLeaf
#print axioms Cat52.Frame.different
#print axioms Cat52.Frame.attached
#print axioms Cat52.Frame.projection
#print axioms Cat52.Frame.spine_upper
#print axioms Cat52.Frame.spine_distance
#print axioms Cat52.Frame.leaf_formula
#print axioms Cat52.acyclic_of_rank
#print axioms Cat52.comb
#print axioms Cat52.comb_leaf
#print axioms Cat52.comb_tree
#print axioms Cat52.comb_spine
#print axioms Cat52.comb_frame
#print axioms Cat52.DiffAt.toTree
#print axioms Cat52.edgeless_at
#print axioms Cat52.difference_small
#print axioms Cat52.empty_tree
#print axioms Cat52.Frame.empty_spine_dist
#print axioms Cat52.TreeAt.unshift
#print axioms Cat52.TreeAt.below_two
#print axioms Cat52.Literal.toDifference
#print axioms Cat52.TreeAt.not_singleton
#print axioms Cat52.Literal.not_singleton
#print axioms Cat52.shifted_iff
#print axioms Cat52.literal_iff
#print axioms Cat52.singleton_type_iso
#print axioms Cat52.literal_minimal_iff
#print axioms Cat52.literal_not_infinite
#print axioms Cat52.literal_two
#print axioms Cat52.literal_no_family
#print axioms Cat52.literal_no_finite_basis
#print axioms Cat52.answer
#print axioms Cat52.six
#print axioms Cat52.six_positive
#print axioms Cat52.four_positive
#print axioms Cat52.four_negative
#print axioms Cat52.six_joint_negative
#print axioms Cat52.five
#print axioms Cat52.five_joint_positive
#print axioms Cat52.zero_clique
#print axioms Cat52.six_zero_impossible
#print axioms Cat52.singleton_control
#print axioms Cat52.one_edge_allowed
#print axioms Cat52.one_edge_excluded
#print axioms Cat52.edgeless_star

#print axioms Cat52.Statement
#print axioms Cat52.verified
