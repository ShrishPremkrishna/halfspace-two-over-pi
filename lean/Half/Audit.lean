import Half.Final
import Half.TreeLink
import Half.TreeReady
import Half.FullTables
import Half.FullMiddle
import Half.FullUpper
import Half.FullRows
import Half.ListPlan
import Half.ListFurther
import Half.ListTwo
import Half.ListHybridSample
import Half.ListExamples
import Half.ListLightSample
import Half.ListPairSample
import Half.ListSample
import Half.TestHigh
import Half.TestHundred
import Half.TestMidAuto
import Half.TestRatioRows
import Half.TestSparseEight
import Half.TestSparseFour
import Half.TestSparseSix
import Half.TestTrial
import Half.TestTwo
import Half.SelGridJoin
import Half.SelRowCover
import Half.SelCredit
import Half.SelComparison
import Half.SelNormal
import Half.SelMiddle
import Half.SelA
import Half.SelSlice
import Half.SelGreedy
import Half.SelSigns
import Half.SelPrice
import Half.SelFar
import Half.SelCentral
import Half.SelCells
import Half.SelContacts
import Half.Join
import Half.TwoRemaining
import Half.FourLightWin
import Half.CountStrict
import Half.TwoContacts
import Half.MatrixTest
import Half.CountBox
import Half.TwoFinal

#print Halfspace.Cube
#print Halfspace.sg
#print Halfspace.lin
#print Halfspace.Ex
#print Halfspace.W
#print Halfspace.dot
#print Halfspace.Two.F
#print Halfspace.Two.Strict
#print Halfspace.Two.vec
#print Halfspace.Two.mass
#print Halfspace.Two.ratio
#print Halfspace.Two.odds
#print Halfspace.Two.flat
#print Halfspace.Two.special
#print Halfspace.Two.ContactRow
#print Halfspace.Two.multiplicity
#print Halfspace.Two.Matches
#print Halfspace.Two.Listed
#print Halfspace.Two.Near
#print Halfspace.Two.Contact
#print Halfspace.Two.Selects
#print Halfspace.Two.Stable
#print Halfspace.Two.Blocks
#print Halfspace.Two.Small
#print Halfspace.Two.Large
#print Halfspace.Two.Middle
#check @Halfspace.Two.affine
#print axioms Halfspace.Two.affine
#print axioms Halfspace.Two.blocks_of_stable
#print axioms Halfspace.Two.switch_test
#check @Halfspace.flat_block
#print axioms Halfspace.flat_block
#print axioms Halfspace.Two.flat_contact
#print axioms Halfspace.Two.affine_of_overlap
#print Halfspace.Two.twoRadius
#print Halfspace.G.mixed
#print Halfspace.Two.MixedAt
#print Halfspace.Two.MixedWin
#print Halfspace.Two.TwoWeights
#check @Halfspace.Two.two_of_mixed
#check @Halfspace.Two.pure_twos
#check @Halfspace.Two.mixed_one_four
#print axioms Halfspace.Two.two_of_mixed
#print axioms Halfspace.Two.pure_twos
#print axioms Halfspace.Two.mixed_one_four
#print axioms Halfspace.Two.reserve_component
#check @Halfspace.Two.mixed_one
#print axioms Halfspace.Two.mixed_one
#print axioms Halfspace.Two.Marked.second
#print axioms Halfspace.Two.Poly.sound
#check @Halfspace.Two.mixed_two_lights
#print axioms Halfspace.Two.mixed_two_lights
#print axioms Halfspace.Two.mixed_null
#check @Halfspace.Two.mixed_one_all
#check @Halfspace.Two.two_of_remaining
#print axioms Halfspace.Two.mixed_one_all
#print axioms Halfspace.Two.two_of_remaining

#check @Halfspace.Two.FourOdd.win
#print axioms Halfspace.Two.FourOdd.win
#check @Halfspace.Two.mixed_four_lights
#check @Halfspace.Two.two_of_six
#print axioms Halfspace.Two.Tilt.mixed_tilt
#print axioms Halfspace.Two.mixed_four_lights
#print axioms Halfspace.Two.two_of_six
#check @Halfspace.Two.Count.recurrence
#check @Halfspace.Two.Count.fourth
#check @Halfspace.Two.Count.strict_mean
#print axioms Halfspace.Two.Count.recurrence
#print axioms Halfspace.Two.Count.ratio_one
#print axioms Halfspace.Two.Count.ratio_step
#print axioms Halfspace.Two.Count.fourth
#print axioms Halfspace.Two.Count.strict_mean

#check @Halfspace.Two.Count.tie_lower
#print axioms Halfspace.Two.Count.tie_lower
#print axioms Halfspace.Two.Count.Box.enclosure
#print axioms Halfspace.Two.Count.Box.six
#print axioms Halfspace.Two.Count.Box.four
#print axioms Halfspace.Two.Count.Box.three
#print axioms Halfspace.Two.Count.Box.two
#print axioms Halfspace.Two.Count.target_upper
#check @Halfspace.Two.Count.transfer
#print axioms Halfspace.Two.Count.transfer
#check @Halfspace.Two.Sample.matrix
#print axioms Halfspace.Two.Sample.matrix
#check @Halfspace.Two.Sample.Check.win
#print axioms Halfspace.Two.Sample.Check.win
#print Halfspace.Two.Table.milli
#print Halfspace.Two.Table.Profiles
#print Halfspace.Two.Table.Extras
#print Halfspace.Two.Table.Interior
#check @Halfspace.Two.Table.profiles
#check @Halfspace.Two.Table.finite
#check @Halfspace.Two.Table.large
#check @Halfspace.Two.Table.baseline
#print axioms Halfspace.Two.Table.profiles
#print axioms Halfspace.Two.Table.finite
#print axioms Halfspace.Two.Table.large
#print axioms Halfspace.Two.Table.baseline
#print Halfspace.Two.Stable
#check @Halfspace.Two.Form.upper_win
#print axioms Halfspace.Two.Form.upper_win
#print axioms Halfspace.Two.Form.pair_far
#print axioms Halfspace.Two.Form.pair_near
#check @Halfspace.Two.Table.interior
#print axioms Halfspace.Two.Table.interior
#check @Halfspace.Two.Table.extras
#print axioms Halfspace.Two.Table.extras
#print axioms Halfspace.Two.Table.two_weights
#check @Halfspace.Two.Table.maximum_two
#print axioms Halfspace.Two.Table.maximum_two
#print Halfspace.Two.upperContacts
#print axioms Halfspace.Two.Sel.positive_even
#print axioms Halfspace.Two.Sel.gaussian
#print axioms Halfspace.Two.Sel.distSq_split
#print axioms Halfspace.Two.Sel.positive_score
#print axioms Halfspace.Two.Sel.contact_of_line
#print axioms Halfspace.Two.Sel.tan_sixth
#print axioms Halfspace.Two.Sel.cos_sixth
#print axioms Halfspace.Two.Sel.beta_sq
#print axioms Halfspace.Two.Sel.central
#print Halfspace.Two.Sel.Minorizes
#print Halfspace.Two.Sel.weight
#print axioms Halfspace.Two.Sel.response_le
#print axioms Halfspace.Two.Sel.band_identity
#print axioms Halfspace.Two.Sel.minorant
#print axioms Halfspace.Two.Sel.correction_mean
#print axioms Halfspace.Two.Sel.kernel_comparison
#print axioms Halfspace.Two.Sel.scaled
#print axioms Halfspace.Two.Sel.comparison_of_scalar
#print axioms Halfspace.Two.Sel.reference_moment
#print axioms Halfspace.Two.Sel.far_pointwise
#print axioms Halfspace.Two.Sel.moment_recurrence
#print axioms Halfspace.Two.Sel.lattice_sum
#print axioms Halfspace.Two.Sel.cellCost_le
#print axioms Halfspace.Two.Sel.far
#print axioms Halfspace.Two.Sel.envelope
#print axioms Halfspace.Two.Sel.weight_lower
#print axioms Halfspace.Two.Sel.correction_le
#print axioms Halfspace.Two.Sel.gain_pointwise
#print axioms Halfspace.Two.Sel.gain_full
#print axioms Halfspace.Two.Sel.fullGain_lower
#print axioms Halfspace.Two.Sel.gain_truncated
#print axioms Halfspace.Two.Sel.integrated_gain
#print axioms Halfspace.Two.Sel.tail_split
#print axioms Halfspace.Two.Sel.select_of_near
#print axioms Halfspace.Two.Sel.small_cost
#print Halfspace.Two.Sel.SmallNear
#print axioms Halfspace.Two.Sel.small_of_near
#print axioms Halfspace.Two.Sel.score_fourth
#print axioms Halfspace.Two.Sel.gap_by_mass
#print axioms Halfspace.Two.Sel.gap_between
#print axioms Halfspace.Two.Sel.ratio_upper
#print axioms Halfspace.Two.Sel.profile_row
#print axioms Halfspace.Two.Sel.short_listed
#print axioms Halfspace.Two.Sel.center_lower
#print axioms Halfspace.Two.Sel.greedy_near
#print axioms Halfspace.Two.Sel.logFactor_scale
#print axioms Halfspace.Two.Sel.project_product
#print axioms Halfspace.Two.Sel.switch_bound
#print axioms Halfspace.Two.Sel.home_sixth
#print axioms Halfspace.Two.Sel.Cluster.peak
#print axioms Halfspace.Two.Sel.Cluster.window
#print axioms Halfspace.Two.Sel.SliceBound.sound
#print axioms Halfspace.Two.Sel.Q.expUp_ge
#print axioms Halfspace.Two.Sel.Q.sliceUp_sound
#print axioms Halfspace.Two.Sel.Box.checked
#print axioms Halfspace.Two.Sel.Chain.sound
#print axioms Halfspace.Two.Sel.RegionA.certificate
#print axioms Halfspace.Two.Sel.RegionA.Setup.integral
#print axioms Halfspace.Two.Sel.RegionA.small_near
#check Halfspace.Two.small_upperContacts
#print axioms Halfspace.Two.small_upperContacts
#print axioms Halfspace.Two.Sel.excess_comparison
#print axioms Halfspace.Two.Sel.select_of_excess
#print axioms Halfspace.Two.Sel.jumpLoss_le
#print axioms Halfspace.Two.Sel.active_budget
#print axioms Halfspace.Two.Sel.edge_component
#print axioms Halfspace.Two.Sel.Path.Ordered.bound
#print axioms Halfspace.Two.Sel.Path.mass_two_steps
#print axioms Halfspace.Two.Sel.Path.split_cells
#print axioms Halfspace.Two.Sel.Path.select_of_potential
#print axioms Halfspace.Two.Sel.Path.middle_of_potentials
#print axioms Halfspace.Two.Sel.Middle.origin_credit
#print axioms Halfspace.Two.Sel.Middle.weak_credit
#print axioms Halfspace.Two.Sel.Middle.credit_mesh
#print axioms Halfspace.Two.Sel.Middle.budget_credit
#print axioms Halfspace.Two.Sel.Middle.ratio_or_exception
#print axioms Halfspace.Two.Sel.Middle.active_of_hit
#print axioms Halfspace.Two.Sel.Middle.RowInput.center_entry
#print axioms Halfspace.Two.Sel.Middle.center_ok
#print axioms Halfspace.Two.Sel.Middle.rows_for_hits
#print axioms Halfspace.Two.Sel.Middle.verified
#print axioms Halfspace.Two.Sel.Middle.Pair.guarded
#print axioms Halfspace.Two.Sel.Middle.lines_ok
#print axioms Halfspace.Two.Sel.Middle.Face.charge_bound
#print axioms Halfspace.Two.Sel.Middle.Pair.transition
#print axioms Halfspace.Two.Sel.Middle.kernel_chord
#print axioms Halfspace.Two.Sel.Middle.rect_bound
#print axioms Halfspace.Two.Sel.Middle.knot_chord
#print axioms Halfspace.Two.Sel.Middle.half_price
#print axioms Halfspace.Two.Sel.Middle.Pair.edge_fit
#print axioms Halfspace.Two.Sel.Middle.fits
#print axioms Halfspace.Two.Sel.Middle.check_scalar
#print axioms Halfspace.Two.Sel.Middle.check_certified
#check Halfspace.Two.Sel.Middle.check_selects
#print axioms Halfspace.Two.Sel.Middle.check_selects
#print axioms Halfspace.Two.Sel.Middle.Grid.cover
#print axioms Halfspace.Two.Sel.Middle.Grid.bands_valid
#print axioms Halfspace.Two.Sel.Middle.Grid.box_count
#print Halfspace.Two.Sel.Middle.Grid.Checked
#print Halfspace.Two.Sel.Middle.Grid.Passed
#print Halfspace.Two.Sel.Middle.Grid.Tile.Passed
#print Halfspace.Two.Sel.Middle.Grid.HighTree
#print Halfspace.Two.Sel.Middle.Grid.MomentTree
#check Halfspace.Two.Sel.Middle.Grid.boxes_select
#print axioms Halfspace.Two.Sel.Middle.Grid.boxes_select
#check Halfspace.Two.Sel.Middle.Grid.low_moment_selects
#print axioms Halfspace.Two.Sel.Middle.Grid.low_moment_selects
#check Halfspace.Two.Sel.Middle.Grid.middle
#print axioms Halfspace.Two.Sel.Middle.Grid.middle
#check Halfspace.Two.Sel.Middle.grid_checked
#print axioms Halfspace.Two.Sel.Middle.grid_checked

#print Halfspace.Two.Trees.Root
#print Halfspace.Two.Trees.HighRoot
#print axioms Halfspace.Two.Trees.Root.selects
#print axioms Halfspace.Two.Trees.HighRoot.selects
#print axioms Halfspace.Two.Trees.ready
#print axioms Halfspace.Two.Trees.link
#print axioms Halfspace.Two.Test.uniform_low
#print axioms Halfspace.Two.Test.uniform_middle
#print axioms Halfspace.Two.Test.uniform_high
#print axioms Halfspace.Two.Test.uniform_eight_to_twenty_two
#print axioms Halfspace.Two.Test.uniform_six
#print axioms Halfspace.Two.Test.uniform_four
#print axioms Halfspace.Two.Test.uniform_two
#print axioms Halfspace.Two.Test.uniform_zero
#print axioms Halfspace.Two.Test.uniform_zero_odd
#print axioms Halfspace.Two.Test.Full.sharedCells_ok
#print axioms Halfspace.Two.Test.Full.sharedAll_valid
#print axioms Halfspace.Two.Test.Full.sweep_sound
#print axioms Halfspace.Two.Test.Full.zoneMiddle_sound
#print axioms Halfspace.Two.Test.Full.rows_of
#print axioms Halfspace.Two.Test.Full.cleared_of
#print axioms Halfspace.Two.Test.Full.even_rows
#check @Halfspace.Two.Test.Full.upper_blocks
#print axioms Halfspace.Two.Test.Full.upper_blocks
#print axioms Halfspace.Two.Test.Full.scalar_stable
#print axioms Halfspace.Two.Test.fromFiles
#print axioms Halfspace.Two.Test.joined3
#print axioms Halfspace.Two.Test.joined4
#print axioms Halfspace.Two.Test.joined5
#print axioms Halfspace.Two.Test.listComplete
#print axioms Halfspace.Two.Test.twos_of_input
#print axioms Halfspace.Two.Test.checked_hybrid
#print axioms Halfspace.Two.Trees.high_checked
#check Halfspace.Two.Trees.root_checked
#print axioms Halfspace.Two.Trees.root_checked
#print axioms Halfspace.Two.concentrated_upperContacts
#print axioms Halfspace.Two.high_upperContacts
#print axioms Halfspace.Two.Test.eventRows
#print axioms Halfspace.Two.Test.Full.replays
#check @Halfspace.Two.blocks_upperContacts
#print axioms Halfspace.Two.blocks_upperContacts
#check @Halfspace.weight_ge_two_div_pi
#print axioms Halfspace.weight_ge_two_div_pi
#check @Halfspace.weight_gt_two_div_pi
#print axioms Halfspace.weight_gt_two_div_pi
#check @Halfspace.odonnell
#print axioms Halfspace.odonnell
