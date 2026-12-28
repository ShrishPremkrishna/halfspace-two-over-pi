# From the paper to the Lean statements

The Lean kernel has checked every part of Theorem 1.1, including all the finite calculations, in a clean build. On December 27, 2026, `con-leche` (bundled with Lean 4.37.0-rc2) accepted all 501,066 declarations in the proof export in verified mode and matched the separate statement. On December 28 it rejected the altered target with 0.637 in trusted mode. `nanoda` has given no verdict. Section 10.2 describes the independent checks. The [replay log](lean/REPLAY.md) gives the commands and measurements. No numerical hypotheses remain. The statement in `lean/Challenge.lean` uses only mathlib. In `lean/replay/Compare.lean`, the theorem in `lean/Half/Final.lean` proves it directly. The axiom reports are in `lean/audit.txt`.

The tables use names relative to `Halfspace`. Each file name refers to a module in `lean/Half`.

The block vector k is `Two.vec k`, d is `Two.mass k`, R is `Two.ratio k`, q is `Two.odds k`, F(a) is `Two.F a`, W(a) is `W a`. A contact in the list is `Two.Near Two.upperContacts a k r`, and `Two.Contact` says that there is one. Lemma B for a block and a radius is `Two.Stable k r`, and for ℓ twos and m ones it is `Two.MixedAt ℓ m r`.

`python3 check.py LEAN` looks up every name of the tables in the folder LEAN (the one that contains `Half`, `replay` and `generate`), with its namespace and file. It ends with an error if the folder is absent. `python3 check.py LEAN --lean` prints a Lean file with `#check @name` for all of them.

## Introduction and reduction

| Statement | Lean | File |
|---|---|---|
| Theorem 1.1, non-strict and strict inequalities, n ≥ 0 | `weight_ge_two_div_pi`, `weight_gt_two_div_pi` | Final, Final |
| the form in O’Donnell, n ≥ 1, f = 1 if a·x ≥ s and −1 otherwise | `odonnell` | Final |
| the reduction | `Two.affine` | Join |
| the cube, the form, the mean | `Cube`, `sg`, `lin`, `Ex` | Defs |
| strictness by rationality of W and irrationality of 2/π | inside `weight_gt_two_div_pi`, by the private lemma `strict_of_boolean` | Final, Final |
| majority and sharpness (introduction, README) | cited background, O’Donnell, Chapters 2 and 5. The arithmetic in the separate control for 1001 bits is in the last example of replay/Controls.lean | |
| (1.2) | `W_ge_abs` | Directions |
| (1.4), including the signed term | `Two.switch_test`, `Two.safe_self`, `Two.Test.support_self` | Switch, Switch, TestRadial |
| (1.5), and its consequence used in Section 5 | `Y.pn_wallis`, `Two.Test.wallis_flat` | FlatTools, TestUniform |
| (1.6), with a constant | `szarek`, `G.shifted_lower` | Szarek, JointTest |
| (2.2), and the bound for R > 8 that follows from it (after (8.6)) | `Two.Sel.Middle.fourth_congr`, `Two.Sel.Middle.fourth_integral` | SelExpand, SelExpand |
| the numbers of blocks in Section 2 and in Table 5 | no Lean theorem about the numbers. Lean proves that the lists are complete (below); `check.py` counts the blocks of Section 2 and checks the radii of the 25,572 finite profiles against Table 1 | |
| removing ties, the additional bit | `Y.remove_ties`, `W_cons` | Affine, Affine |
| (2.3) and (2.4), the line distance | `Two.error_orthogonal`, `Two.error_sq`, `Two.line_sq`, `Two.error_of_line` | Geometry |
| (2.3), the cap in terms of the score and of the error | `Two.cap_iff_error`, `Two.cap_iff_score` | Geometry, Geometry |
| Table 1 | `Two.Listed`, `Two.upperContacts` | Contact, SelContacts |
| Lemma S for the list | `Two.Small`, `Two.Middle`, `Two.Large` | Contact, Contact, Contact |
| Lemma B for the list | `Two.Blocks`, `Two.blocks_upperContacts` | Contact, FullBlocks |
| (2.1) from the two lemmas | `Two.homogeneous` | Join |
| (2.5) | `Two.Test.stable_half`, `Two.Test.half_ratio` | TestZero, TestZero |

## Tests and flat blocks

| Statement | Lean | File |
|---|---|---|
| Lemma 3.1 (i), (3.1) | `Two.Test.radial` | TestRadial |
| Lemma 3.1 (ii), safety and the bound on ties | `Two.Tilt.safe`, `Two.Tilt.bound`, `Y.pair_point` | BlockTilt, BlockTilt, Directions |
| Lemma 3.1 (iii), uniform slope criterion and the comparison in its proof | `Two.null_switch`, `G.slope`, `G.switch_test` | NullSwitch, Projection, Projection |
| (3.2) | `Two.Sample.conditional`, `Two.Sample.bound`, `Two.matched_holder` | TripleSampler, TripleSampler, MixedSupport |
| Lemma 3.2, first part | `Y.form_lower` | SliceMoment |
| Lemma 3.2, second part | `Two.Tilt.common_half` | CommonSlices |
| Flat blocks, radius .714 | `flat_block` | Flat |
| the sorted reduction and the two-bit case | `Two.flat.head`, `G.sorted_flat`, `G.pair_case`, `G.large_tail` | Flat, FlatSorted, SmallBlocks, SmallBlocks |
| the facts (a) and (b) | `G.large_pair_raw`, `G.joint` | SmallBlocks, JointTest |
| four bits: no free pair, the two chords, the conclusion | `Y.Deficit.no_free_pair`, `G.four_scalar714`, `G.four_case714` | FlatFour, FlatFour, FlatSorted |
| (3.4) and the tilt | `Y.limited_free`, `Y.limited_same`, `Y.limited_mixed`, `Y.limited_opposite`, `Y.Deficit.tilt`, `Y.arc_lower` | FlatPairs, FlatPairs, FlatPairs, FlatPairs, FlatTilt, FlatTilt |
| six, eight, ten bits | `Y.SmallCase.retain`, `Y.SmallCase.impossible` | YcRetain, YcSort |
| twelve and more | `Y.phase_round`, `Y.Deficit.large_false` | FlatRound, FlatLarge |

## Blocks of twos and ones

| Statement | Lean | File |
|---|---|---|
| Lemma B for all blocks of maximum 2 | `Two.Table.maximum_two` | TwoFinal |
| no ones | `G.pure_twos` | MixedEnds |
| two ones, radius .70 | `Two.mixed_two_lights_at` | LightWin |
| (4.1) | `Two.Count.light_sign`, `Two.Count.heavy_sign`, `Two.Count.strict_mean` | CountStrict, CountStrict, CountStrict |
| (4.2), (4.3) | `Two.Count.recurrence`, `Two.Count.moment₂`, `Two.Count.fourth` | CountSecond, CountSecond, CountFourth |
| one two, four ones | `Two.mixed_one_four` | MixedFour |
| (4.4) for m = 4, including the drift | `G.four_support` | MixedFour |
| (4.4), (4.5) for m = 6, 8, 10 and m ≥ 12 | `Two.Lone.test6`, `Two.Lone.eight_test`, `Two.Lone.ten_test`, `Two.Lone.large_test` | LoneBounds, ExtraOne, ExtraOne, LoneBounds |
| four ones, even ℓ, radius .70: ℓ ≥ 6, ℓ = 2, ℓ = 4 | `Two.FourEven.wide`, `Two.FourEven.extra2`, `Two.FourEven.extra4` | FourLightWin, ExtraTilt, ExtraTilt |
| four ones, odd ℓ ≥ 5, radius .70 | `Two.FourOdd.wide` | FourOddWin |
| (2³, 1⁴) | `Two.Three.win` | ExtraThree |
| Lemma 4.1, deletion and transfer to uniform ties | `Two.Count.deletion`, `Two.Count.walk_test`, `Two.Count.transfer`, `Two.Count.simulate` | CountDelete, CountWalk, CountTransfer, CountFiber |
| (4.6), moments and variance for fixed triple count, quadratic substitution | `Two.Sample.moments`, `Two.Sample.law`, `Two.Sample.absorb` | EdgeMoments, EdgeLaw, EdgeAbsorb |
| (4.7), the bound on ties | `Two.Sample.tangent`, `Two.Sample.integrated_bound`, `Two.Sample.matrix` | TripleSampler, EdgeLaw, EdgeAbsorb |
| (4.8) | `Two.Sample.Meets`, `Two.Sample.Check.win` | MatrixTest, MatrixTest |
| Proposition 4.2 | `Two.Table.interior` | TwoInterior |
| (4.9) | `Two.Count.tie_lower` | CountLower |
| (b), (c), (d) of its proof | `Two.Count.Box.enclosure`, `Two.Form.corner_win`, `Two.Form.finite_win` | CountBox, MatrixFar, MatrixFinite |
| two twos | `Two.Pair.win`, `Two.Form.pair_far` | TwoTilt, MatrixTwo |

## Blocks of maximum at least three

| Statement | Lean | File |
|---|---|---|
| (5.1) | `Two.Test.of_drift` | TestRadial |
| two odd entries: the relation on ties, the merged block | `Two.Test.tie_bit`, `Two.Test.stable_pair` | TestTwoParity, ListPair |
| (5.3) | `Two.Test.of_quartic`, `Two.Test.stable` | TestQuartic, TestQuartic |
| the direct test | `Two.Test.checked_signed`, `Two.Test.checked_pair` | TestCheck, ListPairCheck |
| (5.4) | `Two.Test.probability_inversion`, `Two.Test.drift_inversion`, `Two.Test.gain_inversion` | TestUniform, TestInversion, TestInversion |
| (5.5) | `Two.Test.uniform_test` | TestUniform |
| Lemma 5.1 | `Two.Test.central_gain`, `Two.Test.central_mass`, `Two.Test.central_drift` | TestCentralGain, TestOuterMass, TestCentralDrift |
| Lemma 5.2, even mass and projection | `Two.Test.nearest_even`, `Two.Test.projection_disk`, `Two.Test.disk_le`, `Two.Test.squared_shift`, `Two.Test.ShiftData.project` | TestLattice, TestDisk, TestDisk, TestDisk, TestRegion |
| (5.8), the fourth powers and rounded bounds | `Two.Test.lattice_fourth`, `Two.Test.fourth_distance`, `Two.Test.fourth_projection` | TestLatticeFourth |
| (5.8), finite intervals and the large lattice masses | `Two.Test.fourth_valid`, `Two.Test.ShiftInput.bonus`, `Two.Test.covers_fourth`, `Two.Test.far` | TestFourthWindow, TestFourthWindow, TestFourthWindow, TestRegion |
| Lemma 5.2, the last claim, the pointwise step | `Two.Test.lattice_charge` | TestPrice |
| Lemma 5.2, the last claim ((5.9) implies that h_j = h is allowed) | `Two.Test.Budget.price`, from `Two.Test.tangent_budget` and `Two.Test.raw_price` | TestExcess, TestExcess, TestExcess |
| Table 2 | `Two.Test.highFirst`, `Two.Test.highLast`, `Two.Test.fourShift`, `Two.Test.mergeShift`, `Two.Test.midFirst`, `Two.Test.midShift28`, `Two.Test.baseOrd`, `Two.Test.baseMerge`, `Two.Test.ratioInv0` | TestHighTables, TestHighTables, TestSparseTable4, TestTwoTable, TestMidTables, TestMidTables, TestRatioTables, TestRatioTables, TestRatioTables |
| (5.10), (5.11) | `Two.Test.HighData.central_mean`, `Two.Test.HighData.large_mean` | TestHighMean, TestSparseLarge |
| (5.12) | `Two.Test.drift_sharp` | TestHighEnvelope |
| (5.14) | `Two.Test.outer_constants` | TestHighEnvelope |
| (5.15) | `Two.Test.reflected_sum`, `Two.Test.Roof.endpoint` | TestEndSum, TestHighRoof |
| (5.16) | `Two.Test.HighData.high_test` | TestHighTest |
| (5.18) | `Two.Test.sine_fraction`, `Two.Test.SineCap.bound` | TestSparseSine, TestSparseSine |
| (5.19) | `Two.Test.SparseData.compare`, `Two.Test.SparseData.compare_four` | TestSparseTest, TestSparseFourTest |
| two odd entries, no tie | `Two.Test.SparseData.two_compare`, `Two.Test.SparseData.few_strict` | TestTwoTest, TestZero |
| (5.20), (5.21) | `Two.Test.middle_test`, `Two.Test.MidData.automatic` | TestMiddle, TestMidAuto |
| Proposition 5.3, row 1 | `Two.Test.uniform_high` | TestHigh |
| row 2 | `Two.Test.uniform_eight_to_twenty_two` | TestSparseEight |
| row 3 | `Two.Test.uniform_six` | TestSparseSix |
| row 4 | `Two.Test.uniform_four` | TestSparseFour |
| row 5 | `Two.Test.uniform_two` | TestTwo |
| row 6, and k/2 a block | `Two.Test.uniform_zero_odd`, `Two.Test.uniform_zero` | TestZero, TestZero |
| row 7 | `Two.Test.uniform_middle` | TestMidAuto |
| row 8 | `Two.Test.uniform_low` | TestRatioRows |
| (5.17) | `Two.Test.defects`, `Two.Test.ratio_sparse` | TestSparseDrift, TestSparseDrift |
| the two inequalities with two frequencies | `Two.Test.double_minorant`, `Two.Test.minorant` | TestDouble, TestMinorant |
| Section 5.5: covariances, the inverse step, the tilt | `Two.Test.light_band`, `Two.Test.light_test`, `Two.Test.Tilt.bound` | TestCovariance, TestLightTest, TestTilt |
| the scalar test | `Two.Test.Full.scalar_stable` | FullScalar |
| the pair test with exact values | `Two.Test.checked_light` | TestLightInt |
| (5.24) | `Two.Test.mix_support` | ListAuxCheck |
| the pair test for d ≤ 160, without and with its three improvements | `Two.Test.Finite.checked`, `Two.Test.checked_hybrid`, `Two.Test.checked_broad`, `Two.Test.checked_tight`, `Two.Test.Separated.separate` | ListLight, ListHybrid, ListSharpRows, ListSharpRows, ListSeparate |
| the event test: (5.25), the matching bound, the 29 blocks | `Two.Event.safe`, `Two.Event.Noise.support`, `Two.Test.eventRows` | EventPoint, EventMatch, EventRows |
| the extra value in the event test | `Two.Event.check_2_4_2`, `Two.Event.check_0_8_6` | EventSmall |
| d ≥ 162: the list is complete | `Two.Test.Full.upper_blocks`, `Two.Test.Full.sweep_sound` | FullUpper, FullVisit |
| Proposition 5.4 from the finite checks | `Two.blocks_upperContacts` | FullBlocks |
| Table 5, d ≥ 162, the kernel run | `Two.Test.Full.replays` | FullReplay |
| Table 5, d ≤ 160, the kernel run | `Two.Test.joined3`, `Two.Test.joined4`, `Two.Test.joined5`, `Two.Test.listComplete` | ListJoin, ListJoin, ListJoin, ListJoin |

## Lemma S: first estimates and region A

| Statement | Lean | File |
|---|---|---|
| h ≥ .80 | `Two.selection_eight_tenths` | Join |
| Lemma 6.1 | `Two.Sel.minorant`, `Two.Sel.correction_mean`, `Two.Sel.envelope` | SelMinor, SelComparison, SelEnvelope |
| Lemma 6.1: ω decreases, ω is convex, ω₀ is nonincreasing for πs ≤ .95 | `Two.Sel.Middle.weight_anti`, `Two.Sel.Middle.weight_convex`, `Two.Sel.Middle.correction_anti` | SelDecreasing, SelConvex, SelDecreasing |
| Proposition 6.2 | `Two.Sel.kernel_comparison`, `Two.Sel.excess_comparison` | SelComparison, SelFloor |
| (6.3) | `Two.Sel.central` | SelCentral |
| (6.4) | `Two.Sel.positive_even`, `Two.Sel.gaussian`, `Two.Sel.distSq_split` | SelCells, SelCells, SelCells |
| Lemma 6.3 | `Two.Sel.gap_small`, `Two.Sel.gap_large`, `Two.Sel.gap_by_mass`, `Two.Sel.gap_between` | SelGap |
| Lemma 6.4 | `Two.Sel.ratio_upper`, `Two.Sel.Middle.expand_fourth` | SelRatio, SelExpand |
| Lemma 6.5 | `Two.Sel.logFactor_scale`, `Two.Sel.project_product`, `Two.Sel.jumpLoss_le`, `Two.Sel.sideLoss_add` | SelLogCos, SelJensen, SelSides, SelSides |
| Lemma S for h ≤ .20 | `Two.small_upperContacts` | SelA |
| (7.1), (7.2) | `Two.Sel.integrated_gain`, `Two.Sel.far`, `Two.Sel.small_cost` | SelBudget, SelTail, SelSmallCost |
| (7.3) | `Two.Sel.center_lower` | SelCenters |
| (7.4) and the cells of a cluster | `Two.Sel.RegionA.Setup.separate`, `Two.Sel.Peak.home`, `Two.Sel.component_upper`, `Two.Sel.switch_bound` | SelAGroup, SelPeak, SelMotion, SelSwitch |
| rectangle sums | `Two.Sel.Q.sliceUp_sound`, `Two.Sel.Box.checked`, `Two.Sel.RegionA.Setup.cluster_cost` | SelSliceUp, SelChecked, SelAGroup |
| Table 6 | `Two.Sel.RegionA.low_cover`, `Two.Sel.RegionA.high_cover` | SelACover, SelACover |
| the sum | `Two.Sel.RegionA.certificate` | SelACert |

## Region B

| Statement | Lean | File |
|---|---|---|
| the chain | `Two.Sel.nearest_mono`, `Two.Sel.Path.mass_two_steps`, `Two.Sel.Path.split_cells` | SelCells, SelOrdered, SelOrdered |
| (8.3) | `Two.Sel.edge_component`, `Two.Sel.active_budget` | SelSides, SelSides |
| the credit, (8.4) | `Two.Sel.Middle.budget_credit`, `Two.Sel.Middle.floor_dist_low`, `Two.Sel.Middle.floor_dist_high` | SelCredit, SelFloorDist, SelFloorDist |
| d = 2 | `Two.Sel.Middle.two_gap`, `Two.Sel.Middle.no_mass_two` | SelActive |
| (8.5), (8.6), the seven blocks | `Two.Sel.Middle.RowInput.center_entry`, `Two.Sel.Middle.profile_test`, `Two.Sel.Middle.only_exception`, `Two.Sel.Middle.ratio_or_exception` | SelEntry, SelException, SelException, SelException |
| (8.7), short gaps | `Two.Sel.Middle.gap_code`, `Two.Sel.Middle.short_gap` | SelGapCode, SelGapCode |
| upper bounds and edge tests | `Two.Sel.Middle.Face.cap_bound`, `Two.Sel.Middle.Pair.compatible`, `Two.Sel.Middle.Pair.edge_fit` | SelCap, SelTransitions, SelEdgeFit |
| (8.8) | `Two.Sel.Middle.Face.charge_bound`, `Two.Sel.Path.compatible` | SelCharge, SelState |
| (8.9) | `Two.Sel.Path.beyond_pass`, `Two.Sel.Middle.Pair.guarded` | SelState, SelGuard |
| the prices | `Two.Sel.Middle.knot_chord`, `Two.Sel.Middle.half_price` | SelKnot, SelHalfPrice |
| Proposition 8.1 | `Two.Sel.Path.Verified`, `Two.Sel.Path.select_of_potential`, `Two.Sel.Middle.verified`, `Two.Sel.Middle.fits` | SelState, SelTransfer, SelVerified, SelBoxSelect |
| Proposition 8.2, for a box and the covering | `Two.Sel.Middle.check_selects`, `Two.Sel.Middle.Grid.cover`, `Two.Sel.Middle.Grid.boxes_select` | SelBoxSelect, SelGridCover, SelGridJoin |
| Proposition 8.2, the 176 boxes | `Two.Sel.Middle.Grid.box_count`, `Two.Sel.Middle.Grid.bands_valid`, `Two.Sel.Middle.grid_checked` | SelGrid, SelGrid, SelGridReplay |

## Region C

| Statement | Lean | File |
|---|---|---|
| Five lists and meshes | `Two.Trees.mesh0`, `Two.Trees.mesh1`, `Two.Trees.mesh2`, `Two.Trees.mesh3`, `Two.Trees.mesh4` | TreeMesh0, TreeMesh1, TreeMesh2, TreeMesh3, TreeMesh4 |
| Proposition 9.1 | `Two.Trees.minorant`, `Two.Trees.weights_ok` | TreeMinorant, TreeMeshes |
| (9.1), and the threshold test | `Two.Trees.weighted_mean`, `Two.Trees.passes_sound` | TreeMinorant |
| cuts, boxes with small b in the first tree only | `Two.Trees.join_safe`, `Two.Trees.Fits.heavy` | TreeBox, TreeFourth |
| the leaves: contact, direct, shell, sign | `Two.Trees.block_safe`, `Two.Trees.Fits.central_bound`, `Two.Trees.Fits.side_bound`, `Two.Trees.shell_bound`, `Two.Trees.odd_sound` | TreeBlock, TreeProduct, TreeProduct, TreeShell, TreeRound |
| shells of larger blocks | `Two.Trees.coarse_listed`, `Two.Trees.Fits.mass_le`, `Two.Trees.norm_bound`, `Two.Trees.far_shell` | TreeCoverage, TreeExcess, TreeLarge, TreeLarge |
| soundness | `Two.Trees.verify_safe`, `Two.Trees.selects`, `Two.Trees.selects_high` | TreeCheck, TreeRule, TreeRule |
| Proposition 9.2, .55 ≤ h ≤ .80, no condition on b | `Two.Trees.HighRoot.selects`, `Two.high_upperContacts` | TreeRoot, TreeHigh |
| Proposition 9.2, b ≥ .33, h ≤ .80 | `Two.Trees.Root.selects`, `Two.concentrated_upperContacts` | TreeRoot, TreeEnd |
| Proposition 9.2, both roots | `Two.Trees.high_checked`, `Two.Trees.root_of_parts`, `Two.Trees.root_checked` | TreeHighReplay, TreeRoot, TreeReplay |
| Lemma S for .20 < h < .80 | `Two.Sel.Middle.Grid.middle` applied in `weight_ge_two_div_pi` | SelGridJoin, Final |

## Scope of the tests and rounding

* The tilted test in Lemma 3.1(ii) is general in BlockTilt. The application to pairs in Section 5 uses `Two.Test.Tilt.safe` with radius .70. Flat blocks use `Y.Deficit.tilt` at radius .714. The null-direction test (iii) uses ρ ≤ .70 and .49 in the sufficient condition.
* Section 3.1(b) uses the first four sorted coordinates. `G.joint` rules out both inequalities for `G.Bad w a` with w ≤ .64. In the flat case w = .63662.
* The radii .66 for (2⁵, 1⁴) and .69 for (2⁷, 1⁴) are those of the list `Two.upperContacts`. `Two.FourOdd.wide` gives .70 for both.
* `Two.FourEven.wide` gives .60 for ℓ = 2, 4, and `Two.FourOdd.wide` gives .60 for ℓ = 3. The text has .70 for these, by `Two.FourEven.extra2`, `Two.FourEven.extra4` and `Two.Three.win`.
* For Lemma 6.1, `Two.Sel.correction_band_integrable` adds 4s/3 to the primitive. In Region A, `Two.Sel.fullGain_lower` holds up to b² = .08 and we use it up to b² = .04.
* One two: for eight and ten ones at radius .60 there are older tests with other thresholds (`Two.Lone.test8`, `Two.Lone.test10`), which the text does not mention.
* Region B uses .981 and .37 in the exclusion of mass two. Knot prices round up to millionths. Interpolated prices and potentials are compared in units of 10⁻⁷. Proposition 8.1 requires a nonnegative budget at most the credit.
* The middle range in `Two.Middle` is open. The grid includes .20 and .55, and the high tree includes .55 and .80. `Two.Trees.Root` joins the first tree to `Two.Trees.HighRoot`. Only the former branch can discard a box on its fourth moment.
* For (5.8), `fourth_projection` uses 3.14159 and 3.141593. The interval tests use the lower endpoint for the squared norm bound and the upper endpoint for the projection.
* The counts in Tables 5, 7 and 8 describe the files. `check.py` enumerates the large-block ranges, reads the certificates, checks the boxes and decodes the trees. Lean proves coverage and the inequalities.
* Section 5.4 uses upper sums for the end integrals in (5.19). Section 5.5 uses the ten rational thresholds in `TestRatioRows`.
* The scalar test uses its own five shift tables, which are not in Table 2.
