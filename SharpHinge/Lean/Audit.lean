import Rainbow
import Lean

open Lean
set_option pp.funBinderTypes true
#print Rainbow.pairs
#print Rainbow.mass
#print Rainbow.Graph.Copy
#print Rainbow.Graph.Universal
#print Rainbow.Matches
#print Rainbow.Overlap.Example.V
#print Rainbow.Overlap.Example.A
#print Rainbow.Overlap.Example.B
#print Rainbow.Overlap.Example.X
#print Rainbow.Overlap.Variants.arc
#print Rainbow.Overlap.Variants.G
#print Rainbow.Hinge.Nine.C
#print Rainbow.Hinge.A3.edgesC
#print Rainbow.Hinge.A3.sixthScale
#print Rainbow.Canopy.rate
#print Rainbow.Five.Tri
#print Rainbow.Five.Free
#print Rainbow.Five.Duo
#print Rainbow.Five.Run
#print Rainbow.Five.Frame
#print Rainbow.Five.Hub
#print Rainbow.Five.bridge
#print Rainbow.Five.pad
#print Rainbow.Five.joinH
#print Rainbow.Five.prior
#print Rainbow.Five.due
#print Rainbow.Five.fee
#print Rainbow.Five.host
#print Rainbow.Book.paint
#print Rainbow.Book.Format
#print Rainbow.Book.pairFill
#print Rainbow.Hinge.Seed
#print Rainbow.Hinge.Absent
#print Rainbow.Hinge.Hot
#print Rainbow.Canopy.Deep
#print Rainbow.Hinge.Ready
#print Rainbow.Hinge.rows
#print Rainbow.Hinge.Arm
#print Rainbow.Hinge.Match.Miss
#print Rainbow.Hinge.Match.full
#print Rainbow.Hinge.Match.first
#print Rainbow.Hinge.Match.Target
#print Rainbow.Hinge.Match.Table
#print Rainbow.Hinge.Match.totalCost
#print Rainbow.Hinge.Match.threshold
#print axioms Rainbow.Hinge.A3.alignedSize
#print axioms Rainbow.Hinge.A3.fromBand
#print axioms Rainbow.Hinge.A3.bandWide
#print axioms Rainbow.Hinge.A3.bandCold
#print axioms Rainbow.Hinge.A3.alignedLow
#print axioms Rainbow.Hinge.A3.alignedOne
#print axioms Rainbow.Hinge.A3.rise
#print axioms Rainbow.Hinge.A3.repeated
#print axioms Rainbow.Hinge.A3.rareSum
#print axioms Rainbow.Hinge.A3.combine
#print axioms Rainbow.Hinge.A3.oneBill
#print axioms Rainbow.Hinge.A3.twoBills
#print axioms Rainbow.Hinge.A3.heavy2
#print axioms Rainbow.Hinge.A3.switch2
#print axioms Rainbow.Hinge.A3.misses2
#print axioms Rainbow.Hinge.A3.cross2
#print axioms Rainbow.Hinge.A3.lenLocal
#print axioms Rainbow.Hinge.A3.avoidRare
#print axioms Rainbow.Hinge.A3.oneEnd
#print axioms Rainbow.Hinge.A3.finiteSeven
#print axioms Rainbow.Hinge.A3.forceSeven
#print axioms Rainbow.Hinge.A3.thinHot
#print axioms Rainbow.Hinge.A3.troubleBound
#print axioms Rainbow.Hinge.A3.hotEntry
#print axioms Rainbow.Hinge.A3.volFlip
#print axioms Rainbow.Hinge.A3.volAdd
#print axioms Rainbow.Hinge.A3.volMass
#print axioms Rainbow.Hinge.A3.swapD
#print axioms Rainbow.Hinge.A3.fullInk
#print axioms Rainbow.Hinge.A3.bothInk
#print axioms Rainbow.Hinge.A3.expendBound
#print axioms Rainbow.Hinge.A3.expendTotal
#print axioms Rainbow.Hinge.A3.debtBound
#print axioms Rainbow.Hinge.A3.lockExists
#print axioms Rainbow.Hinge.A3.popSize
#print axioms Rainbow.Hinge.A3.starEntry
#print axioms Rainbow.Hinge.A3.weakDegree
#print axioms Rainbow.Hinge.A3.stuckRow
#print axioms Rainbow.Hinge.A3.stuckCol
#print axioms Rainbow.Hinge.A3.localSplit
#print axioms Rainbow.Hinge.A3.flipOne
#print axioms Rainbow.Hinge.A3.payInk
#print axioms Rainbow.Hinge.A3.account
#print axioms Rainbow.Hinge.A3.sharpCoverage
#print axioms Rainbow.Hinge.A3.armForce
#print axioms Rainbow.Hinge.A3.original
#print axioms Rainbow.Hinge.A3.nineForce
#print axioms Rainbow.Hinge.A3.nineBounds
#print axioms Rainbow.Hinge.A3.blockLight
#print axioms Rainbow.Hinge.A3.collectBlocks
#print axioms Rainbow.Hinge.A3.incBy
#print axioms Rainbow.Hinge.A3.packedSize
#print axioms Rainbow.Hinge.A3.perClass
#print axioms Rainbow.Hinge.A3.hingeRate_pow
#print axioms Rainbow.Hinge.A3.integralSix
#print axioms Rainbow.Hinge.A3.armSix
#print axioms Rainbow.Hinge.A3.forceC
#print axioms Rainbow.Hinge.A3.boundsC
#print axioms Rainbow.Hinge.A3.sixthScale_pow
#print axioms Rainbow.Hinge.A3.integralFive
#print axioms Rainbow.Hinge.A3.makeBand
#print axioms Rainbow.Hinge.A3.finiteSix
#print axioms Rainbow.Hinge.A3.forceSix
#print axioms Rainbow.Hinge.alternate
#print axioms Rainbow.any_budget
#print axioms Rainbow.Hinge.spare_leaf
#print axioms Rainbow.Hinge.coneDraw
#print axioms Rainbow.Hinge.bookDraw
#print axioms Rainbow.Overlap.together
#print axioms Rainbow.Overlap.centre_leaves
#print axioms Rainbow.Overlap.block_inverse
#print axioms Rainbow.Overlap.glued_boundary
#print axioms Rainbow.Overlap.rigid_boundary
#print axioms Rainbow.Overlap.example_linear
#print axioms Rainbow.cubeScale_pow
#print axioms Rainbow.Book.grow
#print axioms Rainbow.Book.every_order
#print axioms Rainbow.Book.parameters
#print axioms Rainbow.Book.all_books
#print axioms Rainbow.Book.simple
#print axioms Rainbow.Book.diamond_graph
#print axioms Rainbow.Book.from_pack
#print axioms Rainbow.Book.to_page
#print axioms Rainbow.Book.page_ring
#print axioms Rainbow.Defect.pair_lower
#print axioms Rainbow.Defect.cycle_bound
#print axioms Rainbow.Defect.pair_gap
#print axioms Rainbow.Defect.Gap.super
#print axioms Rainbow.Defect.Superlinear.excludes
#print axioms Rainbow.Defect.linear_of_two
#print axioms Rainbow.Defect.obstruction
#print axioms Rainbow.Defect.boundary
#print axioms Rainbow.Hinge.Nine.contains
#print axioms Rainbow.Hinge.Nine.bounds
#print axioms Rainbow.Overlap.extend_branches
#print axioms Rainbow.Overlap.bridge_pair
#print axioms Rainbow.Overlap.apex_gap
#print axioms Rainbow.Overlap.bridge_apex
#print axioms Rainbow.Overlap.bridge_boundary
#print axioms Rainbow.scale_large
#print axioms Rainbow.budget_of_divisors
#print axioms Rainbow.eventual_budget
#print axioms Rainbow.square_budget
#print axioms Rainbow.strong_budget
#print axioms Rainbow.Hinge.sufficient_orders
#print axioms Rainbow.Hinge.three_tests
#print axioms Rainbow.Book.mass_eq
#print axioms Rainbow.Book.twice_forward
#print axioms Rainbow.Book.internal
#print axioms Rainbow.Book.total_price
#print axioms Rainbow.Book.price_cap
#print axioms Rainbow.Book.star_price
#print axioms Rainbow.Overlap.no_overlap
#print axioms Rainbow.Overlap.apex_clears
#print axioms Rainbow.Overlap.good_gap
#print axioms Rainbow.Overlap.derives
#print axioms Rainbow.Overlap.start_linear
#print axioms Rainbow.Overlap.get_back
#print axioms Rainbow.Overlap.simple_good
#print axioms Rainbow.Overlap.inverse
#print axioms Rainbow.Overlap.no_clear
#print axioms Rainbow.Overlap.boundary
#print axioms Rainbow.Overlap.clean_boundary
#print axioms Rainbow.Defect.clearing_dominates
#print axioms Rainbow.Defect.clearing
#print axioms Rainbow.Canopy.heavy
#print axioms Rainbow.Canopy.charge
#print axioms Rainbow.Canopy.mass_limit
#print axioms Rainbow.Hinge.Nine.caseC
#print axioms Rainbow.Hinge.Nine.sym
#print axioms Rainbow.Hinge.Nine.loop
#print axioms Rainbow.Hinge.Nine.branches
#print axioms Rainbow.Hinge.Nine.back
#print axioms Rainbow.Hinge.Nine.slots
#print axioms Rainbow.Hinge.Nine.ordered
#print axioms Rainbow.Hinge.Nine.degree
#print axioms Rainbow.Hinge.Nine.obstruction
#print axioms Rainbow.Hinge.Nine.caseD
#print axioms Rainbow.Hinge.Nine.comparison
#print axioms Rainbow.mem_pairs
#print axioms Rainbow.mem_nbr
#print axioms Rainbow.mass_mono
#print axioms Rainbow.Caps.sub
#print axioms Rainbow.mass_sum
#print axioms Rainbow.mass_le
#print axioms Rainbow.mass_bound
#print axioms Rainbow.mass_rows
#print axioms Rainbow.across
#print axioms Rainbow.degree_bound
#print axioms Rainbow.mass_drop
#print axioms Rainbow.remove_loss
#print axioms Rainbow.Hinge.misses
#print axioms Rainbow.Hinge.cross
#print axioms Rainbow.Defect.nested_cuts
#print axioms Rainbow.Defect.deficit_budget
#print axioms Rainbow.Defect.peak_cut
#print axioms Rainbow.Defect.simultaneous_cuts
#print axioms Rainbow.Defect.failed_cuts
#print axioms Rainbow.Defect.deficit_linear
#print axioms Rainbow.Defect.deficit_two
#print axioms Rainbow.charge
#print axioms Rainbow.square_delete
#print axioms Rainbow.forbidden_clean
#print axioms Rainbow.find_red
#print axioms Rainbow.cycle_delete
#print axioms Rainbow.Canopy.descend
#print axioms Rainbow.Canopy.obstruction
#print axioms Rainbow.Canopy.local_bound
#print axioms Rainbow.Canopy.fibres
#print axioms Rainbow.Canopy.banned
#print axioms Rainbow.Canopy.light_cap
#print axioms Rainbow.Canopy.two_views
#print axioms Rainbow.Canopy.one_view
#print axioms Rainbow.Hinge.weaken
#print axioms Rainbow.Hinge.arm_gap
#print axioms Rainbow.Hinge.necessary
#print axioms Rainbow.Hinge.dichotomy
#print axioms Rainbow.Defect.double_view
#print axioms Rainbow.layer_nested
#print axioms Rainbow.layer_sub
#print axioms Rainbow.layer_next
#print axioms Rainbow.place_forest
#print axioms Rainbow.layer_mass
#print axioms Rainbow.layer_supply
#print axioms Rainbow.embed_pseudoforest
#print axioms Rainbow.ring_next
#print axioms Rainbow.Rings.info
#print axioms Rainbow.ForestOver.info
#print axioms Rainbow.ForestOver.mono
#print axioms Rainbow.one_ring
#print axioms Rainbow.Graph.degree_two
#print axioms Rainbow.Graph.find_cycle
#print axioms Rainbow.Graph.Circuit.sub
#print axioms Rainbow.Graph.Circuit.arc
#print axioms Rainbow.Graph.Circuit.two
#print axioms Rainbow.Graph.Circuit.neighbors
#print axioms Rainbow.Graph.Circuit.exhaust
#print axioms Rainbow.Graph.Circuit.avoid
#print axioms Rainbow.Graph.orient_regular
#print axioms Rainbow.Graph.orient
#print axioms Rainbow.Graph.oriented
#print axioms Rainbow.cyclic_copy_ring
#print axioms Rainbow.RingSupply.spare
#print axioms Rainbow.tint_eq
#print axioms Rainbow.place_rings
#print axioms Rainbow.Book.exact_host
#print axioms Rainbow.Book.rename
#print axioms Rainbow.Book.base_host
#print axioms Rainbow.Overlap.Example.sym
#print axioms Rainbow.Overlap.Example.loop
#print axioms Rainbow.Overlap.Example.size
#print axioms Rainbow.Overlap.Example.parts
#print axioms Rainbow.Overlap.Example.triangles
#print axioms Rainbow.Overlap.Example.blocked
#print axioms Rainbow.Overlap.Example.no_apex
#print axioms Rainbow.Overlap.Example.slots
#print axioms Rainbow.Overlap.Example.one_common
#print axioms Rainbow.Overlap.Example.degree
#print axioms Rainbow.Overlap.Example.ordered
#print axioms Rainbow.Overlap.Example.separation
#print axioms Rainbow.square_bound
#print axioms Rainbow.square
#print axioms Rainbow.cycle_bound
#print axioms Rainbow.bound_mono
#print axioms Rainbow.protected_ring
#print axioms Rainbow.force
#print axioms Rainbow.Five.avoid
#print axioms Rainbow.Five.dueSum
#print axioms Rainbow.Five.feeSum
#print axioms Rainbow.Five.payStars
#print axioms Rainbow.Five.allocate
#print axioms Rainbow.Five.bounds
#print axioms Rainbow.FiveCheck.graphC
#print axioms Rainbow.FiveCheck.listed
#print axioms Rainbow.FiveCheck.orderC
#print axioms Rainbow.FiveCheck.checkForce
#print axioms Rainbow.FiveCheck.checkRealize
#print axioms Rainbow.FiveCheck.checkLiteral
#print axioms Rainbow.FiveCheck.checkLeast
#print axioms Rainbow.FiveCheck.checkBounds
#print axioms Rainbow.Five.bridgeSym
#print axioms Rainbow.Five.gridFrame
#print axioms Rainbow.Five.priorSym
#print axioms Rainbow.Five.padTri
#print axioms Rainbow.Five.padFrame
#print axioms Rainbow.Five.fixedHub
#print axioms Rainbow.Five.noHubPage
#print axioms Rainbow.Five.uses
#print axioms Rainbow.Five.clash
#print axioms Rainbow.Five.spine
#print axioms Rainbow.Five.leafHit
#print axioms Rainbow.Five.hostCard
#print axioms Rainbow.Five.make
#print axioms Rainbow.Five.transport
#print axioms Rainbow.Five.discrete
#print axioms Rainbow.Five.bridgeMass
#print axioms Rainbow.Five.flat
#print axioms Rainbow.Five.priorMass
#print axioms Rainbow.Five.dueBill
#print axioms Rainbow.Five.groupBill
#print axioms Rainbow.Five.adjust
#print axioms Rainbow.Five.hostMass
#print axioms Rainbow.Five.Tri.turn
#print axioms Rainbow.Five.Tri.rotate
#print axioms Rainbow.Five.Free.turn
#print axioms Rainbow.Five.Duo.turn
#print axioms Rainbow.Five.Run.turn
#print axioms Rainbow.Five.noMin
#print axioms Rainbow.Five.leftPage
#print axioms Rainbow.Five.noXX
#print axioms Rainbow.Five.noRR
#print axioms Rainbow.Five.matched
#print axioms Rainbow.Five.ordinary
#print axioms Rainbow.Five.scaledPair
#print axioms Rainbow.Five.parameters
#print axioms Rainbow.Five.realizeC
#print axioms Rainbow.Five.leastC
#print axioms Rainbow.Five.boundsC
#print axioms Rainbow.Five.mixedTip
#print axioms Rainbow.Five.tip
#print axioms Rainbow.Five.gate
#print axioms Rainbow.Defect.powerScale_pow
#print axioms Rainbow.Defect.force_pair
#print axioms Rainbow.Defect.force_all
#print axioms Rainbow.Hinge.finite_seed
#print axioms Rainbow.Hinge.force_seed
#print axioms Rainbow.Cone.pattern_of_copy
#print axioms Rainbow.Cone.simultaneous
#print axioms Rainbow.Cone.exclude
#print axioms Rainbow.Cone.threshold
#print axioms Rainbow.Cone.noncone
#print axioms Rainbow.Defect.down
#print axioms Rainbow.Overlap.slot_centre
#print axioms Rainbow.Overlap.glue_slot
#print axioms Rainbow.Overlap.separated_no_clear
#print axioms Rainbow.Overlap.glue_leaves
#print axioms Rainbow.Overlap.noncentre_remains
#print axioms Rainbow.Overlap.glue_obstruction
#print axioms Rainbow.Overlap.glue_count
#print axioms Rainbow.Overlap.glue_dense
#print axioms Rainbow.Graph.copy_iff
#print axioms Rainbow.Graph.universal_iff
#print axioms Rainbow.Graph.threshold
#print axioms Rainbow.Graph.edge_insert
#print axioms Rainbow.Graph.connected_sparse
#print axioms Rainbow.Graph.dense_cycle
#print axioms Rainbow.Graph.unicyclic_threshold
#print axioms Rainbow.Hinge.addStep
#print axioms Rainbow.harmonic
#print axioms Rainbow.Hinge.toHook
#print axioms Rainbow.Hinge.hookStart
#print axioms Rainbow.Hinge.hookDraw
#print axioms Rainbow.Hinge.single
#print axioms Rainbow.Hinge.hot_pairs
#print axioms Rainbow.Hinge.residual
#print axioms Rainbow.Hinge.apartPages
#print axioms Rainbow.Hinge.arm_copy
#print axioms Rainbow.Hinge.jointRate_pow
#print axioms Rainbow.Hinge.integral
#print axioms Rainbow.Graph.copy_of_degrees
#print axioms Rainbow.Graph.linear_lower
#print axioms Rainbow.Hinge.localObstruction
#print axioms Rainbow.Hinge.localViews
#print axioms Rainbow.Hinge.Match.neat
#print axioms Rainbow.Hinge.Match.regularCount
#print axioms Rainbow.Hinge.Match.charge
#print axioms Rainbow.Hinge.Match.hotTable
#print axioms Rainbow.Hinge.Match.coldTable
#print axioms Rainbow.Hinge.Match.rowProduct
#print axioms Rainbow.ExactCheck.checkFinite
#print axioms Rainbow.ExactCheck.checkLower
#print axioms Rainbow.ExactCheck.checkOrder
#print axioms Rainbow.Hinge.Match.climb
#print axioms Rainbow.Hinge.Match.starMatch
#print axioms Rainbow.Hinge.Match.coldCount
#print axioms Rainbow.Hinge.Match.bill
#print axioms Rainbow.Hinge.Match.finite
#print axioms Rainbow.Hinge.Match.layers
#print axioms Rainbow.Hinge.Match.weakFlexible
#print axioms Rainbow.Hinge.Match.entry4
#print axioms Rainbow.Hinge.Match.thinLocal
#print axioms Rainbow.Hinge.Match.integralFour
#print axioms Rainbow.Hinge.Match.forceFive
#print axioms Rainbow.Hinge.Match.armFive
#print axioms Rainbow.Hinge.Match.forceC
#print axioms Rainbow.Hinge.Match.sharpC
#print axioms Rainbow.Hinge.Match.route
#print axioms Rainbow.Hinge.Match.transfer
#print axioms Rainbow.Hinge.Match.denseBox
#print axioms Rainbow.Hinge.Match.column
#print axioms Rainbow.Hinge.Match.acrossRows
#print axioms Rainbow.Hinge.Match.middle
#print axioms Rainbow.Hinge.Match.many
#print axioms Rainbow.Hinge.Match.band
#print axioms Rainbow.Overlap.back_iff
#print axioms Rainbow.Overlap.highest
#print axioms Rainbow.Overlap.maxima_linear
#print axioms Rainbow.Overlap.identify
#print axioms Rainbow.Joint.reserve
#print axioms Rainbow.Nested.allocate
#print axioms Rainbow.Graph.OrderedSplit.split
#print axioms Rainbow.Graph.ordered_of_copy
#print axioms Rainbow.Graph.simultaneous_ordered
#print axioms Rainbow.Graph.ordered_upper
#print axioms Rainbow.Graph.ordered_threshold
#print axioms Rainbow.Book.extend
#print axioms Rainbow.Book.transversal
#print axioms Rainbow.Book.spine_cover
#print axioms Rainbow.Book.crossing
#print axioms Rainbow.Unequal.construct
#print axioms Rainbow.Unequal.transport
#print axioms Rainbow.Book.paint_mass
#print axioms Rainbow.Book.paired
#print axioms Rainbow.Book.pay
#print axioms Rainbow.Book.row_ok
#print axioms Rainbow.Book.collect
#print axioms Rainbow.low
#print axioms Rainbow.core_loss
#print axioms Rainbow.peel
#print axioms Rainbow.Hinge.neDeep
#print axioms Rainbow.Hinge.unique
#print axioms Rainbow.Defect.incoming_sum
#print axioms Rainbow.Defect.focused
#print axioms Rainbow.Defect.many_diverse
#print axioms Rainbow.Canopy.fourth
#print axioms Rainbow.Canopy.fan_distribute
#print axioms Rainbow.Canopy.forcing
#print axioms Rainbow.ChainRate.distribute_two
#print axioms Rainbow.Realization.glue_sym
#print axioms Rainbow.Realization.glue_mass
#print axioms Rainbow.Realization.glue_cycle
#print axioms Rainbow.Realization.on_set
#print axioms Rainbow.realize
#print axioms Rainbow.Rectangle.mem_live
#print axioms Rainbow.Rectangle.total_live
#print axioms Rainbow.Rectangle.debit
#print axioms Rainbow.Rectangle.fill
#print axioms Rainbow.deep_sub
#print axioms Rainbow.deep_loss
#print axioms Rainbow.step_out
#print axioms Rainbow.return_path
#print axioms Rainbow.seed
#print axioms Rainbow.return_forced
#print axioms Rainbow.square_low
#print axioms Rainbow.Overlap.build_back
#print axioms Rainbow.Overlap.pattern_of_copy
#print axioms Rainbow.Overlap.reverse_realization
#print axioms Rainbow.Overlap.Peak.left
#print axioms Rainbow.Overlap.shape
#print axioms Rainbow.Hinge.coverage
#print axioms Rainbow.Hinge.column
#print axioms Rainbow.Unequal.assign
#print axioms Rainbow.Unequal.rows
#print axioms Rainbow.Cone.suffix
#print axioms Rainbow.Cone.saturation
#print axioms Rainbow.Defect.select_views
#print axioms Rainbow.Defect.pair_supply
#print axioms Rainbow.Hinge.reduceDeep
#print axioms Rainbow.Hinge.common
#print axioms Rainbow.Hinge.promote
#print axioms Rainbow.Hinge.reverseView
#print axioms Rainbow.Hinge.shared
#print axioms Rainbow.Hinge.weak_pair
#print axioms Rainbow.Book.Touch.flip
#print axioms Rainbow.Book.no_three
#print axioms Rainbow.Book.paint_sym
#print axioms Rainbow.Book.protected_paint
#print axioms Rainbow.witness
#print axioms Rainbow.square_witness
#print axioms Rainbow.simultaneous
#print axioms Rainbow.Hinge.swap
#print axioms Rainbow.Hinge.shift
#print axioms Rainbow.Hinge.before
#print axioms Rainbow.Hinge.after
#print axioms Rainbow.Hinge.cannot
#print axioms Rainbow.Hinge.low
#print axioms Rainbow.Hinge.high
#print axioms Rainbow.Hinge.thick_swap
#print axioms Rainbow.Hinge.thick_rule
#print axioms Rainbow.Hinge.star_test
#print axioms Rainbow.Hinge.star_linear
#print axioms Rainbow.Book.count_same
#print axioms Rainbow.Book.row_palette
#print axioms Rainbow.Book.few_light
#print axioms Rainbow.Book.small_row
#print axioms Rainbow.Book.mem_sel
#print axioms Rainbow.Book.all_count
#print axioms Rainbow.Book.smaller
#print axioms Rainbow.Book.split_count
#print axioms Rainbow.Book.swap_count
#print axioms Rainbow.Book.times
#print axioms Rainbow.Book.below
#print axioms Rainbow.Book.by_label
#print axioms Rainbow.Book.freq_sum
#print axioms Rainbow.Book.mem_pop
#print axioms Rainbow.Book.pop_bound
#print axioms Rainbow.Book.total_rows
#print axioms Rainbow.Book.both
#print axioms Rainbow.Joint.staircase
#print axioms Rainbow.Sparse.used
#print axioms Rainbow.Sparse.room
#print axioms Rainbow.fresh
#print axioms Rainbow.next_trail
#print axioms Rainbow.Sparse.path
#print axioms Rainbow.collision
#print axioms Rainbow.Sparse.cycle
#print axioms Rainbow.big_star
#print axioms Rainbow.Hinge.start
#print axioms Rainbow.Hinge.echoes
#print axioms Rainbow.Hinge.switch
#print axioms Rainbow.Joint.synchronize
#print axioms Rainbow.Joint.pull_slot
#print axioms Rainbow.Hinge.meet
#print axioms Rainbow.Hinge.away
#print axioms Rainbow.Hinge.path
#print axioms Rainbow.Hinge.two_in_book
#print axioms Rainbow.Hinge.second
#print axioms Rainbow.Hinge.arm_of_stars
#print axioms Rainbow.RingIn.copy
#print axioms Rainbow.family_budget
#print axioms Rainbow.pseudoforest_divisor
#print axioms Rainbow.pseudoforest_lower
#print axioms Rainbow.square_lower
#print axioms Rainbow.cyclic_upper
#print axioms Rainbow.pseudoforest_threshold
#print axioms Rainbow.cycle_threshold
#print axioms Rainbow.square_threshold
#print axioms Rainbow.Book.bright_size
#print axioms Rainbow.Book.cap_many
#print axioms Rainbow.Book.star_fiber
#print axioms Rainbow.Book.short_lists
#print axioms Rainbow.Book.unlisted
#print axioms Rainbow.mem_vert
#print axioms Rainbow.mem_link
#print axioms Rainbow.verts_le
#print axioms Rainbow.links_le
#print axioms Rainbow.Trail.start
#print axioms Rainbow.snoc_old
#print axioms Rainbow.snoc_last
#print axioms Rainbow.add_inj
#print axioms Rainbow.Trail.diff_snoc
#print axioms Rainbow.Trail.step
#print axioms Rainbow.Trail.close
#print axioms Rainbow.verts_snoc
#print axioms Rainbow.links_snoc
#print axioms Rainbow.Trail.clean
#print axioms Rainbow.RingIn.mono
#print axioms Rainbow.Defect.fresh_step
#print axioms Rainbow.Defect.two_embed
#print axioms Rainbow.Unequal.debit
#print axioms Rainbow.Cuts.parameters
#print axioms Rainbow.upper
#print axioms Rainbow.Cuts.refund
#print axioms Rainbow.Cuts.spent
#print axioms Rainbow.Cuts.afford
#print axioms Rainbow.Cuts.splitCut
#print axioms Rainbow.Cuts.star
#print axioms Rainbow.Cuts.pull
#print axioms Rainbow.Cuts.pullMany
#print axioms Rainbow.Cuts.base
#print axioms Rainbow.Cuts.emptyReady
#print axioms Rainbow.Cuts.manyZero
#print axioms Rainbow.Cuts.manyOne
#print axioms Rainbow.Cuts.stepEdges
#print axioms Rainbow.Cuts.twice
#print axioms Rainbow.Cuts.cross
#print axioms Rainbow.Cuts.least
#print axioms Rainbow.Cuts.clusters
#print axioms Rainbow.Cuts.stars
#print axioms Rainbow.Cuts.grow
#print axioms Rainbow.Cuts.mass_le
#print axioms Rainbow.Cuts.total_le
#print axioms Rainbow.Cuts.mass_spend
#print axioms Rainbow.Cuts.stillLarge
#print axioms Rainbow.Cuts.trim
#print axioms Rainbow.Cuts.reserve
#print axioms Rainbow.Cuts.exactOrder
#print axioms Rainbow.Cuts.extend
#print axioms Rainbow.Cuts.save
#print axioms Rainbow.Cuts.progress
#print axioms Rainbow.Cuts.splitSize
#print axioms Rainbow.Overlap.Variants.sym
#print axioms Rainbow.Overlap.Variants.loop
#print axioms Rainbow.Overlap.Variants.data
#print axioms Rainbow.Overlap.Variants.branches
#print axioms Rainbow.Overlap.Variants.back
#print axioms Rainbow.Overlap.Variants.no_slot
#print axioms Rainbow.Overlap.Variants.linear
#print axioms Rainbow.Overlap.Variants.slots
#print axioms Rainbow.Overlap.Variants.ordered
#print axioms Rainbow.Overlap.Variants.unresolved_test
#print axioms Rainbow.Overlap.Variants.remaining
#print Rainbow.Hinge.A3.sharpCoverage
#print Rainbow.Hinge.A3.original
#print Rainbow.Hinge.A3.forceC
#print Rainbow.Five.avoid
#print Rainbow.Five.dueSum
#print Rainbow.Five.feeSum
#print Rainbow.Five.payStars
#print Rainbow.Five.allocate
#print Rainbow.Five.bounds
#print Rainbow.FiveCheck.graphC
#print Rainbow.FiveCheck.listed
#print Rainbow.FiveCheck.orderC
#print Rainbow.FiveCheck.checkForce
#print Rainbow.FiveCheck.checkRealize
#print Rainbow.FiveCheck.checkLiteral
#print Rainbow.FiveCheck.checkLeast
#print Rainbow.FiveCheck.checkBounds
#print Rainbow.Five.bridgeSym
#print Rainbow.Five.gridFrame
#print Rainbow.Five.priorSym
#print Rainbow.Five.padTri
#print Rainbow.Five.padFrame
#print Rainbow.Five.fixedHub
#print Rainbow.Five.noHubPage
#print Rainbow.Five.uses
#print Rainbow.Five.clash
#print Rainbow.Five.spine
#print Rainbow.Five.leafHit
#print Rainbow.Five.hostCard
#print Rainbow.Five.make
#print Rainbow.Five.transport
#print Rainbow.Five.discrete
#print Rainbow.Five.bridgeMass
#print Rainbow.Five.flat
#print Rainbow.Five.priorMass
#print Rainbow.Five.dueBill
#print Rainbow.Five.groupBill
#print Rainbow.Five.adjust
#print Rainbow.Five.hostMass
#print Rainbow.Five.Tri.turn
#print Rainbow.Five.Tri.rotate
#print Rainbow.Five.Free.turn
#print Rainbow.Five.Duo.turn
#print Rainbow.Five.Run.turn
#print Rainbow.Five.noMin
#print Rainbow.Five.leftPage
#print Rainbow.Five.noXX
#print Rainbow.Five.noRR
#print Rainbow.Five.matched
#print Rainbow.Five.ordinary
#print Rainbow.Five.scaledPair
#print Rainbow.Five.parameters
#print Rainbow.Five.realizeC
#print Rainbow.Five.leastC
#print Rainbow.Five.boundsC
#print Rainbow.Five.mixedTip
#print Rainbow.Five.tip
#print Rainbow.Five.gate
#print Rainbow.Hinge.Match.neat
#print Rainbow.Hinge.Match.regularCount
#print Rainbow.Hinge.Match.charge
#print Rainbow.Hinge.Match.hotTable
#print Rainbow.Hinge.Match.coldTable
#print Rainbow.Hinge.Match.rowProduct
#print Rainbow.ExactCheck.checkFinite
#print Rainbow.ExactCheck.checkLower
#print Rainbow.ExactCheck.checkOrder
#print Rainbow.Hinge.Match.climb
#print Rainbow.Hinge.Match.starMatch
#print Rainbow.Hinge.Match.coldCount
#print Rainbow.Hinge.Match.bill
#print Rainbow.Hinge.Match.finite
#print Rainbow.Hinge.Match.layers
#print Rainbow.Hinge.Match.weakFlexible
#print Rainbow.Hinge.Match.entry4
#print Rainbow.Hinge.Match.thinLocal
#print Rainbow.Hinge.Match.integralFour
#print Rainbow.Hinge.Match.forceFive
#print Rainbow.Hinge.Match.armFive
#print Rainbow.Hinge.Match.forceC
#print Rainbow.Hinge.Match.sharpC
#print Rainbow.Hinge.Match.route
#print Rainbow.Hinge.Match.transfer
#print Rainbow.Hinge.Match.denseBox
#print Rainbow.Hinge.Match.column
#print Rainbow.Hinge.Match.acrossRows
#print Rainbow.Hinge.Match.middle
#print Rainbow.Hinge.Match.many
#print Rainbow.Hinge.Match.band

run_cmd do
  let env ← getEnv
  let mut decls : Std.HashSet Name := {}
  for moduleName in env.header.moduleNames, info in env.header.moduleData do
    if (`Rainbow).isPrefixOf moduleName then
      for id in info.constNames do decls := decls.insert id
  if decls.isEmpty then throwError "Empty library"
  let action : CollectAxioms.M Unit := decls.toArray.forM CollectAxioms.collect
  let (_, state) := (action.run env).run {}
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "Unapproved axiom {ax}"
  logInfo m!"PASS transitive axiom audit for {decls.size} declarations, union {state.axioms}"
