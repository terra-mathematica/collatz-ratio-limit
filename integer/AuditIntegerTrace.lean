import MaximalRecords
import SingleTree
import OrbitAudit
import PositiveGapAudit
import OctaveLimit
import Shallow
import RecordCount
import CurrentFlux
import IntegerRoots
import MixPowers
import PairForest
import SourceLimit
import ClockWord
import GapBalance
import LapTransfer
import PositiveBlock
import PositiveLift
import RootSieve
import SignedTree
import GapResponse
import PositiveTail
import GapTrace
import GapTight
import GapOrbit
import FloorBase
import GapLocalization
import FloorMeasure
import GapOctaves
import FloorBound
import GapDelete
import TraceVariation
import GapHistogram
import GapResidues
import MixHigh
import GapPeriod
import MixDigit
import FloorProgress
import GapIntervals
import FloorUniform
import GapProgression
import FloorHaar
import GapProject
import GapPower
import MixJoint
import GapRare
import MixLaw
import GapCap
import GapTransport
import GapTest
import GapChoice
import GapConclusion
import GapAudit
import IntegerTrace
import UniformOrbit
import UniformTransfer
import UniformRoot
import UniformSmall
import UniformPacking
import UniformInsert
import UniformRecords
import UniformSieve
import UniformError
import RestrictedBound
import AuditUniform
import UniformSparse

#print axioms IntegerRoots.budget
#print axioms IntegerRoots.volume_at_nat
#print axioms IntegerRoots.exit_at_nat
#print axioms IntegerRoots.comparison
#print axioms IntegerRoots.ceiling_exact
#print axioms IntegerRoots.ceiling_bound
#print axioms IntegerRoots.exit_bound
#print axioms IntegerRoots.reassemble
#print axioms IntegerRoots.integer_quotient_of_first_visits
#print axioms IntegerRoots.signed_identity
#print axioms IntegerRoots.source_error_limit
#print axioms IntegerRoots.source_count_limit
#print axioms PairForest.pair_cut
#print axioms PairForest.retained_bound
#print axioms IntegerRoots.depth
#print axioms IntegerRoots.count_source
#print axioms IntegerRoots.half_front
#print axioms PairForest.pair_identity
#print axioms PairForest.pair_count
#print axioms PairForest.no_repeated_key
#print axioms PairForest.rank_bound
#print axioms PairForest.Tree.retained_iff
#print axioms IntegerRoots.Gap.finite_words
#print axioms IntegerRoots.Gap.score_one
#print axioms IntegerRoots.Gap.exit_balance
#print axioms IntegerRoots.Gap.mean_run
#print axioms IntegerRoots.Gap.count_balance
#print axioms IntegerRoots.Gap.noise_limit
#print axioms IntegerRoots.Gap.noise_bound
#print axioms IntegerRoots.Gap.noise_centered
#print axioms IntegerRoots.Gap.signed_error
#print axioms IntegerRoots.Gap.digit_balance
#print axioms IntegerRoots.Gap.early_exit_limit
#print axioms IntegerRoots.Gap.early_error_limit
#print axioms IntegerRoots.Gap.response_bound
#print axioms IntegerRoots.Gap.fixed_digit_estimate
#print axioms IntegerRoots.Gap.fixed_error_estimate
#print axioms IntegerRoots.Gap.joint_limits
#print axioms IntegerRoots.Gap.ratio_of_tight
#print axioms IntegerRoots.Gap.value_step
#print axioms IntegerRoots.Gap.value_odd
#print axioms IntegerRoots.Gap.label_value
#print axioms IntegerRoots.Gap.word_unique
#print axioms IntegerRoots.Gap.reaches
#print axioms IntegerRoots.Gap.potential_step
#print axioms IntegerRoots.Gap.visit_total
#print axioms IntegerRoots.Gap.remainder_zero
#print axioms IntegerRoots.Gap.low_bound
#print axioms IntegerRoots.Gap.split_labels
#print axioms IntegerRoots.Gap.tight_of_localized
#print axioms IntegerRoots.Gap.limits_of_localized
#print axioms IntegerRoots.Gap.ratio_of_localized
#print axioms IntegerRoots.Gap.variation_fiber
#print axioms IntegerRoots.Gap.mem_block
#print axioms IntegerRoots.Gap.octave_sum
#print axioms IntegerRoots.Gap.localized_of_octaves
#print axioms IntegerRoots.Gap.octaves_of_square
#print axioms IntegerRoots.Gap.limits_of_octaves
#print axioms IntegerRoots.Gap.ratio_of_octaves
#print axioms IntegerRoots.Gap.Mix.hist_recover
#print axioms IntegerRoots.Gap.Mix.delete_many
#print axioms IntegerRoots.Gap.Mix.window_transfer
#print axioms IntegerRoots.Gap.Mix.trit_test
#print axioms IntegerRoots.Gap.Mix.hist_box
#print axioms IntegerRoots.Gap.Mix.window_box
#print axioms IntegerRoots.Gap.Mix.decode_affine
#print axioms IntegerRoots.Gap.Mix.decode_offset
#print axioms IntegerRoots.Gap.Mix.affine_forces
#print axioms IntegerRoots.Gap.Mix.decode_unique
#print axioms IntegerRoots.Gap.Mix.decode_exists
#print axioms IntegerRoots.Gap.Mix.period_progression
#print axioms IntegerRoots.Gap.Mix.image_lt_twice
#print axioms IntegerRoots.Gap.Mix.period_law
#print axioms IntegerRoots.Gap.Mix.period_bound
#print axioms IntegerRoots.Gap.Mix.oddCount_card
#print axioms IntegerRoots.Gap.Mix.full_period
#print axioms IntegerRoots.Gap.Mix.binom_low
#print axioms IntegerRoots.Gap.Mix.totalBudget_bound
#print axioms IntegerRoots.Gap.Mix.aligned
#print axioms IntegerRoots.Gap.Mix.interval_transfer
#print axioms IntegerRoots.Gap.Mix.extend_centered
#print axioms IntegerRoots.Gap.Mix.progression
#print axioms IntegerRoots.Gap.Mix.prefix_erasure
#print axioms IntegerRoots.Gap.Mix.moved_step
#print axioms IntegerRoots.Gap.Mix.defect_many
#print axioms IntegerRoots.Gap.Mix.cost_many
#print axioms IntegerRoots.Gap.Mix.many_power
#print axioms IntegerRoots.Gap.Mix.budget_power
#print axioms IntegerRoots.Gap.Mix.interval_power
#print axioms IntegerRoots.Gap.Mix.prefix_power
#print axioms IntegerRoots.Gap.Mix.octave_moment
#print axioms IntegerRoots.Gap.Mix.rare_gain
#print axioms IntegerRoots.Gap.Mix.rare_crossing
#print axioms IntegerRoots.Gap.Mix.rare_hit
#print axioms IntegerRoots.Gap.Mix.rare
#print axioms IntegerRoots.Gap.Mix.cap_exact
#print axioms IntegerRoots.Gap.Mix.word_realized
#print axioms IntegerRoots.Gap.Mix.word_within
#print axioms IntegerRoots.Gap.Mix.key_within
#print axioms IntegerRoots.Gap.Mix.transport
#print axioms IntegerRoots.Gap.Mix.charge_eq
#print axioms IntegerRoots.Gap.Mix.charge_bound
#print axioms IntegerRoots.Gap.Mix.replace_test
#print axioms IntegerRoots.Gap.Mix.marked_bound_of_prefix
#print axioms IntegerRoots.Gap.Mix.marked_square
#print axioms IntegerRoots.Gap.Mix.octave_square
#print axioms IntegerRoots.Gap.octaves_unconditional
#print axioms IntegerRoots.Gap.limits_unconditional
#print axioms IntegerRoots.Gap.error_unconditional
#print axioms IntegerRoots.Gap.Mix.high_power
#print axioms IntegerRoots.Gap.Mix.digit_power
#print axioms IntegerRoots.Gap.Mix.digit_window
#print axioms IntegerRoots.Gap.Mix.syracuse_power
#print axioms IntegerRoots.Gap.Mix.joint_power
#print axioms IntegerRoots.Gap.Mix.joint_formula
#print axioms IntegerRoots.Gap.Mix.rstation_five
#print axioms PositiveBlock.mass
#print axioms PositiveBlock.chain_bounds
#print axioms PositiveBlock.chain_weight
#print axioms PositiveBlock.chain_size
#print axioms PositiveBlock.reach
#print axioms PositiveBlock.summable_error
#print axioms IntegerRoots.Gap.Floor.act_le
#print axioms IntegerRoots.Gap.Floor.act_mass
#print axioms IntegerRoots.Gap.Floor.act_bound
#print axioms IntegerRoots.Gap.Floor.fixed_cylinder
#print axioms IntegerRoots.Gap.Floor.uniform_digit_floor
#print axioms IntegerRoots.Gap.Floor.digit_density_floor
#print axioms IntegerRoots.Gap.trace_variation_of_tight
#print axioms IntegerRoots.Gap.trace_variation_of_octaves
#print axioms CurrentFlux.harmonic_cut
#print axioms CurrentFlux.count_transfer
#print axioms CurrentFlux.boundary_transfer
#print axioms ClockWord.endpoints
#print axioms ClockWord.realizes_iff
#print axioms ClockWord.unique_start
#print axioms ClockWord.unique_end_word
#print axioms ClockWord.one_in_octave
#print axioms IntegerRoots.integer_limits
#print axioms IntegerRoots.integer_trace_floor
#print axioms IntegerRoots.integer_trace_pos
#print axioms IntegerRoots.integer_nonunit
#print axioms IntegerRoots.integer_trace_variation
#print axioms IntegerRoots.integer_ratio_limit
#print axioms IntegerRoots.integer_equivalent
#print axioms IntegerRoots.integer_changing_scale
#print axioms IntegerRoots.ratio_at_one
#print axioms IntegerRoots.Gap.Uniform.return_lt
#print axioms IntegerRoots.Gap.Uniform.once
#print axioms IntegerRoots.Gap.Uniform.single_one
#print axioms IntegerRoots.Gap.Uniform.single_off_cycle
#print axioms IntegerRoots.Gap.Uniform.factor_le
#print axioms IntegerRoots.Gap.Uniform.charge_single
#print axioms IntegerRoots.Gap.Uniform.marked_uniform
#print axioms IntegerRoots.Gap.Uniform.marked_square_uniform
#print axioms IntegerRoots.Gap.Uniform.octave_uniform
#print axioms IntegerRoots.Gap.Uniform.high_uniform
#print axioms IntegerRoots.Gap.Uniform.observable_bound
#print axioms IntegerRoots.Gap.Uniform.bounded_source
#print axioms IntegerRoots.Gap.Uniform.bounded_source_one
#print axioms IntegerRoots.Gap.Uniform.bounded_visitor
#print axioms IntegerRoots.Gap.Uniform.finite_bound
#print axioms IntegerRoots.Gap.Uniform.no_large_roots
#print axioms IntegerRoots.Gap.Uniform.tiny_of_bounded
#print axioms IntegerRoots.Gap.Uniform.exit_tiny_of_bounded
#print axioms IntegerRoots.Gap.Uniform.output_upper
#print axioms IntegerRoots.Gap.Uniform.light
#print axioms IntegerRoots.Gap.Uniform.heavy
#print axioms IntegerRoots.Gap.Uniform.square_weight
#print axioms IntegerRoots.Gap.Uniform.pack_octave
#print axioms IntegerRoots.Gap.Uniform.reciprocal_pack
#print axioms IntegerRoots.Gap.Uniform.reciprocal_orbit
#print axioms IntegerRoots.Gap.Uniform.discount_lower
#print axioms IntegerRoots.Gap.Uniform.factor_lower_sum
#print axioms IntegerRoots.Gap.Uniform.factor_lower
#print axioms IntegerRoots.Gap.Uniform.orbit_identity
#print axioms IntegerRoots.Gap.Uniform.insert_count
#print axioms IntegerRoots.Gap.Uniform.escapes_next
#print axioms IntegerRoots.Gap.Uniform.escape_unit
#print axioms IntegerRoots.Gap.Uniform.injective_of_escapes
#print axioms IntegerRoots.Gap.Uniform.arbitrarily_high_gain
#print axioms IntegerRoots.Gap.Uniform.gain_record
#print axioms IntegerRoots.Gap.Uniform.integer_floor
#print axioms IntegerRoots.Gap.Uniform.frequent_positive
#print axioms IntegerRoots.Gap.Uniform.bounded_iff
#print axioms IntegerRoots.Gap.Uniform.count_runs
#print axioms IntegerRoots.Gap.Uniform.cube_time
#print axioms IntegerRoots.Gap.Uniform.long_time
#print axioms IntegerRoots.Gap.Uniform.within_tail
#print axioms IntegerRoots.Gap.Uniform.large_implies_watch
#print axioms IntegerRoots.Gap.Uniform.tiny_of_watch
#print axioms IntegerRoots.Gap.Uniform.tiny_of_watch_exit
#print axioms IntegerRoots.Gap.Uniform.low_terms
#print axioms IntegerRoots.Gap.Uniform.uniform_error
#print axioms IntegerRoots.Gap.Uniform.ceiling_error
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_count
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_exit
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_pair
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_watch
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_watch_exit
#print axioms IntegerRoots.Gap.Uniform.large_ratio
#print axioms IntegerRoots.Gap.Uniform.escape_witness
#print axioms IntegerRoots.Gap.Uniform.watch_sparse
#print axioms IntegerRoots.Gap.Uniform.record_iff
#print axioms IntegerRoots.Gap.Uniform.record_time
#print axioms IntegerRoots.Gap.Uniform.count_starts
#print axioms IntegerRoots.Gap.Uniform.ceiling_linear
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_starts
#print axioms IntegerRoots.Gap.Uniform.candidate_iff
#print axioms IntegerRoots.Gap.Uniform.finite_test
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_candidate
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_integer_counts
#print axioms IntegerRoots.Gap.Uniform.flat_certificate
#print axioms IntegerRoots.Gap.Uniform.tilt_certificate
#print axioms IntegerRoots.Gap.Uniform.hitsBy_card
#print axioms IntegerRoots.Gap.Uniform.mem_hitsBy
#print axioms IntegerRoots.Gap.Uniform.record_hits_bound
#print axioms IntegerRoots.Gap.Uniform.off_candidate
#print axioms IntegerRoots.Gap.Uniform.off_watch
#print axioms IntegerRoots.Gap.Uniform.candidate3_subset
#print axioms IntegerRoots.Gap.Uniform.candidate3_sparse
#print axioms IntegerRoots.Gap.Uniform.off_candidate3
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_candidate3
#print axioms IntegerRoots.Gap.Uniform.escape_unit_later
#print axioms IntegerRoots.Gap.Uniform.record_interval
#print axioms IntegerRoots.Gap.Uniform.record_mass
#print axioms IntegerRoots.Gap.Uniform.escaped_interval
#print axioms IntegerRoots.Gap.Uniform.orbit_octaves
#print axioms IntegerRoots.Gap.Uniform.escape_octaves
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_octaves
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_octaves_candidate3
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_integer_octaves

#print axioms IntegerRoots.Gap.Uniform.mem_starts_record
#print axioms IntegerRoots.Gap.Uniform.starts_self
#print axioms IntegerRoots.Gap.Uniform.starts_nested
#print axioms IntegerRoots.Gap.Uniform.starts_meet
#print axioms IntegerRoots.Gap.Uniform.maxRoots_range
#print axioms IntegerRoots.Gap.Uniform.maxRoots_disjoint
#print axioms IntegerRoots.Gap.Uniform.maxRoots_cover
#print axioms IntegerRoots.Gap.Uniform.maximal_packing
#print axioms IntegerRoots.Gap.Uniform.escape_maximal
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_maximal
#print axioms IntegerRoots.Gap.Uniform.deep_subset_max
#print axioms IntegerRoots.Gap.Uniform.pairCount_small
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_pair_dips_on
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_maximal_pairs
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_deep_pairs
#print axioms IntegerRoots.Gap.Uniform.mem_commonPairs
#print axioms IntegerRoots.Gap.Uniform.commonPairs_maximal
#print axioms IntegerRoots.Gap.Uniform.commonPairs_card
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_commonPairs
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_pair_limit_on
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_commonPairs_limit
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_deep_pairs_limit
#print axioms IntegerRoots.Gap.Uniform.pick_interval
#print axioms IntegerRoots.Gap.Uniform.eligible_from
#print axioms IntegerRoots.Gap.Uniform.pick_exists
#print axioms IntegerRoots.Gap.Uniform.pick_le
#print axioms IntegerRoots.Gap.Uniform.pick_spec
#print axioms IntegerRoots.Gap.Uniform.eligible_eventually
#print axioms IntegerRoots.Gap.Uniform.eligible_escapes
#print axioms IntegerRoots.Gap.Uniform.pick_stabilizes
#print axioms IntegerRoots.Gap.Uniform.all_record_mass
#print axioms IntegerRoots.Gap.Uniform.escape_selected
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_pick
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_pick_integer
#print axioms IntegerRoots.OrbitAudit.skip
#print axioms IntegerRoots.OrbitAudit.shortcut_subsequence
#print axioms IntegerRoots.OrbitAudit.ordinary_covered
#print axioms IntegerRoots.OrbitAudit.same_boundedness
#print axioms IntegerRoots.OrbitAudit.p_eq
#print axioms IntegerRoots.OrbitAudit.visits_iff
#print axioms IntegerRoots.OrbitAudit.literal_count
#print axioms IntegerRoots.OrbitAudit.ordinary_iff_mass
#print axioms IntegerRoots.OrbitAudit.ordinary_iff_exit
#print axioms IntegerRoots.OrbitAudit.ordinary_iff_one_tree
#print axioms IntegerRoots.OrbitAudit.ordinary_iff_pairs
#print axioms IntegerRoots.PositiveGapAudit.encoded
#print axioms IntegerRoots.PositiveGapAudit.encoded_length
#print axioms IntegerRoots.PositiveGapAudit.encoded_gaps
#print axioms IntegerRoots.PositiveGapAudit.encoded_prob
#print axioms IntegerRoots.PositiveGapAudit.encoded_X
#print axioms IntegerRoots.PositiveGapAudit.encoded_legal
#print axioms IntegerRoots.PositiveGapAudit.encoded_height
#print axioms IntegerRoots.PositiveGapAudit.H_append
#print axioms IntegerRoots.PositiveGapAudit.encoded_append
#print axioms IntegerRoots.PositiveGapAudit.encoded_accepted
#print axioms IntegerRoots.PositiveGapAudit.encoded_exit
#print axioms IntegerRoots.PositiveGapAudit.digit_hasSum
#print axioms IntegerRoots.PositiveGapAudit.exit_hasSum
#print axioms IntegerRoots.PositiveGapAudit.count_hasSum
