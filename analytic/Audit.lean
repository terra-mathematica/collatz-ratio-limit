import RatioLimit

-- Public endpoints and the constant. The following two analytical
-- facts are proved inside this package.
#print RL.cStar
#print RL.meanΦ
#check RL.ratio_limit_exists
#check RL.ratio_integrable
#check RL.ratio_constant_unique
#check RL.mean_limit
#check RL.cStar_bounds
#check RL.tao_input
#check RL.wren_mean
#check RL.meanΦ_rec_full
#check RL.scalar_converges
#check TaoCollatz.renewal_white_encounters

#print RL.TaoInput
#print RL.TaoMarks
#print RL.whitePair
#print RL.taoRate
#print RL.WrenMean
#print RL.Φ
#print RL.M
#print RL.R
#print RL.exit
#print RL.units3
#print RL.SyracuseDensity
#check RL.ratio_limit
#check RL.common_limit
#check RL.positive_density
#check RL.quotient_limit
#check RL.weighted_moments
#check RL.actual_bounds
#check RL.uniform_pruning_limit

-- The common, full-measure assertion and the maximal bounds.
#check RL.almost_sure
#check RL.changing_scale
#check RL.ae_scale_summable
#check RL.simultaneous_bounds
#check RL.ae_scale_bounds
#check RL.levelCost_moment
#check RL.fast_scales
#print RL.leftSup
#print RL.deviation
#print RL.qError
#print RL.moment
#check RL.full_dom
#check RL.maximal_densities
#check RL.maximal_absolute
#check RL.maximal_ratios

#print axioms RL.ratio_limit
#print axioms RL.ratio_limit_L1
#print axioms RL.ratio_limit_weighted
#print axioms RL.weighted_moments
#print axioms RL.quotient_limit
#print axioms RL.positive_density
#print axioms RL.common_limit
#print axioms RL.syracuse_unique
#print axioms RL.actual_bounds
#print axioms RL.weighted_control
#print axioms RL.moment_estimate
#print axioms RL.quotient_estimate
#print axioms RL.uniform_pruning_limit
#print axioms RL.projection_identity
#print axioms RL.volume_density
#print axioms RL.phi_integrable
#print axioms RL.front_integrable
#print axioms RL.front_integral
#print axioms RL.exit_sum
#print axioms RL.taoBound_of_marks
#print axioms RL.wren_bound
#print axioms RL.almost_sure
#print axioms RL.ae_limits
#print axioms RL.ae_quotient
#print axioms RL.changing_scale
#print axioms RL.simultaneous_bounds
#print axioms RL.mean_bounds
#print axioms RL.ae_scale_summable
#print axioms RL.ae_counted
#print axioms RL.ae_scale_bounds
#print axioms RL.ae_scale_continuous
#print axioms RL.ae_scale_constant
#print axioms RL.project_ae
#print axioms RL.levelCost_moment
#print axioms RL.projected_signed
#print axioms RL.projected_front
#print axioms RL.fast_scales
#print axioms RL.grid_interpolate
#print axioms RL.full_dom
#print axioms RL.maximal_densities
#print axioms RL.maximal_absolute
#print axioms RL.maximal_ratios
#print axioms RL.ratio_limit_exists
#print axioms RL.ratio_integrable
#print axioms RL.ratio_constant_unique
#print axioms RL.near_one
#print axioms RL.meanΦ_mono
#print axioms RL.meanΦ_rec_full
#print axioms RL.meanΦ_shift_bound
#print axioms RL.scalar_converges
#print axioms RL.mean_identity
#print axioms RL.wren_mean
#print axioms RL.mean_limit
#print axioms RL.cStar_pos
#print axioms RL.cStar_bounds
#print axioms RL.tao_input
#print axioms TaoCollatz.renewal_white_encounters
#print axioms TaoCollatz.fCond_three_norm
#print axioms TaoCollatz.white_cos_bound

-- The finite-word formula and the bound on its truncation error.
#print RL.walkFactor
#print RL.walkPrefixMin
#print RL.walkMean
#check RL.walkMean_limit
#print axioms RL.walkMean_limit
#check RL.walk_paths
#print axioms RL.walk_paths
#check RL.walk_constant
#print axioms RL.walk_constant
#check RL.walkMean_rate
#print axioms RL.walkMean_rate
#check RL.walkMean_error
#print axioms RL.walkMean_error
#check RL.walk_constant_error
#print axioms RL.walk_constant_error
