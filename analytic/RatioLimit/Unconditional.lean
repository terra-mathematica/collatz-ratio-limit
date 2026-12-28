import RatioLimit.Pathwise
import RatioLimit.Scalar
import RatioLimit.TaoBridge

/-!
Ratio limits for capped Collatz trees, with no external analytical assumptions.

Every statement here uses the actual Haar probability on the 3-adic integers.
The constant cStar is the explicit integral defined in Scalar.lean.
The suffix `_of_inputs` marks the intermediate lemmas prior to specializing
them with the proofs `tao_input` and `wren_mean`.
-/
namespace RL
open Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The two ratio limits. WrenMean asserts only the scalar limit.
TaoInput is a positive estimate for the unrestricted walk. -/
theorem ratio_limit :
    Tendsto (fun y => ∫ z, |y * M y z - cStar * R y z| ∂m3) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y => ∫ z in units3, (y * M y z - cStar * R y z)^2 / R y z ∂m3)
      (𝓝[>] 0) (𝓝 0) :=
  ratio_limit_of_inputs tao_input wren_mean

theorem ratio_limit_L1 :
    Tendsto (L1error cStar) (𝓝[>] 0) (𝓝 0) :=
  ratio_limit_L1_of_inputs tao_input wren_mean

theorem ratio_limit_weighted :
    Tendsto (weightedError cStar) (𝓝[>] 0) (𝓝 0) :=
  ratio_limit_weighted_of_inputs tao_input wren_mean

/-- Two separate limits and the identification of their common density. -/
theorem common_limit :
    ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧
    Tendsto (fun y => ∫ z, |R y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y => ∫ z, |y * M y z - cStar * ρ z| ∂m3) (𝓝[>] 0) (𝓝 0) :=
  common_limit_of_inputs tao_input wren_mean

theorem positive_density :
    ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧ (∀ᵐ z ∂m3.restrict units3, 0 < ρ z) ∧
    Tendsto (fun y => ∫ z, |R y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0) :=
  positive_density_of_inputs tao_input

theorem weighted_moments (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun y => ∫ z in units3, moment cStar p y z ∂m3) (𝓝[>] 0) (𝓝 0) :=
  weighted_moments_of_inputs tao_input wren_mean p hp

theorem quotient_limit (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun y => ∫ z in units3, |y * M y z / R y z - cStar|^p ∂m3)
      (𝓝[>] 0) (𝓝 0) :=
  quotient_limit_of_inputs tao_input wren_mean p hp

/-- Self-contained existential formulation on Haar space and its units. -/
theorem almost_sure :
    ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧
      (∀ᵐ z ∂m3, Tendsto (fun y => y * M y z) (𝓝[>]0) (𝓝 (cStar * ρ z)) ∧
        Tendsto (fun y => R y z) (𝓝[>]0) (𝓝 (ρ z))) ∧
      (∀ᵐ z ∂m3.restrict units3, 0 < ρ z ∧
        Tendsto (fun y => y * M y z / R y z) (𝓝[>]0) (𝓝 cStar) ∧
        Asymptotics.IsEquivalent (𝓝[>]0) (fun y => M y z) (fun y => cStar * ρ z / y)) :=
  almost_sure_of_inputs tao_input wren_mean

theorem ae_limits {ρ : ℤ_[3] → ℝ} (hr : SyracuseDensity ρ) :
    ∀ᵐ z ∂m3, Tendsto (fun y => Φ y z) (𝓝[>]0) (𝓝 (cStar * ρ z)) ∧
      Tendsto (fun y => R y z) (𝓝[>]0) (𝓝 (ρ z)) :=
  ae_limits_of_inputs tao_input wren_mean hr

theorem ae_quotient :
    ∀ᵐ z ∂m3.restrict units3, Tendsto (fun y => Φ y z / R y z) (𝓝[>]0) (𝓝 cStar) :=
  ae_quotient_of_inputs tao_input wren_mean

/-- Almost every unit has the same growth factor at any fixed relative
change of scale, even if the change tends to its limit along the tree. -/
theorem changing_scale :
    ∀ᵐ z ∂m3.restrict units3, ∀ (u : ℝ → ℝ) (l : ℝ), 0 < l →
      Tendsto u (𝓝[>]0) (𝓝 l) →
      Tendsto (fun y => M (u y * y) z / M y z) (𝓝[>]0) (𝓝 (1/l)) :=
  changing_scale_of_inputs tao_input wren_mean

theorem fast_scales {ρ : ℤ_[3] → ℝ} (hr : SyracuseDensity ρ)
    (u : ℕ → ℝ) (hu : ∀ n : ℕ, 0 < u n ∧ u n ≤ (1/256:ℝ)^n) :
    ∀ᵐ z ∂m3, Tendsto (fun n => Φ (u n) z) atTop (𝓝 (cStar * ρ z)) ∧
      Tendsto (fun n => R (u n) z) atTop (𝓝 (ρ z)) :=
  fast_scales_of_inputs tao_input wren_mean hr u hu

theorem full_dom :
    ∃ g : ℤ_[3] → ℝ, Integrable g m3 ∧ ∀ᵐ z ∂m3, ∀ y : ℝ, 0 < y → y ≤ 1 →
      |Φ y z| + |R y z| ≤ g z :=
  full_dom_of_inputs tao_input wren_mean

/-- Strong maximal convergence of both densities, including existence
and integrability of the supremum. -/
theorem maximal_densities :
    ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → Integrable (leftSup (deviation cStar ρ) δ) m3) ∧
      Tendsto (fun δ => ∫ z, leftSup (deviation cStar ρ) δ z ∂m3) (𝓝[>]0) (𝓝 0) :=
  maximal_densities_of_inputs tao_input wren_mean

/-- Uniform-in-scale version of the original absolute error. -/
theorem maximal_absolute :
    let F := fun y z => |Φ y z - cStar * R y z|
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → Integrable (leftSup F δ) m3) ∧
    Tendsto (fun δ => ∫ z, leftSup F δ z ∂m3) (𝓝[>]0) (𝓝 0) :=
  maximal_absolute_of_inputs tao_input wren_mean

/-- Ordinary and weighted powers of the quotient error, maximized
over all positive real scales up to δ, then integrated on the units. -/
theorem maximal_ratios (p : ℝ) (hp : 1 ≤ p) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      IntegrableOn (leftSup (qError cStar p) δ) units3 m3 ∧
      IntegrableOn (leftSup (moment cStar p) δ) units3 m3) ∧
    Tendsto (fun δ => ∫ z in units3, leftSup (qError cStar p) δ z ∂m3) (𝓝[>]0) (𝓝 0) ∧
    Tendsto (fun δ => ∫ z in units3, leftSup (moment cStar p) δ z ∂m3) (𝓝[>]0) (𝓝 0) :=
  maximal_ratios_of_inputs tao_input wren_mean p hp


/-- Both integrals in the statement are genuine integrals at every scale
up to the cap, and division takes place on a set of full measure in the units. -/
theorem ratio_integrable {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    Integrable (fun z => |y * M y z - cStar * R y z|) m3 ∧
    IntegrableOn (fun z => (y * M y z - cStar * R y z)^2 / R y z) units3 m3 ∧
    (∀ᵐ z ∂m3.restrict units3, 0 < R y z) :=
  ⟨((phi_integrable hy).sub ((front_integrable hy).const_mul cStar)).abs,
    (weighted_control hy hu cStar_pos.le).1, (actual_bounds hy hu).mono fun _ hz => hz.1⟩

/-- An existential statement with the two convergences in the same conclusion. -/
theorem ratio_limit_exists :
    ∃ c : ℝ, 3 ≤ c ∧ c ≤ 6 ∧
      Tendsto (fun y => ∫ z, |y * M y z - c * R y z| ∂m3) (𝓝[>]0) (𝓝 0) ∧
      Tendsto (fun y => ∫ z in units3, (y * M y z - c * R y z)^2 / R y z ∂m3)
        (𝓝[>]0) (𝓝 0) :=
  ⟨cStar,cStar_bounds.1,cStar_bounds.2,ratio_limit⟩

/-- The first limit already determines the constant uniquely. -/
theorem ratio_constant_unique {c : ℝ}
    (h : Tendsto (fun y => ∫ z, |y * M y z - c * R y z| ∂m3) (𝓝[>]0) (𝓝 0)) :
    c = cStar := by
  have ht : Tendsto (fun y => meanΦ y - c) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    change 0 < y at hy
    have he : meanΦ y - c = ∫ z, Φ y z - c * R y z ∂m3 := by
      rw [integral_sub (phi_integrable hy) ((front_integrable hy).const_mul c),
        integral_const_mul, front_integral hy, mul_one]
      rfl
    rw [he]
    simpa only [Real.norm_eq_abs, Φ] using
      (norm_integral_le_integral_norm (μ := m3) (fun z => Φ y z - c * R y z))
  have hl : Tendsto meanΦ (𝓝[>] (0:ℝ)) (𝓝 cStar) := mean_limit
  exact (sub_eq_zero.mp (tendsto_nhds_unique (hl.sub_const c) ht)).symm

end
end RL
