import RatioLimit.Weighted
import RatioLimit.Common

namespace RL
open Filter MeasureTheory
open scoped Topology
noncomputable section

/-- Two separate limits and the identification of their common density. -/
theorem common_limit_of_inputs {c : ℝ} (ht : TaoInput) (hw : WrenMean c) :
    ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧
    Tendsto (fun y => ∫ z, |R y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y => ∫ z, |y * M y z - c * ρ z| ∂m3) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ,hρ,hl⟩ := front_L1 ht
  refine ⟨ρ,hρ,hl,?_⟩
  have hh := (ratio_limit_L1_of_inputs ht hw).add (hl.const_mul |c|)
  rw [mul_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h : 0 < y := hy
  have h1 : Integrable (fun z => |Φ y z - c * R y z|) m3 := ((phi_integrable h).sub ((front_integrable h).const_mul c)).abs
  have h2 : Integrable (fun z => |c| * |R y z - ρ z|) m3 := ((front_integrable h).sub hρ.1).abs.const_mul |c|
  unfold L1error
  rw [← integral_const_mul, ← integral_add h1 h2]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (h1.add h2)
  refine Eventually.of_forall fun z => ?_
  change |Φ y z - c * ρ z| ≤ |Φ y z - c * R y z| + |c| * |R y z - ρ z|
  rw [← abs_mul,mul_sub]
  exact abs_sub_le _ _ _

def moment (c p y : ℝ) (z : ℤ_[3]) :=
  |Φ y z - c * R y z|^p / (R y z)^(p-1)

theorem moment_estimate {p y : ℝ} (c : ℝ) (hp : 1 ≤ p) (hy : 0 < y) (hu : y ≤ 1) :
    IntegrableOn (moment c p y) units3 m3 ∧
    0 ≤ (∫ z in units3, moment c p y z ∂m3) ∧
    (∫ z in units3, moment c p y z ∂m3) ≤ (40+|c|)^(p-1) * L1error c y := by
  let k := (40+|c|)^(p-1)
  have he := ((phi_integrable hy).sub ((front_integrable hy).const_mul c)).abs
  have hb := (he.const_mul k).integrableOn (s := units3)
  have hn : 0 ≤ᵐ[m3.restrict units3] moment c p y :=
    (actual_bounds hy hu).mono fun _ hz => div_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hz.1.le _)
  have ht : moment c p y ≤ᵐ[m3.restrict units3] fun z => k * |Φ y z - c * R y z| :=
    (actual_tree hy hu).mono fun _ hz => unitTree_weight_rpow hz hp
  have hi : IntegrableOn (moment c p y) units3 m3 := by
    refine hb.mono' ?_ ?_
    · exact (((he.integrableOn (s := units3)).aemeasurable.pow_const p).div
        (((front_integrable hy).integrableOn (s := units3)).aemeasurable.pow_const (p-1))).aestronglyMeasurable
    · filter_upwards [hn,ht] with z h1 h2
      rw [Real.norm_eq_abs,abs_of_nonneg h1]
      exact h2
  refine ⟨hi,integral_nonneg_of_ae hn,(integral_mono_ae hi hb ht).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral he
    (Eventually.of_forall fun _ => abs_nonneg _)) (by unfold k; positivity)

theorem weighted_moments_of_inputs {c : ℝ} (ht : TaoInput) (hw : WrenMean c) (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun y => ∫ z in units3, moment c p y z ∂m3) (𝓝[>] 0) (𝓝 0) := by
  have hl := (ratio_limit_L1_of_inputs ht hw).const_mul ((40+|c|)^(p-1))
  rw [mul_zero] at hl
  have hb : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 ≤ (∫ z in units3, moment c p y z ∂m3) ∧
      (∫ z in units3, moment c p y z ∂m3) ≤ (40+|c|)^(p-1) * L1error c y := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with y hy
    exact (moment_estimate c hp hy.1 hy.2.le).2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end
end RL
