import RatioLimit.Analytic
import RatioLimit.TreeBridge
import RatioLimit.Label3

namespace RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

def units3 : Set ℤ_[3] := {z | res3 1 z ≠ 0}

theorem units_measurable : MeasurableSet units3 :=
  (measurable_cylinder res3_generate 1 0).compl

theorem actual_tree {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    ∀ᵐ z ∂m3.restrict units3, UnitTree y (Φ y z) (R y z) := by
  filter_upwards [ae_restrict_mem units_measurable,
    ae_restrict_of_ae (summable_treeObs3 _ (volume_sum hy)),
    ae_restrict_of_ae (summable_treeObs3 _ (exit_sum hy).summable)] with z hz hv hr
  rw [volume_density, R, density_treeObs3, density_treeObs3]
  exact tree_of_summable hy hu (labels3 z) (unit3 z hz) hv hr

theorem actual_bounds {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    ∀ᵐ z ∂m3.restrict units3, 0 < R y z ∧ 0 < Φ y z ∧
      R y z ≤ 2 * Φ y z ∧ Φ y z ≤ 40 * R y z :=
  (actual_tree hy hu).mono fun _ hz => unitTree_bounds hz

def weightedError (c y : ℝ) :=
  ∫ z in units3, (Φ y z - c * R y z)^2 / R y z ∂m3

theorem weighted_control {y c : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hc : 0 ≤ c) :
    IntegrableOn (fun z => (Φ y z - c * R y z)^2 / R y z) units3 m3 ∧
    0 ≤ weightedError c y ∧ weightedError c y ≤ (40+c) * L1error c y := by
  have hp := actual_bounds hy hu
  have h : ∀ᵐ z ∂m3.restrict units3, 0 ≤ Φ y z ∧ 0 ≤ R y z ∧ Φ y z ≤ 40 * R y z :=
    hp.mono fun _ hz => ⟨hz.2.1.le, hz.1.le, hz.2.2.2⟩
  have hΦ := (phi_integrable hy).integrableOn (s := units3)
  have hR := (front_integrable hy).integrableOn (s := units3)
  refine ⟨weighted_integrable _ _ _ hc hΦ hR h,
    integral_nonneg_of_ae (h.mono fun _ hz => div_nonneg (sq_nonneg _) hz.2.1),
    (weighted_integral_le _ _ _ hc hΦ hR h).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (setIntegral_le_integral ((phi_integrable hy).sub ((front_integrable hy).const_mul c)).abs
      (Eventually.of_forall fun _ => abs_nonneg _)) (by positivity)

theorem ratio_limit_weighted_of_inputs {c : ℝ} (ht : TaoInput) (hw : WrenMean c) :
    Tendsto (weightedError c) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨A,hA⟩ := wren_bound hw
  have hb : ∀ᶠ y : ℝ in 𝓝[>] 0,
      0 ≤ weightedError c y ∧ weightedError c y ≤ (40+c) * L1error c y := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with y hy
    exact (weighted_control hy.1 hy.2.le hA.c_nonneg).2
  have hl := (ratio_limit_L1_of_inputs ht hw).const_mul (40+c)
  rw [mul_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

/-- The two ratio limits. WrenMean asserts only the scalar limit.
TaoInput is a positive estimate for the unrestricted walk. -/
theorem ratio_limit_of_inputs {c : ℝ} (ht : TaoInput) (hw : WrenMean c) :
    Tendsto (fun y => ∫ z, |y * M y z - c * R y z| ∂m3) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun y => ∫ z in units3, (y * M y z - c * R y z)^2 / R y z ∂m3)
      (𝓝[>] 0) (𝓝 0) :=
  ⟨ratio_limit_L1_of_inputs ht hw, ratio_limit_weighted_of_inputs ht hw⟩

end
end RL
