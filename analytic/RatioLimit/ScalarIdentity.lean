import RatioLimit.ScalarTree
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
Integrating the two-child recursion against dy/y leaves three boundary
intervals. The two intervals next to zero give the logarithmic drift
times the limiting mean. The third lies at the ceiling.
-/
namespace RL
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- The expected vertex count before rescaling by y. -/
private def vertexMean (y : ℝ) : ℝ := meanΦ y / y

private theorem vertexMean_anti : AntitoneOn vertexMean (Ioi 0) := by
  intro u hu v hv h
  change 0 < u at hu
  change 0 < v at hv
  unfold vertexMean
  by_cases ht : v ≤ 1
  · rw [div_le_div_iff₀ hv hu, mul_comm _ u, mul_comm _ v]
    exact meanΦ_mono u v hu h ht
  rw [meanΦ_zero (lt_of_not_ge ht), zero_div]
  rcases le_or_gt u 1 with hm|hm
  · exact div_nonneg (le_trans (by norm_num) (meanΦ_bound u hu hm).1) hu.le
  · rw [meanΦ_zero hm, zero_div]

private theorem vertexMean_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable vertexMean MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable
  exact vertexMean_anti.mono (fun _ hx => (lt_min ha hb).trans_le hx.1)

private theorem vertexMean_scaled {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    IntervalIntegrable (fun x => vertexMean (r*x)) MeasureTheory.volume a b := by
  apply AntitoneOn.intervalIntegrable
  intro u hu v hv h
  exact vertexMean_anti (mul_pos hr ((lt_min ha hb).trans_le hu.1))
    (mul_pos hr ((lt_min ha hb).trans_le hv.1)) (mul_le_mul_of_nonneg_left h hr.le)

private theorem vertexMean_rec {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    vertexMean y = 1 + vertexMean (2*y) + (1/3)*vertexMean ((2/3)*y) := by
  unfold vertexMean
  rw [meanΦ_rec_full hy hu, show (2/3)*y = 2*y/3 by ring]
  field_simp

private theorem vertexMean_ceiling :
    (∫ y in (1:ℝ)..2, vertexMean y) = 0 := by
  rw [← intervalIntegral.integral_zero (a := (1:ℝ)) (b := 2)
    (μ := MeasureTheory.volume) (E := ℝ)]
  apply intervalIntegral.integral_congr_ae
  refine Eventually.of_forall fun x hx => ?_
  rw [uIoc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
  rw [vertexMean, meanΦ_zero hx.1, zero_div]

/-- Integrating from s to 1 cancels the portion away from both ends. -/
private theorem vertexMean_balance {s : ℝ} (hs : 0 < s) (hu : s ≤ 1) :
    (∫ y in s..s*2, vertexMean y) - (∫ y in s*(2/3)..s, vertexMean y) =
      2*(1-s) - ∫ y in (2/3:ℝ)..1, vertexMean y := by
  have he : (∫ y in s..1, vertexMean y) =
      ∫ y in s..1, 1 + vertexMean (2*y) + (1/3)*vertexMean ((2/3)*y) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    exact fun _ hy => vertexMean_rec (hs.trans_le hy.1) hy.2
  have h₁ := vertexMean_scaled hs zero_lt_one (show (0:ℝ) < 2 by norm_num)
  have h₂ := vertexMean_scaled hs zero_lt_one (show (0:ℝ) < 2/3 by norm_num)
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add h₁) (h₂.const_mul (1/3)),
    intervalIntegral.integral_add intervalIntegrable_const h₁, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left vertexMean (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left vertexMean (by norm_num : (2/3:ℝ) ≠ 0)] at he
  simp only [smul_eq_mul, mul_one, mul_comm (2:ℝ) s, mul_comm (2/3:ℝ) s] at he
  have app (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :=
    intervalIntegral.integral_add_adjacent_intervals
      (vertexMean_integrable ha hb) (vertexMean_integrable hb hc)
  have top := app s 1 2 hs zero_lt_one (by norm_num)
  rw [vertexMean_ceiling, add_zero] at top
  have hi := app s (s*2) 2 hs (by positivity) (by norm_num)
  have lo := app (s*(2/3)) s 1 (by positivity) hs zero_lt_one
  have cap := app (s*(2/3)) (2/3) 1 (by positivity) (by norm_num) zero_lt_one
  linarith

private theorem vertexMean_limit {c a b : ℝ} (hw : WrenMean c) (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun s => ∫ y in s*a..s*b, vertexMean y) (𝓝[>] (0:ℝ))
      (𝓝 (c * (Real.log b - Real.log a))) := by
  have hb := ha.trans_le hab
  have hinv : ContinuousOn (fun x : ℝ => x⁻¹) (uIcc a b) :=
    continuousOn_id.inv₀ (fun _ hx => ((lt_min ha hb).trans_le hx.1).ne')
  have hint : (∫ x in a..b, x⁻¹) = Real.log b - Real.log a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun _ hx => Real.hasDerivAt_log ((lt_min ha hb).trans_le hx.1).ne')
      hinv.intervalIntegrable
  let f := fun s x : ℝ => s * vertexMean (s*x)
  have hf : Tendsto (fun s => ∫ x in a..b, f s x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in a..b, c * x⁻¹)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun x => 42 * x⁻¹)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [uIoc_of_le hab]
      exact ((vertexMean_scaled ha hb hs).const_mul s).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT (show 0 < 1 / b by positivity)] with s hs
      refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hab] at hx
      have hx' := ha.trans hx.1
      have hs' := hs.1
      have hu : s*x ≤ 1 := (mul_le_mul_of_nonneg_left hx.2 hs'.le).trans
        ((lt_div_iff₀ hb).mp hs.2).le
      obtain ⟨hl,hh⟩ := meanΦ_bound _ (mul_pos hs' hx') hu
      have hm : 0 ≤ meanΦ (s*x) := by linarith
      have he : f s x = meanΦ (s*x) * x⁻¹ := by unfold f vertexMean; field_simp
      rw [he, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    · exact hinv.intervalIntegrable.const_mul 42
    · refine Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le hab] at hx
      have hx' := ha.trans hx.1
      have hh : Tendsto (fun s => s*x) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
        apply tendsto_nhdsWithin_iff.mpr
        have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        refine ⟨by simpa using h0.mul_const x, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos hs hx'
      change Tendsto meanΦ (𝓝[>] (0:ℝ)) (𝓝 c) at hw
      refine ((hw.comp hh).mul_const x⁻¹).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      change 0 < s at hs
      change meanΦ (s*x) * x⁻¹ = s * (meanΦ (s*x) / (s*x))
      field_simp
  rw [intervalIntegral.integral_const_mul, hint] at hf
  refine hf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  unfold f
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left _ hs.ne',
    smul_eq_mul, mul_inv_cancel_left₀ hs.ne']

/-- The boundary values of the mean determine its limit. -/
theorem mean_identity {c : ℝ} (hw : WrenMean c) :
    c = (2 - ∫ y in (2/3:ℝ)..1, meanΦ y / y) / Real.log (4/3) := by
  have hi := vertexMean_limit hw (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) ≤ 2 by norm_num)
  have lo := vertexMean_limit hw (show (0:ℝ) < 2/3 by norm_num) (show (2/3:ℝ) ≤ 1 by norm_num)
  simp only [mul_one, Real.log_one, sub_zero, zero_sub] at hi lo
  have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht := ((h0.const_sub 1).const_mul 2).sub_const (∫ y in (2/3:ℝ)..1, vertexMean y)
  have he := tendsto_nhds_unique_of_eventuallyEq (hi.sub lo) ht (by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with s hs
    exact vertexMean_balance hs.1 hs.2.le)
  rw [eq_div_iff (Real.log_pos (by norm_num : (1:ℝ)<4/3)).ne',
    show (4/3:ℝ) = 2*(2/3) by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  unfold vertexMean at he
  linarith

end
end RL
