import RatioLimit.Strengthen

namespace RL
open Filter MeasureTheory
open scoped Topology
noncomputable section

def slopeLoss (ρ : ℤ_[3] → ℝ) (k : ℕ) (z : ℤ_[3]) := max 0 (1 - k * ρ z)

theorem slope_int {ρ : ℤ_[3] → ℝ} (h : SyracuseDensity ρ) (k : ℕ) :
    IntegrableOn (slopeLoss ρ k) units3 m3 :=
  ((integrable_const (0:ℝ)).sup
    ((integrable_const (1:ℝ)).sub (h.1.const_mul (k:ℝ)))).integrableOn

theorem slope_lim {ρ : ℤ_[3] → ℝ} (h : SyracuseDensity ρ)
    (hp : ∀ᵐ z ∂m3.restrict units3, 0 < ρ z) :
    Tendsto (fun k : ℕ => ∫ z in units3, slopeLoss ρ k z ∂m3) atTop (𝓝 0) := by
  have hh : ∀ᵐ z ∂m3.restrict units3, Tendsto (fun k => slopeLoss ρ k z) atTop (𝓝 0) := by
    filter_upwards [hp] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hz).eventually
      (eventually_ge_atTop (1:ℝ))] with k hk
    exact (max_eq_left (sub_nonpos.mpr hk)).symm
  have hb (k : ℕ) : ∀ᵐ z ∂m3.restrict units3, ‖slopeLoss ρ k z‖ ≤ 1 := by
    filter_upwards [hp] with z hz
    rw [Real.norm_eq_abs,slopeLoss,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (sub_le_self _ (by positivity))
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (F := slopeLoss ρ) (f := fun _ => 0) (fun _ => 1)
    (fun k => (slope_int h k).aestronglyMeasurable) (integrable_const _) hb hh

def qError (c p y : ℝ) (z : ℤ_[3]) := |Φ y z / R y z - c|^p

theorem quotient_estimate {ρ : ℤ_[3] → ℝ} {y p : ℝ} (c : ℝ) (hp : 1 ≤ p)
    (hy : 0 < y) (hu : y ≤ 1) (hρ : SyracuseDensity ρ) (k : ℕ) :
    let b := (40+|c|)^p
    IntegrableOn (qError c p y) units3 m3 ∧
    (∫ z in units3, qError c p y z ∂m3) ≤
      b * (∫ z in units3, slopeLoss ρ k z ∂m3) + k *
      ((∫ z in units3, moment c p y z ∂m3) + b * ∫ z, |R y z - ρ z| ∂m3) := by
  intro b
  have hb : 0 ≤ b := by unfold b; positivity
  have hq : ∀ᵐ z ∂m3.restrict units3, qError c p y z ≤ b ∧
      R y z * qError c p y z = moment c p y z := by
    filter_upwards [actual_bounds hy hu] with z hz
    have hr := hz.1
    have hf := hz.2.1
    unfold qError moment
    constructor
    · refine Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans ?_) (by linarith)
      rw [abs_of_pos (div_pos hf hr)]
      exact add_le_add (by rw [div_le_iff₀ hr]; exact hz.2.2.2) le_rfl
    · rw [div_sub' hr.ne',mul_comm (R y z) c,abs_div,abs_of_pos hr,
        Real.div_rpow (abs_nonneg _) hr.le,Real.rpow_sub_one hr.ne',div_div_eq_mul_div]
      ring
  have hi : IntegrableOn (qError c p y) units3 m3 := by
    apply (integrable_const b).mono'
    · have hq0 : AEMeasurable (fun z => Φ y z / R y z - c) (m3.restrict units3) :=
        (((phi_integrable hy).integrableOn (s := units3)).aemeasurable.div
          ((front_integrable hy).integrableOn (s := units3)).aemeasurable).sub aemeasurable_const
      simpa only [Real.norm_eq_abs, qError] using! (hq0.norm.pow_const p).aestronglyMeasurable
    · filter_upwards [hq] with z hz
      rw [Real.norm_eq_abs,abs_of_nonneg (by unfold qError; positivity : 0 ≤ qError c p y z)]
      exact hz.1
  refine ⟨hi,?_⟩
  let f := fun z => |R y z - ρ z|
  have hfi : Integrable f m3 := ((front_integrable hy).sub hρ.1).abs
  have hi1 := (slope_int hρ k).const_mul b
  have hi2 := (moment_estimate c hp hy hu).1
  have hi3 := (hfi.integrableOn (s := units3)).const_mul b
  have hle : qError c p y ≤ᵐ[m3.restrict units3]
      fun z => b * slopeLoss ρ k z + k * (moment c p y z + b * f z) := by
    filter_upwards [hq] with z hz
    have he : 0 ≤ qError c p y z := by unfold qError; positivity
    have hh : (1 - k * ρ z) * qError c p y z ≤ b * slopeLoss ρ k z := by
      rw [mul_comm b]
      exact mul_le_mul (le_max_right _ _) hz.1 he (le_max_left _ _)
    have hg : (ρ z - R y z) * qError c p y z ≤ b * f z := by
      rw [mul_comm b]
      exact mul_le_mul (neg_le_abs (R y z - ρ z) |>.trans' (by linarith))
        hz.1 he (abs_nonneg _)
    rw [← hz.2]
    linarith only [hh,mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) k)]
  refine (integral_mono_ae hi (hi1.add ((hi2.add hi3).const_mul (k:ℝ))) hle).trans ?_
  rw [integral_add' hi1 ((hi2.add hi3).const_mul (k:ℝ)), integral_const_mul, integral_const_mul,
    integral_add' hi2 hi3,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (setIntegral_le_integral hfi
      (Eventually.of_forall fun _ => abs_nonneg _)) hb)) (by positivity))


theorem unweighted_of_positive {ρ : ℤ_[3] → ℝ} {c : ℝ} (ht : TaoInput) (hw : WrenMean c)
    (hρ : SyracuseDensity ρ) (hr : Tendsto (fun y => ∫ z, |R y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0))
    (hpos : ∀ᵐ z ∂m3.restrict units3, 0 < ρ z) (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun y => ∫ z in units3, qError c p y z ∂m3) (𝓝[>] 0) (𝓝 0) := by
  let b := (40+|c|)^p
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro l hl
    exact Eventually.of_forall fun _ => hl.trans_le (integral_nonneg (fun _ =>
      Real.rpow_nonneg (abs_nonneg _) _))
  intro ε hε
  have h1 := (slope_lim hρ hpos).const_mul b
  rw [mul_zero] at h1
  obtain ⟨k,hk⟩ := ((tendsto_order.mp h1).2 ε hε).exists
  have h2 := (((weighted_moments_of_inputs ht hw p hp).add (hr.const_mul b)).const_mul (k:ℝ)).const_add
    (b * ∫ z in units3, slopeLoss ρ k z ∂m3)
  simp only [mul_zero,add_zero] at h2
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),
    (tendsto_order.mp h2).2 ε hk] with y hy hh
  exact lt_of_le_of_lt (quotient_estimate c hp hy.1 hy.2.le hρ k).2 hh

end
end RL
