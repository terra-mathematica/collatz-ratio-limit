import RatioLimit.EarlyBound
import RatioLimit.RhoAE

/-!
The low projections for all y ≤ 256^(-n) are handled simultaneously.
No uniform rate in the renewal theorem is used.
-/
namespace RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {ρ : ℤ_[3] → ℝ} {c A ε : ℝ} {n : ℕ} {y : ℝ}

theorem projected_front (hr : SyracuseDensity ρ) (hy : 0 < y)
    (hu : y ≤ (1/256:ℝ)^n) (z : ℤ_[3]) :
    |project (R y) n z - project ρ n z| ≤ 8*(9/16:ℝ)^n := by
  rw [project,project,hr.2.2.2,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^n)]
  refine (mul_le_mul_of_nonneg_left (early_front _ hy hu) (by positivity :
    0 ≤ (3:ℝ)^n)).trans_eq ?_
  rw [show (9/16:ℝ) = 3 * (3/16) by norm_num, mul_pow]
  ring

theorem projected_signed (hr : SyracuseDensity ρ) (hw : Wren scalar c A) (he : 0 < ε) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < n → ∀ y : ℝ, 0 < y → y ≤ (1/256:ℝ)^n →
      ∀ z, |project (density (signed c y)) n z| ≤ ε * project ρ n z + K*(9/16:ℝ)^n := by
  obtain ⟨B,hb,h⟩ := scalar_gate hw he
  refine ⟨2*(B + (2+2*|c|)), by positivity, ?_⟩
  intro n hn y hy hu z
  rw [project,project,hr.2.2.2,abs_mul,abs_of_pos (by positivity : 0 < (3:ℝ)^n)]
  refine (mul_le_mul_of_nonneg_left (early_signed _ hy hu hn he hb (h n y hy hu))
    (by positivity : 0 ≤ (3:ℝ)^n)).trans_eq ?_
  rw [show (9/16:ℝ) = 3 * (3/16) by norm_num, mul_pow]
  ring

theorem level_signed_bound (hw : Wren scalar c A) {C : ℝ} (hc : 0 ≤ C)
    (ht : TaoBound C) (hy : 0 < y) (n : ℕ) :
    levelError (cylinderMass m3 res3 (density (signed c y))) n ≤ cost A C ((n+1)/20) :=
  ((projection_identity hy c n).le.trans (atoms_le hw hc ht y n)).trans
    (envelope_bound hw hc ht y n).2

theorem signed_ae (c : ℝ) (hy : 0 < y) :
    density (signed c y) =ᵐ[m3] fun z => Φ y z - c * R y z := by
  rw [volume_density]
  exact density_sub _ _ (volume_sum hy) (exit_sum hy).summable c

theorem small_power : Tendsto (fun n : ℕ => (9/16:ℝ)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

variable {u : ℕ → ℝ}

theorem low_front_limit (hr : SyracuseDensity ρ) (hu : ∀ n : ℕ, 0 < u n ∧ u n ≤ (1/256:ℝ)^n)
    {z : ℤ_[3]} (hz : Tendsto (fun n => project ρ n z) atTop (𝓝 (ρ z))) :
    Tendsto (fun n => project (R (u n)) n z) atTop (𝓝 (ρ z)) := by
  have hh : Tendsto (fun n => project (R (u n)) n z - project ρ n z) atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hl := small_power.const_mul 8
    rw [mul_zero] at hl
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => by rw [Real.dist_eq,sub_zero]; exact projected_front hr (hu n).1 (hu n).2 z) hl
  simpa only [sub_add_cancel,zero_add] using hh.add hz

theorem low_signed_limit (hr : SyracuseDensity ρ) (hw : Wren scalar c A)
    (hu : ∀ n : ℕ, 0 < u n ∧ u n ≤ (1/256:ℝ)^n)
    {z : ℤ_[3]} (hz : Tendsto (fun n => project ρ n z) atTop (𝓝 (ρ z))) :
    Tendsto (fun n => project (density (signed c (u n))) n z) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let δ := ε / (|ρ z| + 1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K,_,hk⟩ := projected_signed hr hw hd
  have hlim := (hz.const_mul δ).add (small_power.const_mul K)
  rw [mul_zero,add_zero] at hlim
  have hl : δ * ρ z < ε := by
    calc
      _ < δ * (|ρ z| + 1) := mul_lt_mul_of_pos_left (by linarith [le_abs_self (ρ z)]) hd
      _ = ε := div_mul_cancel₀ _ (by positivity)
  filter_upwards [eventually_gt_atTop 0,hlim.eventually_lt_const hl] with n hn hh
  rw [Real.dist_eq,sub_zero]
  exact (hk n hn _ (hu n).1 (hu n).2 z).trans_lt hh

end
end RL
