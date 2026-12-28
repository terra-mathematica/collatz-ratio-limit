import RatioLimit.Amplitude
import RatioLimit.Scale

/-!
The Haar mean of the capped tree obeys a two-term recursion. We derive
it from the compressed words by separating the first odd step from
branches with at least one initial even step. The mean here is defined
through the ceiling 1, including the interval (2/3,1].
-/
namespace RL
open MeasureTheory
open scoped Classical
noncomputable section

def meanΦ (y : ℝ) : ℝ := ∫ z, Φ y z ∂m3

theorem meanΦ_bound : ∀ y : ℝ, 0 < y → y ≤ 1 → 1/2 ≤ meanΦ y ∧ meanΦ y ≤ 42 := by
  intro y hy hu
  obtain ⟨hl,hh⟩ := mean_estimate hy hu
  have hs : Real.sqrt (4*y) ≤ 2 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  exact ⟨hl, hh.trans (by linarith)⟩

theorem meanΦ_mono : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → u * meanΦ v ≤ v * meanΦ u := by
  intro u v hu h hv
  have hp := hu.trans_le h
  rw [meanΦ, meanΦ, ← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae ((phi_integrable hp).const_mul u) ((phi_integrable hu).const_mul v)
  filter_upwards [ae_scale_bounds] with z hz
  change u * (v * M v z) ≤ v * (u * M u z)
  rw [mul_left_comm u]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hz u v hu h hv).2.1 hu.le) hp.le

private theorem meanΦ_sum {y : ℝ} (hy : 0 < y) : meanΦ y = ∑' w, volume y w := by
  rw [meanΦ, volume_density, density_integral _ (volume_sum hy)]

private theorem meanΦ_split {y : ℝ} (hy : 0 < y) :
    meanΦ y = y * (runLength y : ℝ) + ∑' e, branch (volume y) [e] := by
  have he : branch (volume y) [] = meanΦ y := by simp [branch, meanΦ_sum hy]
  have hv : volume y [] = y * (runLength y : ℝ) := by
    simp [volume, survives, passing, weight, height, Cuts.total]
  rw [← he, branch_split (volume_sum hy), hv]

private theorem meanΦ_branch {y : ℝ} (hy : 0 < y) (e : ℕ) :
    branch (volume y) [e] =
      if 2^(e+1)*y/3 ≤ 2/3 then (1/2:ℝ)^(e+1) * meanΦ (2^(e+1)*y/3) else 0 := by
  have h : height y [e] = 2^(e+1)*y/3 := by rw [height_cons]; simp [height, Cuts.total]
  have he : survives y [e] ↔ 2^(e+1)*y/3 ≤ 2/3 := by
    rw [survives_cons, h, and_iff_right (by trivial)]
  by_cases hs : 2^(e+1)*y/3 ≤ 2/3
  · have hw : weight [e] = (1/2:ℝ)^(e+1) := by simp [weight, Cuts.total]
    simp only [branch, volume_cat, ite_eq_left (he.mpr hs), h, hw, tsum_mul_left,
      ite_eq_left hs, meanΦ_sum (show 0 < 2^(e+1)*y/3 by positivity)]
  · simp [branch, volume_cat, he, hs]

theorem meanΦ_zero {y : ℝ} (hy : 1 < y) : meanΦ y = 0 := by
  have hp : 0 < y := by linarith
  have hh (e : ℕ) : branch (volume y) [e] = 0 := by
    rw [meanΦ_branch hp, ite_eq_right]
    have h : (2:ℝ) ≤ 2^(e+1) := by
      simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ e+1 by omega)
    linarith [mul_le_mul_of_nonneg_right h hp.le]
  simp [meanΦ_split hp, runLength_zero hy, hh]

private theorem meanΦ_run {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    runLength y = runLength (2*y) + 1 := by
  obtain ⟨hk,hb⟩ := runLength_band hy hu
  have ht : RealBand (2*y) (runLength (2*y)) := by
    rcases le_or_gt (2*y) 1 with h|h
    · exact (runLength_band (by positivity) h).2
    · rw [runLength_zero h, RealBand, pow_zero, one_mul]
      exact ⟨h,by linarith⟩
  have he (n : ℕ) : n+1 ≤ runLength y ↔ n ≤ runLength (2*y) := by
    rw [← admissible_height hy hb, ← admissible_height (by positivity) ht, pow_succ, mul_assoc]
  have h₁ := (he _).mpr (le_refl (runLength (2*y)))
  have h₂ := (he (runLength y - 1)).mp (by omega)
  omega

/-- Separate the empty vertex, the even child and the odd child. -/
theorem meanΦ_rec_full {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    meanΦ y = y + meanΦ (2*y)/2 + meanΦ (2*y/3)/2 := by
  have ht : 0 < 2*y := by positivity
  have h0 : branch (volume y) [0] = (1/2:ℝ) * meanΦ (2*y/3) := by
    rw [meanΦ_branch hy, zero_add, pow_one, pow_one, ite_eq_left (by linarith)]
  have he (e : ℕ) : branch (volume y) [e+1] = (1/2:ℝ)*branch (volume (2*y)) [e] := by
    rw [meanΦ_branch hy, meanΦ_branch ht, pow_succ (2:ℝ) (e+1), mul_assoc,
      pow_succ (1/2:ℝ) (e+1)]
    split <;> ring
  have hs : Summable (fun e => branch (volume y) [e]) := by
    apply HasSum.summable
    apply hasSum_sum_of_ne_finset_zero (s := Finset.range (runLength y))
    intro e hn
    rw [meanΦ_branch hy, ite_eq_right]
    rw [admissible_height hy (runLength_band hy hu).2]
    simp at hn
    omega
  have hsum := hs.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, h0, he, tsum_mul_left] at hsum
  rw [meanΦ_split hy, meanΦ_split ht, ← hsum, meanΦ_run hy hu, Nat.cast_add, Nat.cast_one]
  ring

theorem meanΦ_rec : ∀ y : ℝ, 0 < y → y ≤ 1/2 →
    meanΦ y = y + meanΦ (2*y)/2 + meanΦ (2*y/3)/2 := by
  intro y hy hu
  exact meanΦ_rec_full hy (by linarith)

end
end RL
