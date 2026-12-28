import RatioLimit.Scalar

/-!
The walk at height x moves with equal probabilities to 2x and 2x/3,
with either value capped at one. Integrating finite-depth tree counts
gives its expectation after n steps. The error on the interval [2/3,1]
decays geometrically, identifying the limiting expectation with the
boundary integral defining cStar.
-/
namespace RL
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

/-- Expected height after n steps of the reflected walk starting at x. -/
def walkMean : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => (walkMean n (min 1 (2*x)) + walkMean n (min 1 (2*x/3))) / 2

namespace ScalarWalk

/-- Mean count of vertices at depths strictly below n. -/
private def partialCount : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, y => if y ≤ 1 then 1 + partialCount n (2*y) + (1/3)*partialCount n ((2/3)*y)
              else 0

private theorem partialCount_zero (n : ℕ) {y : ℝ} (hy : 1 < y) : partialCount n y = 0 := by
  cases n with
  | zero => rfl
  | succ n => rw [partialCount,ite_eq_right (not_le.mpr hy)]

private theorem partialCount_nonneg (n : ℕ) (y : ℝ) : 0 ≤ partialCount n y := by
  induction n generalizing y with
  | zero => exact le_rfl
  | succ n ih =>
    rw [partialCount]
    split
    · exact add_nonneg (add_nonneg zero_le_one (ih _)) (mul_nonneg (by norm_num) (ih _))
    · exact le_rfl

private theorem partialCount_anti (n : ℕ) : Antitone (partialCount n) := by
  induction n with
  | zero => exact fun _ _ _ => le_rfl
  | succ n ih =>
    intro x y hxy
    by_cases h : y ≤ 1
    · rw [partialCount, partialCount, ite_eq_left h, ite_eq_left (hxy.trans h)]
      exact add_le_add (add_le_add le_rfl (ih (by linarith)))
        (mul_le_mul_of_nonneg_left (ih (by linarith)) (by norm_num))
    · rw [partialCount_zero _ (lt_of_not_ge h)]
      exact partialCount_nonneg _ _

private def partialIntegral (n : ℕ) (x : ℝ) := ∫ y in (0:ℝ)..x, partialCount n y

private theorem partialIntegral_cap (n : ℕ) (x : ℝ) :
    partialIntegral n x = partialIntegral n (min 1 x) := by
  rcases le_or_gt x 1 with h|h
  · rw [min_eq_right h]
  rw [min_eq_left h.le]
  have hi : (∫ y in (1:ℝ)..x, partialCount n y) = 0 := by
    rw [← intervalIntegral.integral_zero (a := (1:ℝ)) (b := x)
      (μ := MeasureTheory.volume) (E := ℝ)]
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le h.le] at hy
    exact partialCount_zero n hy.1
  unfold partialIntegral
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((partialCount_anti n).intervalIntegrable (b := 1)) (partialCount_anti n).intervalIntegrable,
    hi,add_zero]

private theorem partialIntegral_step (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    partialIntegral (n+1) x = x +
      (partialIntegral n (min 1 (2*x)) + partialIntegral n (min 1 (2*x/3))) / 2 := by
  have he : partialIntegral (n+1) x =
      ∫ y in (0:ℝ)..x, 1 + partialCount n (2*y) + (1/3)*partialCount n ((2/3)*y) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    intro y hy
    rw [partialCount,ite_eq_left (hy.2.trans hu)]
  have hs (r : ℝ) (hr : 0 ≤ r) :
      IntervalIntegrable (fun y => partialCount n (r*y)) MeasureTheory.volume 0 x :=
    Antitone.intervalIntegrable (fun _ _ h => partialCount_anti n
      (mul_le_mul_of_nonneg_left h hr))
  have h₁ := hs 2 (by norm_num)
  have h₂ := hs (2/3) (by norm_num)
  rw [he, intervalIntegral.integral_add (intervalIntegrable_const.add h₁) (h₂.const_mul (1/3)),
    intervalIntegral.integral_add intervalIntegrable_const h₁, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ) ≠ 0),
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (2/3:ℝ) ≠ 0),
    ← partialIntegral_cap, ← partialIntegral_cap, show 2*x/3 = (2/3)*x by ring]
  simp only [smul_eq_mul, mul_zero, sub_zero, mul_one, partialIntegral]
  ring

private theorem walkMean_diff (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) :
    walkMean n x = partialIntegral (n+1) x - partialIntegral n x := by
  induction n generalizing x with
  | zero =>
    have h₀ (s : ℝ) : partialIntegral 0 s = 0 := by simp [partialIntegral, partialCount]
    rw [walkMean, partialIntegral_step _ hx hu, h₀,h₀,h₀]
    ring
  | succ n ih =>
    rw [walkMean, ih (le_min zero_le_one (by positivity)) (min_le_left _ _),
      ih (le_min zero_le_one (by positivity)) (min_le_left _ _),
      partialIntegral_step (n+1) hx hu, partialIntegral_step n hx hu]
    ring

private theorem walkMean_integral (n : ℕ) :
    walkMean n 1 = 1 - (∫ y in (2/3:ℝ)..1, partialCount n y)/2 := by
  rw [walkMean_diff n zero_le_one le_rfl, partialIntegral_step n zero_le_one le_rfl,
    mul_one, min_eq_left (by norm_num : (1:ℝ) ≤ 2), min_eq_right (by norm_num : (2/3:ℝ) ≤ 1)]
  have h : partialIntegral n (2/3) + (∫ y in (2/3:ℝ)..1, partialCount n y) =
      partialIntegral n 1 :=
    intervalIntegral.integral_add_adjacent_intervals
      (partialCount_anti n).intervalIntegrable (partialCount_anti n).intervalIntegrable
  linarith

private def remainder (n : ℕ) (y : ℝ) := meanΦ y - y * partialCount n y

private theorem remainder_rec (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    remainder (n+1) y = remainder n (2*y)/2 + remainder n (2*y/3)/2 := by
  unfold remainder
  rw [partialCount, ite_eq_left hu, meanΦ_rec_full hy hu, show (2/3)*y = 2*y/3 by ring]
  ring

private def q := (Real.sqrt (1/2) + Real.sqrt (3/2)) / 2

private theorem q_nonneg : 0 ≤ q := by unfold q; positivity

private theorem q_lt : q < 1 := by
  have h₁ : Real.sqrt (1/2) < 3/4 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (3/2) < 5/4 :=
    (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold q
  linarith

/-- After weighting by the square root of the height, the omitted generations
are bounded by a geometric sequence uniformly over the starting height. -/
private theorem remainder_bound (n : ℕ) {y : ℝ} (hy : 0 < y) :
    0 ≤ remainder n y ∧ Real.sqrt y * remainder n y ≤ 6*q^n := by
  have hq := q_nonneg
  induction n generalizing y with
  | zero =>
    rw [remainder, partialCount, mul_zero, sub_zero, pow_zero, mul_one]
    rcases le_or_gt y 1 with h|h
    · have h₁ := (meanΦ_bound y hy h).1
      have h₂ := (meanΦ_shift_bound hy (show y ≤ 2 by linarith)).2
      have hs : Real.sqrt y ≤ 1 := by simpa using Real.sqrt_le_sqrt h
      exact ⟨by linarith,(mul_le_of_le_one_left (by linarith : 0 ≤ meanΦ y) hs).trans
        (by linarith)⟩
    · rw [meanΦ_zero h,mul_zero]
      norm_num
  | succ n ih =>
    rcases le_or_gt y 1 with h|h
    · obtain ⟨hl,hh⟩ := ih (show 0 < 2*y by positivity)
      obtain ⟨hl',hh'⟩ := ih (show 0 < 2*y/3 by positivity)
      have h₁ := mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (1/2))
      have h₂ := mul_le_mul_of_nonneg_left hh' (Real.sqrt_nonneg (3/2))
      rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2),
        show (1/2:ℝ)*(2*y) = y by ring] at h₁
      rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/2),
        show (3/2:ℝ)*(2*y/3) = y by ring] at h₂
      rw [remainder_rec n hy h, pow_succ]
      refine ⟨by linarith,?_⟩
      calc
        _ ≤ (Real.sqrt (1/2) * (6*q^n) + Real.sqrt (3/2) * (6*q^n))/2 := by
          linarith only [h₁,h₂]
        _ = _ := by unfold q; ring
    · rw [remainder, meanΦ_zero h, partialCount_zero _ h, mul_zero, sub_zero, mul_zero]
      exact ⟨le_rfl,by positivity⟩

private theorem partialCount_limit {y : ℝ} (hy : 0 < y) :
    Tendsto (fun n => partialCount n y) atTop (𝓝 (meanΦ y / y)) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one q_nonneg q_lt).const_mul (6:ℝ)
  rw [mul_zero] at h
  have hr : Tendsto (fun n => Real.sqrt y * remainder n y) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => mul_nonneg (Real.sqrt_nonneg _) (remainder_bound n hy).1)
      (fun n => (remainder_bound n hy).2)
  have hs := (((hr.div_const (Real.sqrt y)).const_sub (meanΦ y)).div_const y)
  rw [zero_div,sub_zero] at hs
  refine hs.congr' (Eventually.of_forall fun n => ?_)
  rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hy).ne', remainder, sub_sub_cancel,
    mul_div_cancel_left₀ _ hy.ne']

private theorem partialIntegral_limit :
    Tendsto (fun n => ∫ y in (2/3:ℝ)..1, partialCount n y) atTop
      (𝓝 (∫ y in (2/3:ℝ)..1, meanΦ y / y)) := by
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 9)
  · exact Eventually.of_forall fun n => (partialCount_anti n).intervalIntegrable.aestronglyMeasurable
  · refine Eventually.of_forall fun n => Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le (by norm_num : (2/3:ℝ) ≤ 1)] at hy
    have hp : 0 < y := by linarith [hy.1]
    have h₁ := (remainder_bound n hp).1
    unfold remainder at h₁
    have h₂ := (meanΦ_shift_bound hp (show y ≤ 2 by linarith [hy.2])).2
    rw [Real.norm_eq_abs, abs_of_nonneg (partialCount_nonneg n y)]
    apply le_of_mul_le_mul_left _ hp
    linarith [hy.1]
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun y hy => ?_
    rw [uIoc_of_le (by norm_num : (2/3:ℝ) ≤ 1)] at hy
    exact partialCount_limit (by linarith [hy.1])

end ScalarWalk
open ScalarWalk

/-- Random-walk characterization of the same constant as in the ratio limit. -/
theorem walkMean_limit :
    Tendsto (fun n => walkMean n 1) atTop (𝓝 (cStar * Real.log (4/3) / 2)) := by
  have h := (partialIntegral_limit.div_const 2).const_sub 1
  have he : cStar * Real.log (4/3) / 2 =
      1 - (∫ y in (2/3:ℝ)..1, meanΦ y / y)/2 := by
    rw [cStar, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<4/3)).ne']
    ring
  rw [he]
  exact h.congr' (Eventually.of_forall fun n => (walkMean_integral n).symm)

/-- The factor in the error estimate lies strictly between zero and one. -/
theorem walkMean_rate :
    0 < (Real.sqrt (1/2) + Real.sqrt (3/2))/2 ∧
    (Real.sqrt (1/2) + Real.sqrt (3/2))/2 < 1 :=
  ⟨by positivity, q_lt⟩

/-- Each finite-horizon mean bounds its limit from above. This error
estimate concerns the walk horizon, independently of the tree scale. -/
theorem walkMean_error (n : ℕ) :
    0 ≤ walkMean n 1 - cStar * Real.log (4/3) / 2 ∧
    walkMean n 1 - cStar * Real.log (4/3) / 2 ≤
      2 * ((Real.sqrt (1/2) + Real.sqrt (3/2))/2)^n := by
  let f := fun y : ℝ => meanΦ y / y
  let g := fun y : ℝ => f y - partialCount n y
  have ha : (2/3:ℝ) ≤ 1 := by norm_num
  have hi : IntervalIntegrable f MeasureTheory.volume (2/3) 1 := by
    apply AntitoneOn.intervalIntegrable
    rw [uIcc_of_le ha]
    intro u hu v hv h
    have hu' : 0 < u := by linarith [hu.1]
    unfold f
    rw [div_le_div_iff₀ (hu'.trans_le h) hu', mul_comm _ u, mul_comm _ v]
    exact meanΦ_mono u v hu' h hv.2
  have hb (y : ℝ) (hy : y ∈ Icc (2/3:ℝ) 1) : 0 ≤ g y ∧ g y ≤ 12*q^n := by
    have hp : 0 < y := by linarith [hy.1]
    have hs : 3/4 ≤ Real.sqrt y := Real.le_sqrt_of_sq_le (by linarith [hy.1])
    have hl : 1/2 ≤ Real.sqrt y * y := by
      exact le_trans (by norm_num : (1/2:ℝ) ≤ 3/4 * (2/3))
        (mul_le_mul hs hy.1 (by norm_num) (Real.sqrt_nonneg _))
    have he : remainder n y = y * g y := by
      unfold remainder g f
      field_simp
    obtain ⟨h₁,h₂⟩ := remainder_bound n hp
    rw [he] at h₁ h₂
    have h₃ : 0 ≤ g y := nonneg_of_mul_nonneg_right h₁ hp
    refine ⟨h₃,?_⟩
    rw [← mul_assoc] at h₂
    linarith only [h₂,mul_le_mul_of_nonneg_right hl h₃]
  have h₁ : 0 ≤ ∫ y in (2/3:ℝ)..1, g y :=
    intervalIntegral.integral_nonneg ha (fun y hy => (hb y hy).1)
  have h₂ : (∫ y in (2/3:ℝ)..1, g y) ≤ ∫ _ in (2/3:ℝ)..1, 12*q^n :=
    intervalIntegral.integral_mono_on ha (hi.sub (partialCount_anti n).intervalIntegrable)
      intervalIntegrable_const (fun y hy => (hb y hy).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
  have he : walkMean n 1 - cStar * Real.log (4/3) / 2 = (∫ y in (2/3:ℝ)..1, g y)/2 := by
    unfold g
    rw [walkMean_integral, cStar, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ)<4/3)).ne',
      intervalIntegral.integral_sub hi (partialCount_anti n).intervalIntegrable]
    unfold f
    ring
  rw [he]
  refine ⟨by linarith,?_⟩
  change _ ≤ 2*q^n
  linarith

end
end RL
