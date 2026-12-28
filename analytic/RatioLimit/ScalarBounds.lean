import RatioLimit.ScalarTree

/-!
The function H(y) = meanΦ(y) + 3y is harmonic for the two branches
on (0,1]. Its boundary values on (1,2] lie between 3 and 6. To extend
this comparison to the whole interval we use a contraction with
weight √y, which allows the tree to have arbitrarily large depth.
-/
namespace RL
open Filter
open scoped Topology
noncomputable section

private theorem mean_comparison (f : ℝ → ℝ)
    (hb : ∀ y, 0 < y → y ≤ 1 → f y ≤ 48)
    (he : ∀ y, 1 < y → y ≤ 2 → f y ≤ 0)
    (hr : ∀ y, 0 < y → y ≤ 1 → f y = f (2*y)/2 + f (2*y/3)/2)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 2) : f y ≤ 0 := by
  let q := (Real.sqrt (1/2) + Real.sqrt (3/2)) / 2
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := by
    have h₁ : Real.sqrt (1/2) < 3/4 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h₂ : Real.sqrt (3/2) < 5/4 :=
      (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
    unfold q
    linarith
  have step (n : ℕ) (x : ℝ) (hx : 0 < x) (ht : x ≤ 2) :
      Real.sqrt x * f x ≤ 48 * q^n := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero, mul_one]
      rcases le_or_gt x 1 with hm|hm
      · have hs : Real.sqrt x ≤ 1 := (Real.sqrt_le_left (by norm_num)).mpr (by simpa)
        exact (mul_le_mul_of_nonneg_left (hb x hx hm) (Real.sqrt_nonneg _)).trans
          (mul_le_of_le_one_left (by norm_num) hs)
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (he x hm ht)).trans
          (by norm_num)
    | succ n ih =>
      rcases le_or_gt x 1 with hm|hm
      · have hh₁ := mul_le_mul_of_nonneg_left (ih (2*x) (by positivity) (by linarith))
          (Real.sqrt_nonneg (1/2))
        have hh₂ := mul_le_mul_of_nonneg_left (ih (2*x/3) (by positivity) (by linarith))
          (Real.sqrt_nonneg (3/2))
        rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 1/2),
          show (1/2:ℝ)*(2*x) = x by ring] at hh₁
        rw [← mul_assoc, ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3/2),
          show (3/2:ℝ)*(2*x/3) = x by ring] at hh₂
        rw [hr x hx hm, pow_succ]
        calc
          _ ≤ (Real.sqrt (1/2) * (48*q^n) + Real.sqrt (3/2) * (48*q^n)) / 2 := by
            linarith only [hh₁, hh₂]
          _ = _ := by unfold q; ring
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (he x hm ht)).trans
          (by positivity)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').const_mul (48 : ℝ)
  rw [mul_zero] at hl
  have hh := ge_of_tendsto hl (Eventually.of_forall fun n => step n y hy hu)
  exact le_of_mul_le_mul_left (by simpa only [mul_zero] using hh : Real.sqrt y * f y ≤
    Real.sqrt y * 0) (Real.sqrt_pos.mpr hy)

/-- A finite-scale comparison from the boundary values of the harmonic shift. -/
theorem meanΦ_shift_bound {y : ℝ} (hy : 0 < y) (hu : y ≤ 2) :
    3 ≤ meanΦ y + 3*y ∧ meanΦ y + 3*y ≤ 6 := by
  have lo : 3 - (meanΦ y + 3*y) ≤ 0 := by
    refine mean_comparison (fun x => 3 - (meanΦ x + 3*x)) ?_ ?_ ?_ hy hu
    · intro x hx ht
      linarith [(meanΦ_bound x hx ht).1]
    · intro x hx _
      rw [meanΦ_zero hx]
      linarith
    · intro x hx ht
      rw [meanΦ_rec_full hx ht]
      ring
  have hi : meanΦ y + 3*y - 6 ≤ 0 := by
    refine mean_comparison (fun x => meanΦ x + 3*x - 6) ?_ ?_ ?_ hy hu
    · intro x hx ht
      linarith [(meanΦ_bound x hx ht).2]
    · intro x hx ht
      rw [meanΦ_zero hx]
      linarith
    · intro x hx ht
      rw [meanΦ_rec_full hx ht]
      ring
  exact ⟨sub_nonpos.mp lo, sub_nonpos.mp hi⟩

theorem mean_bounds_strong {c : ℝ} (hw : WrenMean c) : 3 ≤ c ∧ c ≤ 6 := by
  have h0 : Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  change Tendsto meanΦ (𝓝[>] (0:ℝ)) (𝓝 c) at hw
  have hh := hw.add (h0.const_mul 3)
  rw [mul_zero, add_zero] at hh
  have hb : ∀ᶠ y : ℝ in 𝓝[>] 0, 3 ≤ meanΦ y + 3*y ∧ meanΦ y + 3*y ≤ 6 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 2 by norm_num)] with y hy
    exact meanΦ_shift_bound hy.1 hy.2.le
  exact ⟨ge_of_tendsto hh (hb.mono fun _ h => h.1), le_of_tendsto hh (hb.mono fun _ h => h.2)⟩

end
end RL
