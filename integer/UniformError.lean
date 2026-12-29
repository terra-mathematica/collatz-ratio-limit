import UniformRoot

/-! At a growing target the absolute error divided by n tends to zero.
    The estimate is uniform over all tested scales with single visits.
    Height one has this property even on a cycle. -/
namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

theorem response_small {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, ∀ y : ℝ, 0 < y → ∀ w : List ℕ,
      height y w < b → |response n y w| ≤ ε := by
  obtain ⟨a,ha,h₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp (noise_limit 1) (ε/2) (by positivity)
  obtain ⟨b,hb,h₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp (noise_limit 2) (ε/2) (by positivity)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro n y hy w h
  have hp := height_pos hy w
  have hh : dist (height y w) 0 = height y w := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hp]
  have h₃ := h₁ (show height y w ∈ Set.Ioi (0:ℝ) from hp)
    (hh.trans_lt (lt_min_iff.mp h).1)
  have h₄ := h₂ (show height y w ∈ Set.Ioi (0:ℝ) from hp)
    (hh.trans_lt (lt_min_iff.mp h).2)
  rw [Real.dist_eq, sub_zero] at h₃ h₄
  unfold response
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_of_le_one_left (abs_nonneg _) (τ_abs _))
    (mul_le_of_le_one_left (abs_nonneg _) (δ_abs _))).trans (by linarith)

theorem one_term {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 < y → y ≤ 1 →
      ∀ w ∈ words n y, |gain w * response n y w| ≤ ε*n := by
  obtain ⟨b,hb,h⟩ := response_small he
  filter_upwards [eventually_gt_atTop 0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (96/b/ε))] with n hn h₀
  intro y hy hu w hw
  have hl := ((mem_words hy hu).mp hw).1
  have hp := gain_nonneg w
  rw [abs_mul, abs_of_nonneg hp]
  by_cases hh : height y w < b
  · have hg : gain w ≤ n := by
      calc
        _ ≤ (value n w:ℝ)*gain w := le_mul_of_one_le_left hp
          (by exact_mod_cast (value_pos hn hl))
        _ = _ := (reaches hl).2
        _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (factor_le _ _)
    rw [mul_comm ε]
    exact mul_le_mul hg (h n y hy w hh) (abs_nonneg _) (Nat.cast_nonneg _)
  have hg : gain w ≤ 1/b := by
    rw [le_div_iff₀ hb]
    apply (mul_le_mul_of_nonneg_left (le_of_not_gt hh) hp).trans
    rw [gain, normalized_weight]
    exact hu
  rw [div_lt_iff₀ he] at h₀
  exact (mul_le_mul hg (response_le n y w) (abs_nonneg _) (by positivity)).trans
    (by rw [one_div, inv_mul_eq_div, mul_comm ε]; exact h₀.le)

theorem low_terms (H : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 < y → y ≤ 1 → Single n y →
      |∑ w ∈ words n y with value n w ≤ H, gain w * response n y w| ≤ ε*n := by
  filter_upwards [one_term (show 0 < ε/((H:ℝ)+1) by positivity)] with n h
  intro y hy hu hs
  let S := (words n y).filter (fun w => value n w ≤ H)
  have hc : S.card ≤ H+1 := by
    rw [← card_range (H+1)]
    apply Finset.card_le_card_of_injOn (value n)
    · intro w hw
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hw).2)
    intro w hw v hv eq
    exact hs (value n v) w (mem_filter.mpr ⟨(mem_filter.mp hw).1,eq⟩)
      v (mem_filter.mpr ⟨(mem_filter.mp hv).1,rfl⟩)
  have hd : (S.card:ℝ) ≤ (H:ℝ)+1 := by exact_mod_cast hc
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply (Finset.sum_le_card_nsmul S _ (ε/((H:ℝ)+1)*n) (fun w hw =>
    h y hy hu w (mem_filter.mp hw).1)).trans
  rw [nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hd (by positivity)).trans
    (by rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)])

theorem uniform_error {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y : ℝ, 0 < y → y ≤ 1 → Single n y →
      |y*M y n - cStar * R y n| < ε*n := by
  obtain ⟨m,hm⟩ := (high_uniform (show 0 < ε/288 by positivity)).exists
  let H := 2^m-1
  filter_upwards [low_terms H (show 0 < ε/3 by positivity),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (144/ε))] with n hl hn
  intro y hy hu hs
  have hh := (response_bound n y (high n H y)).trans
    (mul_le_mul_of_nonneg_left (hm n (by
      have : (0:ℝ) < n := lt_trans (by positivity) hn
      exact_mod_cast this) y hy hu hs) (by norm_num))
  have hb : |meanΦ y - cStar| ≤ 48 := by
    obtain ⟨h₁,h₂⟩ := meanΦ_bound y hy hu
    obtain ⟨h₃,h₄⟩ := cStar_bounds
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ha := hl y hy hu hs
  rw [div_lt_iff₀ he] at hn
  rw [signed_error n hy hu]
  change |meanΦ y - cStar + ∑ w ∈ words n y, gain w * response n y w| < _
  rw [← sum_filter_add_sum_filter_not _ (fun w => value n w ≤ H)]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  exact lt_of_le_of_lt (add_le_add hb ((abs_add_le _ _).trans (add_le_add ha hh))) (by linarith)

theorem ceiling_error :
    Tendsto (fun n : ℕ => (M 1 n - cStar * R 1 n) / (n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [uniform_error he,eventually_gt_atTop 0] with n h hn
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    div_lt_iff₀ (by positivity)]
  simpa only [one_mul] using h 1 zero_lt_one le_rfl single_one

end
end IntegerRoots.Gap.Uniform
#print axioms IntegerRoots.Gap.Uniform.uniform_error
#print axioms IntegerRoots.Gap.Uniform.ceiling_error
