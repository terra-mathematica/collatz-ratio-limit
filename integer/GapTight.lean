import GapTrace

/-!
The only localization input in joint_limits is Tight, a statement about
the two centered charges on accepted gap words. This file does not
assume any limit for M, R, the ternary digit densities, or first visits.
-/

namespace IntegerRoots.Gap
open RL Cuts Filter
open scoped Topology Classical
noncomputable section

def clock (w : List ℕ) : ℕ × ℕ := (total w, w.length)

def mass (n : ℕ) (S : Finset (List ℕ)) (b : ℕ → ℝ) (p : ℕ × ℕ) : ℝ :=
  ∑ w ∈ S with clock w = p, gain w * b (label3 n w)

/-- Sum absolute values only after grouping by both clocks. -/
def variation (n : ℕ) (S : Finset (List ℕ)) : ℝ :=
  ∑ p ∈ S.image clock, (|mass n S τ p| + |mass n S δ p|)

/-- Uniform smallness at large odd counts, with the order of quantifiers
needed to obtain trace convergence. -/
def Tight (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ᶠ y : ℝ in 𝓝[>] 0,
    variation n (late n y k) ≤ ε

theorem variation_nonneg (n : ℕ) (S : Finset (List ℕ)) : 0 ≤ variation n S := by
  unfold variation
  exact Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem charge_bound (n : ℕ) (S : Finset (List ℕ)) :
    |∑ w ∈ S, gain w * δ (label3 n w)| ≤ variation n S := by
  have he : (∑ p ∈ S.image clock, mass n S δ p) = ∑ w ∈ S, gain w * δ (label3 n w) :=
    Finset.sum_image' _ (fun _ _ => rfl)
  rw [← he]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => le_add_of_nonneg_left (abs_nonneg _))

private def atHeight (y : ℝ) (p : ℕ × ℕ) := y * ((2:ℝ)^p.1 / 3^p.2)

/-- The finite signed error is bounded on any subset using grouped
variation. In particular no cardinality factor is paid for rare clocks. -/
theorem response_bound (n : ℕ) (y : ℝ) (S : Finset (List ℕ)) :
    |∑ w ∈ S, gain w * response n y w| ≤ 96 * variation n S := by
  let f := fun p => mass n S τ p * noise 1 (atHeight y p) +
    mass n S δ p * noise 2 (atHeight y p)
  have he : (∑ p ∈ S.image clock, f p) = ∑ w ∈ S, gain w * response n y w := by
    apply Finset.sum_image'
    intro w _
    unfold f
    rw [mass,mass, Finset.sum_mul,Finset.sum_mul,
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    have hh : atHeight y (clock w) = height y v := by
      rw [← (Finset.mem_filter.mp hv).2]; rfl
    rw [hh,response]
    ring
  rw [← he, variation, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro p _
  unfold f
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, mul_add, mul_comm 96, mul_comm (96:ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left (noise_bound _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (noise_bound _ _) (abs_nonneg _))

theorem fixed_digit_estimate (n k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), |R y n - digit n k| < ε + variation n (late n y k) := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    (Metric.tendsto_nhds.mp (early_exit_limit n k) ε he)] with y hy hu ha
  rw [Real.dist_eq] at ha
  rw [exit_balance n (show 0 < y from hy) hu.le,
    ← partition n y k (fun w => gain w * δ (label3 n w)), ← add_assoc,
    add_sub_right_comm]
  exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ha (charge_bound _ _))

theorem fixed_error_estimate (n k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝[>] (0:ℝ), |y*M y n - cStar * R y n| <
      ε + 96 * variation n (late n y k) := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1)),
    (Metric.tendsto_nhds.mp (early_error_limit n k) ε he)] with y hy hu ha
  rw [Real.dist_eq, sub_zero] at ha
  rw [signed_error n (show 0 < y from hy) hu.le]
  change |meanΦ y - cStar + ∑ w ∈ words n y, gain w * response n y w| < _
  rw [← partition n y k (fun w => gain w * response n y w), ← add_assoc]
  exact (abs_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ha (response_bound _ _ _))

theorem trace_estimate {n : ℕ} (ht : Tight n) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k in atTop, ∀ᶠ y in 𝓝[>] (0:ℝ), |R y n - digit n k| < ε := by
  filter_upwards [ht (ε/2) (by positivity)] with k hk
  filter_upwards [hk, fixed_digit_estimate n k (show 0 < ε/2 by positivity)] with y hy hy'
  linarith

theorem error_limit {n : ℕ} (ht : Tight n) :
    Tendsto (fun y => y*M y n - cStar * R y n) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨k,hk⟩ := (ht (ε/192) (by positivity)).exists
  filter_upwards [hk, fixed_error_estimate n k (show 0 < ε/2 by positivity)] with y hy hy'
  rw [Real.dist_eq,sub_zero]
  linarith

theorem digit_converges {n : ℕ} (ht : Tight n) :
    ∃ B, Tendsto (digit n) atTop (𝓝 B) := by
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  let S := {k : ℕ | ∀ᶠ y in 𝓝[>] (0:ℝ), |R y n - digit n k| < ε/2}
  have hs : S ∈ (atTop : Filter ℕ) := trace_estimate ht (show 0 < ε/2 by positivity)
  refine ⟨_,image_mem_map (m:=digit n) hs,?_⟩
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  change ∀ᶠ y in 𝓝[>] (0:ℝ), |R y n - digit n i| < ε/2 at hi
  change ∀ᶠ y in 𝓝[>] (0:ℝ), |R y n - digit n j| < ε/2 at hj
  obtain ⟨y,hy,hy'⟩ := (hi.and hj).exists
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hy).2,(abs_lt.mp hy').1],
    by linarith [(abs_lt.mp hy).1, (abs_lt.mp hy').2]⟩

theorem exit_converges {n : ℕ} (ht : Tight n) {B : ℝ}
    (hb : Tendsto (digit n) atTop (𝓝 B)) :
    Tendsto (fun y => R y n) (𝓝[>] (0:ℝ)) (𝓝 B) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have he' : 0 < ε/2 := by positivity
  obtain ⟨k,hk,hl⟩ := ((trace_estimate ht he').and
    (Metric.tendsto_nhds.mp hb _ he')).exists
  filter_upwards [hk] with y hy
  rw [Real.dist_eq] at hl ⊢
  have hh := abs_add_le (R y n - digit n k) (digit n k - B)
  rw [sub_add_sub_cancel] at hh
  exact hh.trans_lt (by linarith)

theorem count_converges {n : ℕ} (ht : Tight n) {B : ℝ}
    (hb : Tendsto (fun y => R y n) (𝓝[>] (0:ℝ)) (𝓝 B)) :
    Tendsto (fun y => y*M y n) (𝓝[>] (0:ℝ)) (𝓝 (cStar * B)) := by
  simpa only [sub_add_cancel,zero_add] using (error_limit ht).add (hb.const_mul cStar)

theorem joint_limits {n : ℕ} (ht : Tight n) :
    ∃ B, Tendsto (digit n) atTop (𝓝 B) ∧
      Tendsto (fun y => R y n) (𝓝[>] (0:ℝ)) (𝓝 B) ∧
      Tendsto (fun y => y*M y n) (𝓝[>] (0:ℝ)) (𝓝 (cStar * B)) := by
  obtain ⟨B,hb⟩ := digit_converges ht
  have hh := exit_converges ht hb
  exact ⟨B,hb,hh,count_converges ht hh⟩

theorem ratio_of_tight {n : ℕ} (ht : Tight n) {b : ℝ} (hb : 0 < b)
    (hl : ∀ᶠ k in atTop, b ≤ digit n k) :
    Tendsto (fun y => y*M y n / R y n) (𝓝[>] (0:ℝ)) (𝓝 cStar) := by
  obtain ⟨B,hD,hR,hM⟩ := joint_limits ht
  have hp := hb.trans_le (ge_of_tendsto hD hl)
  have h := hM.div hR hp.ne'
  rw [mul_div_cancel_right₀ _ hp.ne'] at h
  exact h

end
end IntegerRoots.Gap

