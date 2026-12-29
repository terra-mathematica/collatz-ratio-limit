import GapBalance

/-!
Two centered trit charges for the full multiplicity error, including cycles.
The kernels tend to zero by the released RL scalar theorem.
-/

namespace IntegerRoots.Gap
open RL Cuts Filter
open scoped Topology Classical
noncomputable section

def kernel (z : ℕ) (h : ℝ) (e : ℕ) : ℝ :=
  (gate z e - 1) * (prob e * (scalar (childHeight h e) - cStar))

def noise (z : ℕ) (h : ℝ) : ℝ := ∑' e, kernel z h e

theorem scalar_error_abs (x : ℝ) : |scalar x - cStar| ≤ 48 := by
  obtain ⟨hl,hh⟩ := cStar_bounds
  rw [scalar]
  split
  · rename_i h
    have hm : meanΦ x = ∑' w, volume x w := by
      rw [meanΦ,volume_density,density_integral _ (volume_sum h.1)]
    rw [← hm]
    obtain ⟨ha,hb⟩ := meanΦ_bound _ h.1 (by linarith [h.2])
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem kernel_bound (z : ℕ) (h : ℝ) (e : ℕ) : ‖kernel z h e‖ ≤ 96 * prob e := by
  have hp : 0 ≤ prob e := by unfold prob; positivity
  have hz : |gate z e - 1| ≤ 2 := by unfold gate; split <;> norm_num
  rw [kernel, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul hz (mul_le_mul_of_nonneg_left (scalar_error_abs _) hp)
    (by positivity) (by norm_num)).trans (by linarith)

theorem kernel_summable (z : ℕ) (h : ℝ) : Summable (kernel z h) :=
  Summable.of_norm_bounded (prob_sum.summable.mul_left 96) (kernel_bound z h)

theorem noise_bound (z : ℕ) (h : ℝ) : |noise z h| ≤ 96 := by
  have hs := (kernel_summable z h).norm
  rw [noise, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (kernel_bound z h) (prob_sum.summable.mul_left 96)).trans
      (by rw [tsum_mul_left, prob_sum.tsum_eq, mul_one]))

theorem right_scale {a : ℝ} (ha : 0 < a) :
    Tendsto (fun u : ℝ => u*a) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).mul_const a
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact mul_pos (show 0 < x from hx) ha

theorem noise_limit (z : ℕ) : Tendsto (noise z) (𝓝[>] 0) (𝓝 0) := by
  have hc : ∀ e, Tendsto (fun h => childHeight h e) (𝓝[>] 0) (𝓝[>] 0) := by
    intro e
    have he : (fun h => childHeight h e) = (fun h : ℝ => h*(2^(e+1)/3)) := by
      funext h
      rw [childHeight]; ring
    rw [he]
    exact right_scale (by positivity)
  have he : ∀ e, Tendsto (fun h => kernel z h e) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    intro e
    obtain ⟨_, hw⟩ := wren_bound wren_mean
    have hf := (((hw.limit.comp (hc e)).sub_const cStar).const_mul
      (prob e)).const_mul (gate z e-1)
    simpa [kernel,Function.comp_def] using hf
  have ht := tendsto_tsum_of_dominated_convergence (f:=kernel z) (g:=fun _ => (0:ℝ))
    (prob_sum.summable.mul_left 96) he (Eventually.of_forall (kernel_bound z))
  unfold noise
  simpa using ht

theorem noise_eq_bias (z : ℕ) (h : ℝ) :
    noise z h = bias scalar z h - cStar * δ z := by
  let c := fun x => scalar x - cStar
  have hs : ∀ x, |scalar x| ≤ 54 := by
    intro x
    obtain ⟨ha,hb⟩ := abs_le.mp (scalar_error_abs x)
    exact abs_le.mpr ⟨by linarith [cStar_bounds.1], by linarith [cStar_bounds.2]⟩
  have hb : Summable (fun e => prob e * scalar (childHeight h e)) := by
    apply Summable.of_norm_bounded (prob_sum.summable.mul_right 54)
    intro e
    have hp : 0 ≤ prob e := by unfold prob; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hs _) hp
  have hc : Summable (fun e => prob e * c (childHeight h e)) := by
    apply Summable.of_norm_bounded (prob_sum.summable.mul_right 48)
    intro e
    have hp : 0 ≤ prob e := by unfold prob; positivity
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (scalar_error_abs _) hp
  have hh : noise z h = score c z h - base c h := by
    rw [score,base, ← (score_summable scalar_error_abs z h).tsum_sub hc]
    apply tsum_congr
    intro e
    simp only [c,kernel]
    ring
  have hd : score c z h = score scalar z h - cStar * score one z h := by
    rw [score,score,score, ← tsum_mul_left,
      ← (score_summable hs z h).tsum_sub
         ((score_summable (f:=one) (B:=1) (by simp [one]) z h).mul_left cStar)]
    apply tsum_congr
    intro e
    simp only [one,c]; ring
  have hi : base c h = base scalar h - cStar := by
    rw [base,base,show cStar = cStar * ∑' e, prob e by rw [prob_sum.tsum_eq,mul_one],
      ← tsum_mul_left, ← hb.tsum_sub (prob_sum.summable.mul_left cStar)]
    apply tsum_congr
    intro e
    simp only [c]; ring
  rw [hh,hd,hi,score_one,bias]; ring

private theorem gates_three (e : ℕ) : gate 0 e + gate 1 e + gate 2 e = 3 := by
  induction e using Nat.twoStepInduction with
  | zero => norm_num [gate,Front.admissible]
  | one => norm_num [gate,Front.admissible]
  | more n hn _ => simpa only [gate_period] using hn

theorem noise_centered (h : ℝ) : noise 0 h + noise 1 h + noise 2 h = 0 := by
  unfold noise
  rw [← (kernel_summable 0 h).tsum_add (kernel_summable 1 h),
    ← ((kernel_summable 0 h).add (kernel_summable 1 h)).tsum_add (kernel_summable 2 h)]
  have hh : ∀ e, kernel 0 h e + kernel 1 h e + kernel 2 h e = 0 := by
    intro e
    simp only [kernel]
    linear_combination (prob e * (scalar (childHeight h e) - cStar)) * (gates_three e)
  simp only [hh, tsum_zero]

theorem noise_split (z : ℕ) (h : ℝ) :
    noise z h = τ z * noise 1 h + δ z * noise 2 h := by
  have hm : noise z h = noise (z%3) h := by
    apply tsum_congr
    intro e
    have hg : gate z e = gate (z%3) e := by
      unfold gate Front.admissible
      rw [Nat.mul_mod, Nat.mul_mod (2^(e+1)) (z%3) 3, Nat.mod_mod]
    simp only [kernel,hg]
  rw [hm,τ,δ]
  have ht : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases ht with ht|ht|ht
  · norm_num [ht]
    linarith [noise_centered h]
  · norm_num [ht]
  · norm_num [ht]

theorem signed_error (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    y * M y n - cStar * R y n = meanΦ y - cStar +
     ∑ w ∈ words n y, gain w * (τ (label3 n w) * noise 1 (height y w) +
       δ (label3 n w) * noise 2 (height y w)) := by
  rw [count_balance n hy hu,exit_balance n hy hu, mul_add, mul_one,
    Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  rw [← noise_split, noise_eq_bias]
  ring

end
end IntegerRoots.Gap

