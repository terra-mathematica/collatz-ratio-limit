import RatioLimit.PrefixWords
import RatioLimit.Base

/- Exponential control of survival at fixed scale. Rational constants
   suffice: cube first, using 3^3 ≤ 2^5 and (10/9)^5 ≤ (6/5)^3. -/
namespace RL
open Cuts Filter
open scoped Topology
noncomputable section

theorem dyadic_lower {y : ℝ} (hy : 0 < y) : ∃ h : ℕ, 1 ≤ 2^h*y := by
  obtain ⟨h,hh⟩ := pow_unbounded_of_one_lt (1/y) (show (1:ℝ) < 2 by norm_num)
  exact ⟨h,(div_lt_iff₀ hy).mp hh |>.le⟩

private theorem prefix_survival_factor {n h d : ℕ} {y : ℝ}
    (hy : 1 ≤ 2^h*y) (hs : 2^d*y ≤ 3^n) :
    (10/9:ℝ)^d ≤ (10/9:ℝ)^h * (6/5)^n := by
  have ht : (2:ℝ)^d ≤ 2^h*3^n := by
    calc
      _ = 2^d*1 := by rw [mul_one]
      _ ≤ 2^d*(2^h*y) := mul_le_mul_of_nonneg_left hy (by positivity)
      _ = 2^h*(2^d*y) := mul_left_comm _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  have he : d*3 ≤ h*3 + 5*n := by
    apply (pow_le_pow_iff_right₀ (show (1:ℝ) < 2 by norm_num)).mp
    rw [pow_add, pow_mul, pow_mul, pow_mul]
    refine le_trans (pow_le_pow_left₀ (by positivity) ht 3) ?_
    rw [mul_pow, ← pow_mul (3:ℝ), Nat.mul_comm n 3, pow_mul (3:ℝ)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show (3:ℕ) ≠ 0 by decide)).mp
  rw [← pow_mul, mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm n 3]
  refine le_trans (pow_le_pow_right₀ (by norm_num) he) ?_
  rw [pow_add, pow_mul _ 5 n, pow_mul _ 3 n]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)

/-- Any finite family of surviving prefixes; additional restrictions are allowed. -/
theorem prefix_survival_bound {n h : ℕ} {y : ℝ} (hy : 1 ≤ 2^h*y)
    (S : Finset (List ℕ)) (hlen : ∀ l ∈ S, l.length = n)
    (hs : ∀ l ∈ S, 2^(total l)*y ≤ 3^n) :
    ∑ l ∈ S, (1/2:ℝ)^(total l) ≤ (10/9:ℝ)^h * (54/55)^n := by
  have hb := prefix_power_subsum S hlen (show (0:ℝ) ≤ 9/20 by norm_num)
    (show (0:ℝ) ≤ 9/11 by norm_num) (by norm_num)
  calc
    _ ≤ ∑ l ∈ S, (9/20:ℝ)^(total l)*((10/9)^h*(6/5)^n) := by
      apply Finset.sum_le_sum
      intro l hl
      have hf := prefix_survival_factor hy (hs l hl)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (show 0 ≤ (9/20:ℝ)^(total l)
        by positivity))
      rw [← mul_pow]
      norm_num
    _ ≤ (9/11:ℝ)^n * ((10/9)^h * (6/5)^n) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by
      rw [mul_left_comm, ← mul_pow]
      norm_num

/-- The survival event may use all intermediate heights. Only its endpoint
    implication is needed here. -/
def survivalTerm (P : List ℕ → Prop) [DecidablePred P] (n : ℕ)
    (i : {l : List ℕ // l.length = n}) : ℝ :=
  if P i.val then (1/2:ℝ)^total i.val else 0

theorem prefix_survival_tsum {n h : ℕ} {y : ℝ} (hy : 1 ≤ 2^h*y)
    (P : List ℕ → Prop) [DecidablePred P]
    (hs : ∀ l : List ℕ, l.length = n → P l → 2^(total l)*y ≤ 3^n) :
    Summable (survivalTerm P n) ∧
    ∑' i, survivalTerm P n i ≤ (10/9:ℝ)^h * (54/55)^n := by
  have hf : ∀ S : Finset {l : List ℕ // l.length = n},
      ∑ i ∈ S, survivalTerm P n i ≤ (10/9:ℝ)^h * (54/55)^n := by
    intro S
    let f := Function.Embedding.subtype (fun l : List ℕ => l.length = n)
    have hl : ∀ l ∈ S.map f, l.length = n := by
      intro l hl
      obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hl
      exact w.property
    have h := prefix_survival_bound hy ((S.map f).filter P)
      (fun l h => hl l (Finset.mem_filter.mp h).1)
      (fun l h => hs l (hl l (Finset.mem_filter.mp h).1) (Finset.mem_filter.mp h).2)
    rw [Finset.sum_filter, Finset.sum_map] at h
    exact h
  have hx : Summable (survivalTerm P n) := by
    apply summable_of_sum_le _ hf
    intro i
    change 0 ≤ survivalTerm P n i
    unfold survivalTerm
    split <;> positivity
  exact ⟨hx,hx.tsum_le_of_sum_le hf⟩

theorem prefix_survival_limit {y : ℝ} (hy : 0 < y)
    (P : List ℕ → Prop) [DecidablePred P]
    (hs : ∀ l : List ℕ, P l → 2^(total l)*y ≤ 3^l.length) :
    Tendsto (fun n => ∑' i, survivalTerm P n i) atTop (𝓝 0) := by
  obtain ⟨h,hh⟩ := dyadic_lower hy
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 54/55 by norm_num) (by norm_num)).const_mul ((10/9:ℝ)^h)
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro n
    exact tsum_nonneg fun i => by unfold survivalTerm; split <;> positivity
  · intro n
    exact (prefix_survival_tsum (n := n) hh P (by rintro l rfl; exact hs l)).2

end
end RL
