import RatioLimit.Results

/-!
A crude uniform estimate for the first n digits when y ≤ 256^(-n).
The square root of the height is bounded by an exponential in the
total clock. Even after multiplying the error by the whole modulus,
the tilted clock sum has a geometric bound.
-/
namespace RL
open Finset Cuts
open scoped Classical
noncomputable section

def gate (n : ℕ) (w : List ℕ) := (1/16:ℝ)^n * (3/2:ℝ)^total w
def tilted (n : ℕ) (w : List ℕ) :=
  if w.length ≤ n then weight w * gate n w else 0

theorem gate_pos (n : ℕ) (w : List ℕ) : 0 < gate n w := by unfold gate; positivity
theorem tilted_nonneg (n : ℕ) (w : List ℕ) : 0 ≤ tilted n w := by
  unfold tilted gate weight
  split <;> positivity

theorem gate_height {n : ℕ} {y : ℝ} (hy : 0 < y) (hu : y ≤ (1/256:ℝ)^n)
    (w : List ℕ) : height y w ≤ (gate n w)^2 := by
  unfold height gate
  calc
    _ ≤ y * 2^total w := mul_le_mul_of_nonneg_left
          (div_le_self (by positivity) (one_le_pow₀ (by norm_num))) hy.le
    _ ≤ (1/256:ℝ)^n * ((3/2:ℝ)^2)^total w :=
      mul_le_mul hu (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity) (by positivity)
    _ = _ := by
      rw [mul_pow,← pow_mul (3/2:ℝ) 2, ← pow_mul (3/2:ℝ) (total w),
        Nat.mul_comm 2 (total w), ← pow_mul (1/16:ℝ), Nat.mul_comm n 2, pow_mul (1/16:ℝ) 2 n]
      norm_num

theorem gate_small {n : ℕ} {y : ℝ} (hy : 0 < y) (hu : y ≤ (1/256:ℝ)^n)
    (w : List ℕ) (k : ℕ) (h : gate n w < 1/2) : passing y k w := by
  induction w with
  | nil => trivial
  | cons e u ih =>
    have hl : gate n u ≤ gate n (e::u) := by
      unfold gate
      gcongr
      · norm_num
      · simp [total]
    rw [passing]
    refine ⟨ih (lt_of_le_of_lt hl h), fun _ => ?_⟩
    change height y (e::u) ≤ 2/3
    have hg := gate_pos n (e::u)
    nlinarith [gate_height hy hu (e::u)]

private theorem k_sq (k : ℕ) : k^2 ≤ 2*2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k ≤ 2
    · interval_cases k <;> decide
    rw [pow_succ 2 k]
    nlinarith

theorem volume_gate {n : ℕ} {y : ℝ} (hy : 0 < y) (hu : y ≤ (1/256:ℝ)^n)
    (w : List ℕ) : volume y w ≤ 2 * (weight w * gate n w) := by
  have ht := height_pos hy w
  have hg := gate_pos n w
  have hw : 0 < weight w := by unfold weight; positivity
  unfold volume
  split
  · rw [mul_left_comm 2]
    apply mul_le_mul_of_nonneg_left _ hw.le
    by_cases h : height y w ≤ 1
    · let k := runLength (height y w)
      have hk : (k:ℝ)^2 ≤ 2*2^k := by exact_mod_cast k_sq k
      have hh : 2^k * height y w ≤ 2 := (runLength_band ht h).2.2
      have hm : height y w * (k:ℝ)^2 ≤ 4 := by
        linarith [mul_le_mul_of_nonneg_left hk ht.le]
      have hsq : (height y w * (k:ℝ))^2 ≤ (2 * gate n w)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_left hm ht.le,gate_height hy hu w]
      exact le_of_sq_le_sq hsq (by positivity)
    · rw [runLength_zero (lt_of_not_ge h)]
      simp only [Nat.cast_zero,mul_zero]
      positivity
  · positivity

theorem exit_gate {n : ℕ} {y : ℝ} (hy : 0 < y) (hu : y ≤ (1/256:ℝ)^n)
    (w : List ℕ) : exit y w ≤ 2 * (weight w * gate n w) := by
  have hg := gate_pos n w
  have hw : 0 < weight w := by unfold weight; positivity
  unfold exit
  split
  · rename_i h
    have hx : 1/2 ≤ gate n w := by nlinarith [gate_height hy hu w,h.2.2]
    nlinarith
  · positivity

private theorem tilted_finite (S : Finset (List ℕ)) (n : ℕ) :
    ∑ w ∈ S, (if w.length ≤ n then (3/4:ℝ)^total w else 0) ≤ 2*3^n := by
  have step (k : ℕ) :
      ∑ w ∈ S, (if w.length = k then (3/4:ℝ)^total w else 0) ≤ 3^k := by
    rw [← sum_filter]
    exact prefix_power_subsum _ (fun _ hw => (mem_filter.mp hw).2)
      (by norm_num) (by norm_num) (by norm_num)
  induction n with
  | zero =>
    simp only [Nat.le_zero]
    exact (step 0).trans (by norm_num)
  | succ n ih =>
    have he (w : List ℕ) : (if w.length ≤ n+1 then (3/4:ℝ)^total w else 0) =
        (if w.length ≤ n then (3/4:ℝ)^total w else 0) +
        (if w.length = n+1 then (3/4:ℝ)^total w else 0) := by
      split_ifs <;> first | omega | simp
    simp_rw [he,sum_add_distrib]
    apply (add_le_add ih (step (n+1))).trans
    rw [pow_succ]
    linarith [show 0 ≤ (3:ℝ)^n by positivity]

theorem tilted_finite_sum (n : ℕ) (S : Finset (List ℕ)) :
    ∑ w ∈ S, tilted n w ≤ 2*(3/16:ℝ)^n := by
  have he (w : List ℕ) : tilted n w =
      (1/16:ℝ)^n * (if w.length ≤ n then (3/4:ℝ)^total w else 0) := by
    rw [tilted]
    split
    · simp only [weight,gate,mul_left_comm ((1/2:ℝ)^total w),← mul_pow]
      norm_num
    · simp
  simp_rw [he,← mul_sum]
  refine (mul_le_mul_of_nonneg_left (tilted_finite S n) (by positivity : 0 ≤ (1/16:ℝ)^n)).trans_eq ?_
  rw [mul_left_comm,← mul_pow]
  norm_num

theorem tilted_sum (n : ℕ) : Summable (tilted n) :=
  summable_of_sum_le (tilted_nonneg n) (tilted_finite_sum n)

theorem tilted_total (n : ℕ) : ∑' w, tilted n w ≤ 2*(3/16:ℝ)^n :=
  Real.tsum_le_of_sum_le (tilted_nonneg n) (tilted_finite_sum n)

end
end RL
