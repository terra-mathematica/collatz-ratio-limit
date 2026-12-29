import MixHigh
import GapProject

/-!
Terra Mathematica, 29 December 2026.
All total times and arbitrary deficit. The finite prefix estimate uses
the existing geometric moment. Restricting the clock in the projection
is a contraction, so summing the high-trit errors has no factor depending
on the difference of the two trit depths.
Extensive use of OpenAI's ChatGPT 6.3.
-/
namespace IntegerRoots.Gap.Mix
open Finset Filter RL Cuts Powers
open scoped Classical
noncomputable section

theorem hist_pos (n l : ℕ) (z : Trit n) :
    0 ≤ hist (increment n) n l z := by
  rw [hist_box _ _ (le_refl l)]
  refine sum_nonneg (fun _ _ => ?_)
  unfold weight
  split <;> positivity

/-- A geometric majorant, useful for late rows. -/
theorem hist_tail (n l : ℕ) :
    (∑ z, hist (increment n) n l z) ≤ (3/4:ℝ)^l * 2^n := by
  simp_rw [hist_box _ _ (le_refl l)]
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (prefix_power_sum n l (show (0:ℝ) ≤ 2/3 by norm_num) (show (0:ℝ) ≤ 2 by norm_num)
      (by norm_num)) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro w _
  by_cases hw : total w = l
  · simp only [hw, true_and, sum_ite_eq, mem_univ, ite_true, weight, ← mul_pow]
    norm_num
  simp only [hw,false_and,ite_false,sum_const_zero]
  positivity

theorem contrast_tail (n L M : ℕ) :
    (∑ l ∈ range L, contrast n (hist (increment n) n (M+l))) ≤
      8 * (3/4:ℝ)^M * 2^n := by
  have hb (l : ℕ) : contrast n (hist (increment n) n (M+l)) ≤
      2 * (3/4:ℝ)^M * 2^n * (3/4)^l := by
    refine (diff_le_twice _ _).trans ?_
    simp only [abs_of_nonneg (hist_pos _ _ _)]
    refine (mul_le_mul_of_nonneg_left (hist_tail n (M+l)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [pow_add]
    exact le_of_eq (by ring)
  refine (sum_le_sum (s:=range L) (fun l _ => hb l)).trans ?_
  rw [← mul_sum]
  have h := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  have he := h.summable.sum_le_tsum (range L) (fun _ _ => by positivity)
  rw [h.tsum_eq] at he
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- Uniform one-trit bound after summation over the exact clock. -/
theorem high_total (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 20 ≤ n → ∀ L : ℕ,
      (∑ l ∈ range L, contrast n (hist (increment n) n l)) ≤ C/((n:ℝ)+1)^A := by
  obtain ⟨C,hC,h⟩ := high_power (A+1)
  obtain ⟨D,hD,hd⟩ := loss_power A
  refine ⟨80*C+D,by positivity,?_⟩
  intro n hn L
  let f := fun l => contrast n (hist (increment n) n l)
  have hp (l) : 0 ≤ f l := sum_nonneg fun _ _ => abs_nonneg _
  have hu : (∑ l ∈ range L, f l) ≤ ∑ l ∈ range (80*n+L), f l :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun l _ _ => hp l)
  rw [sum_range_add] at hu
  refine hu.trans ?_
  rw [add_div]
  apply add_le_add
  · refine (sum_le_sum (s:=range (80*n)) (fun l _ => h n hn l)).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    push_cast
    rw [pow_succ]
    field_simp
    linarith
  · refine (contrast_tail n L (80*n)).trans (le_trans ?_ (hd n))
    unfold shortLoss
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_nonneg_of_le (by positivity)
    rw [pow_mul, mul_pow, mul_right_comm (8:ℝ), ← mul_assoc ((2:ℝ)^36)]
    gcongr <;> norm_num



def timeLift (f : ℕ → ℝ) (l : ℕ) := ∑ j ∈ range l, (1/2:ℝ)^(l-j) * f j

theorem timeLift_step (f : ℕ → ℝ) (l : ℕ) :
    2 * timeLift f (l+1) = timeLift f l + f l := by
  rw [timeLift, sum_range_succ, mul_add, mul_sum, timeLift]
  have he (j) (hj : j ∈ range l) :
      2 * ((1/2:ℝ)^(l+1-j) * f j) = (1/2)^ (l-j) * f j := by
    have := mem_range.mp hj
    rw [show l+1-j = l-j+1 by omega, pow_succ]
    ring
  rw [sum_congr rfl he, show l+1-l=1 by omega, pow_one]
  ring

theorem timeLift_contract (f : ℕ → ℝ) (hf : ∀ l, 0 ≤ f l) (L : ℕ) :
    (∑ l ∈ range L, timeLift f l) ≤ ∑ j ∈ range L, f j := by
  have he (k : ℕ) : (∑ l ∈ range k, timeLift f l) + 2 * timeLift f k =
      ∑ j ∈ range k, f j := by
    induction k with
    | zero => simp [timeLift]
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, timeLift_step, ← ih]
      ring
  rw [← he]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (sum_nonneg (fun j _ => mul_nonneg (by positivity) (hf j))))

theorem moved_contract (n L : ℕ) (u : Trit n) :
    (∑ l ∈ range L, moved (hist (increment n) (n+1) l) u) ≤
      ∑ l ∈ range L, moved (hist (increment n) n l) u := by
  let f := fun l => moved (hist (increment n) n l) u
  have hp (l) : 0 ≤ f l := sum_nonneg fun _ _ => abs_nonneg _
  apply le_trans _ (timeLift_contract f hp L)
  apply sum_le_sum
  intro l _
  have he (z : Trit n) : hist (increment n) (n+1) l z -
      hist (increment n) (n+1) l (z+u) =
      ∑ j ∈ range l, (1/2:ℝ)^(l-j) *
        (hist (increment n) n j z - hist (increment n) n j (z+u)) := by
    simp only [hist,last_shift_zero,sub_zero,mul_sub,sum_sub_distrib]
  unfold moved
  simp_rw [he]
  refine (sum_le_sum fun z _ => abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_comm]
  exact le_of_eq (by simp only [timeLift,f,moved,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (1/2:ℝ)^(_ : ℕ)),← mul_sum])


/-- Arbitrarily many deleted trits cost a summable series of errors. -/
theorem moved_series (p d L a A : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n : ℕ, p < n →
      (∑ l ∈ range L, contrast n (hist (increment n) n l)) ≤ C/((n:ℝ)+1)^(A+2)) :
    (∑ l ∈ range L, moved (hist (increment (p+d)) (p+d) l)
        (3^p*(a:Trit (p+d)))) ≤
      (2*C/((p:ℝ)+1)^A) * ∑ i ∈ range d, 1/((i:ℝ)+1)^2 := by
  induction d with
  | zero =>
    have ht := ZMod.natCast_self (3^p)
    push_cast at ht
    simp [ht,moved]
  | succ d ih =>
    let n := p+d
    let u : Trit (n+1) := 3^p*(a:Trit (n+1))
    have he : (u.cast : Trit n) = 3^p*(a:Trit n) := by
      have hd : (3:ℕ)^n ∣ 3^(n+1) := pow_dvd_pow _ (by omega)
      change ZMod.castHom hd (Trit n) _ = _
      unfold u
      rw [map_mul,map_pow,map_ofNat,map_natCast]
    have hv := sum_le_sum (s:=range L) (fun l _ => moved_step n (n+1) l u)
    simp only [sum_add_distrib,← mul_sum,he] at hv
    refine hv.trans ?_
    rw [sum_range_succ, mul_add, add_comm _ (_ * (1/_))]
    refine add_le_add ?_ ((moved_contract n L _).trans ih)
    have hn := hu (n+1) (by unfold n;omega)
    refine (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [← mul_div_assoc, div_mul_div_comm, mul_one, pow_add]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show p+1 ≤ n+1+1 by unfold n;omega)
    · apply pow_le_pow_left₀ (by positivity)
      exact_mod_cast (show d+1 ≤ n+1+1 by unfold n;omega)

/-- The absolute defect of a coset average is bounded by the largest
shift discrepancy, after summing in the clock. -/
theorem cost_from_shifts (p d L : ℕ) {K : ℝ}
    (hu : ∀ a : ℕ, (∑ l ∈ range L, moved (hist (increment (p+d)) (p+d) l)
      (3^p*(a:Trit (p+d)))) ≤ K) :
    cost (increment (p+d)) (lift p d) (p+d) L ≤ K := by
  let f := hist (increment (p+d)) (p+d)
  let N : ℝ := Fintype.card (Trit d)
  have hn : 0 < N := by unfold N; positivity
  have he (l z) : err (lift p d) (f l) z * N =
      ∑ a, (f l z - f l (z+lift p d a)) := by
    rw [err,sub_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    change f l z * N - N⁻¹ * _ * N = N * f l z - _
    rw [mul_right_comm N⁻¹ _ N,inv_mul_cancel₀ hn.ne',one_mul,mul_comm (f l z)]
  have he' (l) : defect (lift p d) (f l) * N ≤ ∑ a, moved (f l) (lift p d a) := by
    rw [defect, sum_mul]
    unfold moved
    rw [sum_comm (s:=univ) (t:=univ)]
    apply sum_le_sum
    intro z _
    rw [← abs_of_pos hn, ← abs_mul, he]
    exact abs_sum_le_sum_abs _ _
  apply le_of_mul_le_mul_right _ hn
  rw [cost,sum_mul]
  refine (sum_le_sum (s:=range L) (fun l _ => he' l)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (s:=univ) (fun a : Trit d => fun _ => hu a.val)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)


theorem full_high_total (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n L : ℕ,
      (∑ l ∈ range L, contrast n (hist (increment n) n l)) ≤ C/((n:ℝ)+1)^A := by
  obtain ⟨C,hC,h⟩ := high_total A
  refine ⟨C+8*2^20*20^A, by positivity, ?_⟩
  intro n L
  rw [add_div]
  by_cases hn : 20 ≤ n
  · exact le_add_of_le_of_nonneg (h n hn L) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have he := contrast_tail n L 0
  simp only [zero_add,pow_zero,mul_one] at he
  refine he.trans ?_
  rw [le_div_iff₀ (by positivity)]
  have hn' : (n:ℝ)+1 ≤ 20 := by exact_mod_cast (show n+1 ≤ 20 by omega)
  gcongr <;> first | omega | norm_num

theorem joint_finite (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p d L : ℕ,
      cost (increment (p+d)) (lift p d) (p+d) L ≤ C/((p:ℝ)+1)^A := by
  obtain ⟨C,hC,h⟩ := full_high_total (A+2)
  let f := fun i : ℕ => 1/((i:ℝ)+1)^2
  have hp (i) : 0 ≤ f i := by unfold f; positivity
  have hs : Summable f := by
    have hu := (summable_nat_add_iff (f := fun i : ℕ => 1/(i:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide))
    simpa only [Nat.cast_add,Nat.cast_one] using hu
  refine ⟨2*C*(∑' i, f i),mul_nonneg (by positivity) (tsum_nonneg hp),?_⟩
  intro p d L
  apply cost_from_shifts
  intro a
  refine (moved_series p d L a A hC (fun n _ => h n L)).trans ?_
  rw [mul_div_right_comm (2*C) (∑' i, f i)]
  exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range d) (fun i _ => hp i)) (by positivity)

/-- Joint mixing of the ternary Syracuse offset and the sum of all gaps.
The time l ranges over all nonnegative integers. The full modulus has
p+d trits. The averaging subgroup fixes exactly the first p trits.
The bound is uniform in the number d of higher trits.
The normalization of total variation here is the full sum of absolute
differences. Summability is included explicitly. -/
theorem joint_power (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p d : ℕ,
      Summable (fun l => defect (lift p d) (hist (increment (p+d)) (p+d) l)) ∧
      (∑' l, defect (lift p d) (hist (increment (p+d)) (p+d) l)) ≤
        C/((p:ℝ)+1)^A := by
  obtain ⟨C,hC,h⟩ := joint_finite A
  refine ⟨C,hC,?_⟩
  intro p d
  have hs := summable_of_sum_range_le
    (fun l => defect_nonneg (lift p d) (hist (increment (p+d)) (p+d) l)) (h p d)
  exact ⟨hs,hs.tsum_le_of_sum_range_le (h p d)⟩

end
end IntegerRoots.Gap.Mix



