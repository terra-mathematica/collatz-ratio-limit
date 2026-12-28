import RatioLimit.Rates

/-!
The earlier level bound has one spare summable moment.
This pays for a different observable at each successive scale.
-/
namespace RL
open Filter Finset
noncomputable section

private theorem prefixLoss_moment :
    Summable (fun j : ℕ => (j:ℝ) * prefixLoss j) := by
  have a := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := (10/9:ℝ)^32 * (9/11)^18) (by rw [Real.norm_eq_abs,abs_of_pos (by positivity)]; norm_num)
  have b := summable_pow_mul_geometric_of_norm_lt_one 1
    (r := (2:ℝ)^18 * (3/4)^80) (by rw [Real.norm_eq_abs,abs_of_pos (by positivity)]; norm_num)
  have d := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left 18
  refine (((a.mul_left ((10/9:ℝ)^32)).add (b.mul_left ((2:ℝ)^36))).add d).congr ?_
  intro j
  simp only [prefixLoss,pow_one]
  have hi : (j:ℝ)*(18/(j:ℝ)^3) = 18*(1/(j:ℝ)^2) := by
    by_cases h : j = 0
    · simp [h]
    · have h' : (j:ℝ) ≠ 0 := by exact_mod_cast h
      field_simp
  rw [mul_add _ _ (18/(j:ℝ)^3), hi]
  ring

theorem cost_moment {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    Summable (fun j : ℕ => ((j:ℝ)+1) * cost A C j) := by
  have h := (summable_nat_add_iff (f := fun j : ℕ => 1/(j:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))
  have hs := (((prefixLoss_moment.add prefixLoss_summable).mul_right A).mul_left 2).add
    (h.mul_left (162*A*C))
  refine (summable_nat_add_iff 1).mp ?_
  refine ((summable_nat_add_iff 1).mpr hs).of_nonneg_of_le
    (fun n => mul_nonneg (by positivity) (cost_nonneg ha hc _)) ?_
  intro n
  let j := n+1
  have hh : j ≠ 0 := by omega
  change ((j:ℝ)+1) * cost A C j ≤
    2 * (((j:ℝ)*prefixLoss j + prefixLoss j) * A) + 162*A*C * (1/(((j+1:ℕ):ℝ)^2))
  rw [cost, ite_eq_right hh, mul_add]
  refine add_le_add (by apply le_of_eq; ring) ?_
  have hsq : Real.sqrt (1 + (j:ℝ)^4) ≤ ((j:ℝ)+1)^2 := by
    apply (Real.sqrt_le_left (sq_nonneg _)).mpr
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    nlinarith [pow_nonneg hj 3, sq_nonneg (j:ℝ)]
  have hsiz : ((80*(j+1)+1 : ℕ) : ℝ) ≤ 81*((j:ℝ)+1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold taoRate
  calc
    _ ≤ ((j:ℝ)+1)*(81*((j:ℝ)+1)*(2*((j:ℝ)+1)^2*(A*(C/((j:ℝ)+1)^6)))) := by gcongr
    _ = _ := by push_cast; field_simp; ring

theorem levelCost_moment {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    Summable (fun n : ℕ => ((n:ℝ)+1) * cost A C ((n+1)/20)) := by
  let g := fun j : ℕ => ((j:ℝ)+1) * cost A C j
  have hu : Summable (fun p : ℕ × Fin 20 => g p.1) := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (by positivity)
      (cost_nonneg ha hc _))).mpr ⟨fun _ => hasSum_fintype _ |>.summable, ?_⟩
    simp only [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (cost_moment ha hc).mul_left _
  have hg := (summable_nat_add_iff (f := fun n => g (n/20)) 1).mpr
    ((Nat.divModEquiv 20).summable_iff.mpr hu)
  refine (hg.mul_left 20).of_nonneg_of_le (fun _ => mul_nonneg (by positivity)
    (cost_nonneg ha hc _)) ?_
  intro n
  unfold g
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (cost_nonneg ha hc _)
  exact_mod_cast (show n+1 ≤ 20 * ((n+1)/20+1) by omega)
end
end RL
