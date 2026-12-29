import PositiveBlock

/-! The two error terms of the growing-block argument form a summable series. -/
namespace PositiveBlock

theorem summable_error (C K : ℝ) (hc : 0 ≤ C) (hk : 0 ≤ K) :
    Summable (fun n : ℕ => (((3 * span n : ℕ) : ℝ)+1)*(C+1)*
      (K/((n:ℝ)+1)^5 + 2*(999/1000:ℝ)^(n+1))) := by
  have p : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^3) := by
    simpa using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3))
  have g : Summable (fun n : ℕ => ((n:ℝ)+1)^2 * (999/1000:ℝ)^(n+1)) := by
    have hn : ‖(999/1000:ℝ)‖ < 1 := by norm_num [Real.norm_eq_abs]
    have b : Summable (fun n : ℕ => (n:ℝ)^2 * (999/1000:ℝ)^n) :=
      summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) (r:=999/1000) 2 hn
    have a := (summable_nat_add_iff (f:=fun n : ℕ => (n:ℝ)^2 * (999/1000:ℝ)^n) 1).mpr b
    simpa only [Nat.cast_add, Nat.cast_one] using a
  refine Summable.of_nonneg_of_le (fun _ => by positivity) ?_
    (((p.mul_left K).add (g.mul_left 2)).mul_left (3*(C+1)))
  intro n
  have h : (↑(3 * span n : ℕ) : ℝ)+1 ≤ 3*((n:ℝ)+1)^2 := by
    have hh : 2*(span n : ℝ) = n*((n:ℝ)+1) := by exact_mod_cast span_twice n
    push_cast
    nlinarith [show 0 ≤ (n:ℝ) by positivity]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ C+1)) (by positivity)).trans ?_
  apply le_of_eq
  field_simp

end PositiveBlock
