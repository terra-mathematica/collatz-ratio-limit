import RatioLimit.Base
import RatioLimit.Prefix

/- A summable majorant for the variation of the signed density on
   successive ternary levels. Only order six is needed from Tao. -/
namespace RL
open Filter Finset
open scoped Topology
noncomputable section

def taoRate (C : ℝ) (j : ℕ) := C / ((j : ℝ) + 1)^6

def cost (A C : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 2*A else
  2 * (prefixLoss j * A) + ((80*(j+1)+1 : ℕ) : ℝ) *
    (2 * Real.sqrt (1 + (j:ℝ)^4) * (A * taoRate C j))

theorem prefixLoss_summable : Summable prefixLoss := by
  have a := summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ (10/9:ℝ)^32 * (9/11)^18)
    (by norm_num)
  have b := summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2^18 * (3/4:ℝ)^80)
    (by norm_num)
  have c := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).mul_left 18
  unfold prefixLoss
  simpa only [← mul_div_assoc, mul_one] using
    ((a.mul_left ((10/9:ℝ)^32)).add (b.mul_left ((2:ℝ)^36))).add c

theorem cost_nonneg {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (j : ℕ) :
    0 ≤ cost A C j := by
  unfold cost prefixLoss taoRate
  split <;> positivity

theorem cost_summable {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    Summable (cost A C) := by
  have h := (summable_nat_add_iff (f := fun j : ℕ => 1/(j:ℝ)^3) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide))
  have hs := ((prefixLoss_summable.mul_right A).mul_left 2).add
    (h.mul_left (162*A*C))
  refine (summable_nat_add_iff 1).mp ?_
  refine ((summable_nat_add_iff 1).mpr hs).of_nonneg_of_le
    (fun n => cost_nonneg ha hc _) ?_
  intro n
  let j := n+1
  have hh : j ≠ 0 := by omega
  change cost A C j ≤ 2 * (prefixLoss j * A) + 162*A*C * (1/(((j+1:ℕ):ℝ)^3))
  rw [cost, ite_eq_right hh]
  refine add_le_add le_rfl ?_
  have hsq : Real.sqrt (1 + (j:ℝ)^4) ≤ ((j:ℝ)+1)^2 := by
    apply (Real.sqrt_le_left (sq_nonneg _)).mpr
    have hj : 0 ≤ (j:ℝ) := Nat.cast_nonneg _
    nlinarith [pow_nonneg hj 3, sq_nonneg (j:ℝ)]
  have hsiz : ((80*(j+1)+1 : ℕ) : ℝ) ≤ 81*((j:ℝ)+1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  unfold taoRate
  calc
    _ ≤ 81*((j:ℝ)+1)*(2*((j:ℝ)+1)^2*(A*(C/((j:ℝ)+1)^6))) := by gcongr
    _ = _ := by push_cast; field_simp; ring

theorem levelCost_summable {A C : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) :
    Summable (fun n : ℕ => cost A C ((n+1)/20)) := by
  have hu : Summable (fun p : ℕ × Fin 20 => cost A C p.1) := by
    refine (summable_prod_of_nonneg (fun p => cost_nonneg ha hc p.1)).mpr
      ⟨fun _ => hasSum_fintype _ |>.summable, ?_⟩
    simp only [tsum_fintype, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (cost_summable ha hc).mul_left _
  exact (summable_nat_add_iff (f := fun n => cost A C (n/20)) 1).mpr
    ((Nat.divModEquiv 20).summable_iff.mpr hu)

end
end RL
