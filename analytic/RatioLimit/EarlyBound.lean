import RatioLimit.Early

/-!
Comparison of the first n digits with the Syracuse distribution.
The scalar renewal limit is used only via its epsilon-delta statement.
-/
namespace RL
open Filter Finset Cuts
open scoped Topology Classical
noncomputable section

def atomWt (n : ℕ) (x : ZMod (3^n)) (w : List ℕ) :=
  if w.length = n ∧ offset n w = x then weight w else 0

theorem atomWt_sum (n : ℕ) (x : ZMod (3^n)) : Summable (atomWt n x) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (wordSum n)
  · intro w
    unfold atomWt weight
    split <;> positivity
  intro w
  unfold atomWt wordProb weight
  split_ifs <;> first | positivity | exact le_rfl | tauto

theorem atomWt_nonneg (n : ℕ) (x : ZMod (3^n)) (w : List ℕ) : 0 ≤ atomWt n x w := by
  unfold atomWt weight
  split <;> positivity

theorem sum_error {n : ℕ} (x : ZMod (3^n)) {ε K : ℝ} (hK : 0 ≤ K)
    (f : List ℕ → ℝ) (hf : ∀ w, |f w| ≤ ε * atomWt n x w + K * tilted n w) :
    |∑' w, f w| ≤ ε * syracuse n x + K * (2*(3/16:ℝ)^n) := by
  have hs := ((atomWt_sum n x).mul_left ε).add ((tilted_sum n).mul_left K)
  have he (w : List ℕ) : ‖f w‖ ≤ ε * atomWt n x w + K * tilted n w := by
    rw [Real.norm_eq_abs]
    exact hf _
  have hn := Summable.of_nonneg_of_le (fun w => norm_nonneg (f w)) he hs
  rw [← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum he hs).trans ?_)
  rw [((atomWt_sum n x).mul_left ε).tsum_add ((tilted_sum n).mul_left K),
    tsum_mul_left, tsum_mul_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (tilted_total n) hK)

theorem early_short {n : ℕ} (x : ZMod (3^n)) (p : List ℕ → ℝ) {K : ℝ}
    (hK : 0 ≤ K) (hp : ∀ w, |p w| ≤ K * (weight w * gate n w)) :
    |∑' w, short p n x w| ≤ K * (2*(3/16:ℝ)^n) := by
  rw [← zero_add (K * _), ← zero_mul (syracuse n x)]
  apply sum_error x hK
  intro w
  rw [zero_mul,zero_add, short]
  split
  · rw [abs_zero]
    exact mul_nonneg hK (tilted_nonneg n w)
  · rename_i h
    rw [tilted,ite_eq_left (show w.length ≤ n by omega)]
    split
    · rw [abs_div,abs_of_pos (by positivity : 0 < (3:ℝ)^(n-w.length))]
      exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (hp w)
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hp w)

variable {c A ε : ℝ}

theorem scalar_gate (hw : Wren scalar c A) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (y : ℝ), 0 < y → y ≤ (1/256:ℝ)^n →
    ∀ w : List ℕ, |scalar (height y w) - c| ≤ ε + B * gate n w := by
  obtain ⟨δ,hd,hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hw.limit ε he
  have hA := hw.nonneg
  refine ⟨A / Real.sqrt δ, by positivity, ?_⟩
  intro n y hy hu w
  have hg := gate_pos n w
  have ht := height_pos hy w
  rcases lt_or_ge (height y w) δ with h|h
  · have hh := hδ (x := height y w) ht (by rw [Real.dist_eq, sub_zero,abs_of_pos ht]; exact h)
    rw [Real.dist_eq] at hh
    exact hh.le.trans (le_add_of_nonneg_right (by positivity))
  · have hs : Real.sqrt δ ≤ gate n w :=
      (Real.sqrt_le_left hg.le).mpr (h.trans (gate_height hy hu w))
    have hh := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ A / Real.sqrt δ)
    rw [div_mul_cancel₀ _ (by positivity : Real.sqrt δ ≠ 0)] at hh
    exact ((hw.bound _).trans hh).trans (le_add_of_nonneg_left he.le)

theorem early_signed {n : ℕ} (x : ZMod (3^n)) {y B : ℝ} (hy : 0 < y)
    (hu : y ≤ (1/256:ℝ)^n) (hn : 0 < n) (he : 0 < ε) (hb : 0 ≤ B)
    (h : ∀ w : List ℕ, |scalar (height y w) - c| ≤ ε + B * gate n w) :
    |cylinderMass m3 res3 (density (signed c y)) n x| ≤
      ε * syracuse n x + (B + (2+2*|c|)) * (2*(3/16:ℝ)^n) := by
  rw [cylinder_decomposition hy c n hn x, add_mul, ← add_assoc]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · unfold atoms
    apply sum_error x hb
    intro w
    have hg := gate_pos n w
    have hW : 0 ≤ weight w := by unfold weight; positivity
    by_cases hw : w.length = n
    · rw [ite_eq_left hw, wordMass,tilted,ite_eq_left hw.le]
      split
      · rename_i hx
        rw [abs_mul, abs_of_nonneg hW, atomWt, ite_eq_left ⟨hw,hx.2⟩]
        have hh := h w
        rw [height,hw] at hh
        exact (mul_le_mul_of_nonneg_left hh hW).trans_eq (by ring)
      · rw [abs_zero]
        exact add_nonneg (mul_nonneg he.le (atomWt_nonneg n x _)) (by positivity)
    · rw [ite_eq_right hw, abs_zero]
      exact add_nonneg (mul_nonneg he.le (atomWt_nonneg n x _))
        (mul_nonneg hb (tilted_nonneg n w))
  · refine early_short x _ (by positivity) ?_
    intro w
    rw [signed]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (volume_nonneg hy w),abs_of_nonneg (exit_nonneg y w)]
    have hv := volume_gate hy hu w
    have hx := mul_le_mul_of_nonneg_left (exit_gate hy hu w) (abs_nonneg c)
    exact (add_le_add hv hx).trans_eq (by ring)

theorem early_front {n : ℕ} (x : ZMod (3^n)) {y : ℝ} (hy : 0 < y)
    (hu : y ≤ (1/256:ℝ)^n) :
    |cylinderMass m3 res3 (R y) n x - syracuse n x| ≤ 4 * (2*(3/16:ℝ)^n) := by
  have ha (w : List ℕ) : 0 ≤ atomWt n x w := atomWt_nonneg n x w
  let f := fun w : List ℕ => if w.length = n then wordMass (fun _ => 1) 0 y n w x else 0
  have he (w : List ℕ) : f w = if passing y n w then atomWt n x w else 0 := by
    unfold f wordMass atomWt
    split_ifs <;> simp_all only [sub_zero,mul_one] <;> tauto
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le ?_ ?_ (atomWt_sum n x)
    · intro w; rw [he]; split <;> first | exact ha _ | exact le_rfl
    · intro w; rw [he]; split <;> first | exact le_rfl | exact ha _
  rw [front_cylinder_decomposition hy n x,add_sub_right_comm]
  change |((∑' w, f w) - ∑' w, atomWt n x w) + _| ≤ _
  rw [← hs.tsum_sub (atomWt_sum n x),show (4:ℝ) = 2+2 by norm_num,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← zero_add (2 * _), ← zero_mul (syracuse n x)]
    apply sum_error x (by norm_num)
    intro w
    rw [zero_mul,zero_add,he]
    by_cases hp : passing y n w
    · rw [ite_eq_left hp,sub_self,abs_zero]
      exact mul_nonneg (by norm_num) (tilted_nonneg n w)
    · rw [ite_eq_right hp,zero_sub,abs_neg,abs_of_nonneg (ha w)]
      have hg := le_of_not_gt (fun h => hp (gate_small hy hu w n h))
      unfold atomWt
      split
      · rename_i h
        rw [tilted,ite_eq_left h.1.le]
        have hw : 0 < weight w := by unfold weight; positivity
        nlinarith
      · exact mul_nonneg (by norm_num) (tilted_nonneg _ _)
  · apply early_short x _ (by norm_num)
    intro w
    rw [abs_of_nonneg (exit_nonneg y w)]
    exact exit_gate hy hu w

end
end RL
