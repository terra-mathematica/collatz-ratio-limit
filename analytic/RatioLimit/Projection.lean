import RatioLimit.Tails
import RatioLimit.VolumeSum
import RatioLimit.PrefixExitSum
import RatioLimit.HaarWords

namespace RL
open MeasureTheory Finset
open scoped Classical
noncomputable section

def short (p : List ℕ → ℝ) (n : ℕ) (x : ZMod (3^n)) (w : List ℕ) :=
  if n ≤ w.length then 0 else
    if (x.cast : ZMod (3^w.length)) = offset w.length w then p w / (3:ℝ)^(n-w.length) else 0

theorem short_sum {p : List ℕ → ℝ} (hp : Summable p) (n : ℕ) (x : ZMod (3^n)) :
    Summable (short p n x) := by
  apply Summable.of_norm_bounded hp.abs
  intro w
  rw [Real.norm_eq_abs]
  unfold short
  split_ifs
  · simp
  · rw [abs_div, abs_of_pos (by positivity : 0 < (3:ℝ)^(n-w.length))]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
  · simp

theorem short_translate (p : List ℕ → ℝ) (n : ℕ) (x : ZMod (3^(n+1)))
    (i : Fin 3) (w : List ℕ) :
    short p (n+1) (x - (i.val : ZMod (3^(n+1))) * 3^n) w = short p (n+1) x w := by
  by_cases h : n+1 ≤ w.length
  · simp [short,h]
  have hl : w.length ≤ n := by omega
  let f := ZMod.castHom (pow_dvd_pow 3 (show w.length ≤ n+1 by omega)) (ZMod (3^w.length))
  have hz : (3:ZMod (3^w.length))^n = 0 := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
    have hm := ZMod.natCast_self (3^w.length)
    push_cast at hm
    rw [hk,pow_add,hm,zero_mul]
  have he : f (x - i.val * 3^n) = f x := by rw [map_sub,map_mul,map_pow,map_ofNat,hz,mul_zero,sub_zero]
  simp only [f,ZMod.castHom_apply] at he
  simp only [short,he]

theorem signed_sum {y : ℝ} (hy : 0 < y) (c : ℝ) : Summable (signed c y) :=
  (volume_sum hy).sub ((exit_sum hy).summable.mul_left c)

theorem cylinder_decomposition {y : ℝ} (hy : 0 < y) (c : ℝ)
    (n : ℕ) (hn : 0 < n) (x : ZMod (3^n)) :
    cylinderMass m3 res3 (density (signed c y)) n x =
      atoms scalar c y n x + ∑' w, short (signed c y) n x w := by
  rw [density_cylinder _ (signed_sum hy c), ← long_atoms (fun _ h => exit_sum h) hy c
    (volume_sum hy) n hn x, ← (long_sum (signed_sum hy c) n x).tsum_add
      (short_sum (signed_sum hy c) n x)]
  apply tsum_congr
  intro w
  simp only [long,short]
  split <;> simp

/-- All shorter contributions are constant on the three children.
The last, possibly rejected, gap belongs in the long part. -/
theorem projection_identity {y : ℝ} (hy : 0 < y) (c : ℝ) (n : ℕ) :
    levelError (cylinderMass m3 res3 (density (signed c y))) n =
      contrast (n+1) (atoms scalar c y (n+1)) := by
  unfold levelError contrast
  refine sum_congr rfl ?_
  intro x _
  simp only [trAverage, Nat.add_sub_cancel, cylinder_decomposition hy c (n+1) (by omega),
    short_translate, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  congr 1
  ring

end
end RL
