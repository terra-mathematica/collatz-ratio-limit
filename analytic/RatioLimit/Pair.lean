import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
For a pair of positive gaps with total s + 2, the s + 1 splits are uniform.
A local ceiling test removes some splits. Its indicator multiplies the
conditional character *before* taking the mean over the original splits.

Tao's §7 uses cancellation on pairs of total three, i.e. s = 1. If either
of their two splits is removed the modulus of the new mean is at most 1/2.
This lets the same positive majorant control the killed process.
-/

open scoped Classical
noncomputable section
namespace RL

/-- Average over one pair with one indicator per split. -/
theorem masked_split_le_one {s : ℕ} (mask : Fin (s + 1) → Prop)
    (f : Fin (s + 1) → ℂ) (hf : ∀ t, ‖f t‖ ≤ 1) :
    ‖(∑ t, if mask t then f t else 0) / ((s : ℂ) + 1)‖ ≤ 1 := by
  rw [norm_div, ← Nat.cast_add_one, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  have h : ∀ t, ‖if mask t then f t else 0‖ ≤ (1 : ℝ) := by
    intro t
    split
    · exact hf t
    · simp
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun t _ => h t)).trans ?_)
  simp

/-- In a two-way split, keeping both terms invokes the unmasked estimate.
    Keeping at most one term gives the factor 1/2 directly. -/
theorem masked_split_le {s : ℕ} (mask : Fin (s + 1) → Prop)
    (f : Fin (s + 1) → ℂ) (M : ℝ) (hf : ∀ t, ‖f t‖ ≤ 1)
    (hm : s = 1 → 1/2 ≤ M ∧ ‖(∑ t, f t) / ((s : ℂ) + 1)‖ ≤ M)
    (ho : s ≠ 1 → M = 1) :
    ‖(∑ t, if mask t then f t else 0) / ((s : ℂ) + 1)‖ ≤ M := by
  by_cases hs : s = 1
  · subst s
    obtain ⟨hl,hu⟩ := hm rfl
    rw [Fin.sum_univ_two] at hu ⊢
    by_cases h0 : mask 0 <;> by_cases h1 : mask 1
    · simpa only [ite_eq_left h0, ite_eq_left h1] using hu
    · simp only [ite_eq_left h0, ite_eq_right h1, add_zero, Nat.cast_one, one_add_one_eq_two,
        norm_div, Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_right (hf 0) (by norm_num : (0 : ℝ) ≤ 2)).trans hl
    · simp only [ite_eq_right h0, ite_eq_left h1, zero_add, Nat.cast_one, one_add_one_eq_two,
        norm_div, Complex.norm_ofNat]
      exact (div_le_div_of_nonneg_right (hf 1) (by norm_num : (0 : ℝ) ≤ 2)).trans hl
    · simp only [ite_eq_right h0, ite_eq_right h1, add_zero, zero_div, norm_zero]
      exact le_trans (by norm_num) hl
  · rw [ho hs]
    exact masked_split_le_one mask f hf

/-- Exact averaging over all compatible pairs, allowing arbitrary split-wise
    eliminations, with no error or loss in the number of pairs. -/
theorem killed_pair_bound {j : ℕ} (s : Fin j → ℕ)
    (mask : ∀ i, Fin (s i + 1) → Prop)
    (factor : ∀ i, Fin (s i + 1) → ℂ) (M : Fin j → ℝ)
    (hf : ∀ i t, ‖factor i t‖ ≤ 1)
    (hm : ∀ i, s i = 1 → 1/2 ≤ M i ∧ ‖(∑ t, factor i t) / ((s i : ℂ) + 1)‖ ≤ M i)
    (ho : ∀ i, s i ≠ 1 → M i = 1) :
    ‖(∑ t : ∀ i, Fin (s i + 1), ∏ i, (if mask i (t i) then factor i (t i) else 0)) /
      (∏ i, ((s i : ℂ) + 1))‖ ≤ ∏ i, M i := by
  let f : ∀ i, Fin (s i + 1) → ℂ := fun i t => if mask i t then factor i t else 0
  change ‖(∑ t : ∀ i, Fin (s i + 1), ∏ i, f i (t i)) / _‖ ≤ _
  rw [← Fintype.prod_sum f, ← Finset.prod_div_distrib, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    (fun i _ => masked_split_le (mask i) (factor i) (M i) (hf i) (hm i) (ho i))

end RL
