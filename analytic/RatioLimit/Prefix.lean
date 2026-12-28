import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- Quantitative estimates for the initial 18j+r gaps of a word of length 20j+r, 0 ≤ r < 20.
   The integer numerator is b = 2^d B, with d the total of the gaps.
   Finite subfamilies may include any additional survival restrictions. -/
namespace RL
open Finset

def prefixGood (j d b : ℕ) : Prop :=
  32*(j+1) ≤ d ∧ d ≤ 80*(j+1) ∧ b ≤ 2^d*j^4

instance (j d b : ℕ) : Decidable (prefixGood j d b) := by
  unfold prefixGood
  infer_instance

noncomputable def prefixLoss (j : ℕ) : ℝ :=
  (10/9:ℝ)^32 * ((10/9:ℝ)^32 * (9/11)^18)^j +
  (2:ℝ)^36 * (2^18 * (3/4)^80)^j + 18/(j:ℝ)^3

private theorem prefix_markov {j d b : ℕ} (hj : 1 ≤ j) :
    (if ¬prefixGood j d b then (1:ℝ) else 0) ≤
    (9/10:ℝ)^d * (10/9)^(32*(j+1)) +
    (4/3:ℝ)^d * (3/4)^(80*(j+1)) + (b / (2:ℝ)^d) * ((j:ℝ)^4)⁻¹ := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  split
  · rename_i h
    unfold prefixGood at h
    by_cases h₁ : 32*(j+1) ≤ d
    · by_cases h₂ : d ≤ 80*(j+1)
      · have hb : (2:ℝ)^d * j^4 ≤ b := by
          exact_mod_cast le_of_not_ge (fun h₃ => h ⟨h₁,h₂,h₃⟩)
        apply le_add_of_nonneg_of_le (by positivity)
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, le_div_iff₀ (by positivity), mul_comm]
        exact hb
      · apply le_add_of_le_of_nonneg _ (by positivity)
        apply le_add_of_nonneg_of_le (by positivity)
        have h₃ := pow_le_pow_right₀ (show (1:ℝ) ≤ 4/3 by norm_num) (le_of_not_ge h₂)
        calc
          (1:ℝ) = (4/3:ℝ)^(80*(j+1))*(3/4)^(80*(j+1)) := by
            rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_le_of_nonneg _ (by positivity)
      have h₃ := pow_le_pow_of_le_one (show (0:ℝ) ≤ 9/10 by norm_num)
        (by norm_num) (le_of_not_ge h₁)
      calc
        (1:ℝ) = (9/10:ℝ)^(32*(j+1))*(10/9)^(32*(j+1)) := by
          rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
  · positivity

theorem prefix_bad_mass {ι : Type*} (S : Finset ι) (d b : ι → ℕ) (w : ι → ℝ)
    {j : ℕ} (hj : 1 ≤ j) (hw : ∀ i ∈ S, 0 ≤ w i)
    (hlo : ∑ i ∈ S, w i * (9/10:ℝ)^(d i) ≤ (9/11:ℝ)^(18*j))
    (hhi : ∑ i ∈ S, w i * (4/3:ℝ)^(d i) ≤ (2:ℝ)^(18*(j+2)))
    (hnum : ∑ i ∈ S, w i * ((b i : ℝ)/2^(d i)) ≤ 6*((j:ℝ)+2)) :
    ∑ i ∈ S.filter (fun i => ¬prefixGood j (d i) (b i)), w i ≤ prefixLoss j := by
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ i ∈ S, (w i * (9/10:ℝ)^(d i) * (10/9)^(32*(j+1)) +
            w i * (4/3:ℝ)^(d i) * (3/4)^(80*(j+1)) +
            w i * ((b i:ℝ)/2^(d i)) * ((j:ℝ)^4)⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (prefix_markov (d := d i) (b := b i) hj) (hw i hi)
      simpa only [mul_add, ← mul_assoc, mul_ite, mul_one, mul_zero] using h
    _ ≤ (9/11:ℝ)^(18*j) * (10/9)^(32*(j+1)) +
        (2:ℝ)^(18*(j+2)) * (3/4)^(80*(j+1)) + 6*((j:ℝ)+2) * ((j:ℝ)^4)⁻¹ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hlo (by positivity))
        (mul_le_mul_of_nonneg_right hhi (by positivity)))
        (mul_le_mul_of_nonneg_right hnum (by positivity))
    _ ≤ _ := by
      have hj' : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
      unfold prefixLoss
      apply add_le_add
      · apply add_le_add
        · rw [mul_pow, pow_mul, pow_mul, pow_succ]
          exact le_of_eq (by ring)
        · have step := pow_le_pow_of_le_one (show (0:ℝ) ≤ 3/4 by norm_num)
            (by norm_num) (show 80*j ≤ 80*(j+1) by omega)
          refine le_trans (mul_le_mul_of_nonneg_left step
            (show 0 ≤ (2:ℝ)^(18*(j+2)) by positivity)) ?_
          rw [mul_pow, show 18*(j+2) = 18*j+36 by omega, pow_add,
            pow_mul (2:ℝ) 18 j,pow_mul (3/4:ℝ) 80 j]
          exact le_of_eq (by ring)
      · rw [← div_eq_mul_inv]
        field_simp
        have hj1 : (1:ℝ) ≤ j := by exact_mod_cast hj
        linarith

private theorem prefix_spacing {ι : Type*} (S : Finset ι) (b : ι → ℕ)
    {N B : ℕ} (hinj : Set.InjOn b ↑S) (hB : ∀ i ∈ S, b i ≤ B)
    (hz : ∀ i ∈ S, ∀ k ∈ S, b i % N = b k % N) : S.card*N ≤ B + N := by
  have hc : S.card ≤ (Finset.range (B/N+1)).card := by
    apply Finset.card_le_card_of_injOn (fun i => b i/N)
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hB i hi)))
    · intro i hi k hk he
      apply hinj hi hk
      have eq := hz i hi k hk
      change b i/N = b k/N at he
      calc
        b i = N * (b i/N) + (b i % N) := (Nat.div_add_mod _ _).symm
        _ = N * (b k/N) + (b k % N) := by rw [he,eq]
        _ = b k := Nat.div_add_mod _ _
  rw [Finset.card_range] at hc
  refine le_trans (Nat.mul_le_mul_right N hc) ?_
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem prefix_slice {ι : Type*} (S : Finset ι) (b : ι → ℕ) (w : ι → ℝ)
    {j d N : ℕ} (hN : N ≤ 3^(20*(j+1))) (x : ZMod N) (hinj : Set.InjOn b ↑S)
    (hgood : ∀ i ∈ S, prefixGood j d (b i)) (hw : ∀ i ∈ S, w i ≤ (1/2:ℝ)^d)
    (hz : ∀ i ∈ S, (b i : ZMod N) = 2^d*x) :
    (∑ i ∈ S, w i) * (N:ℝ) ≤ 1 + (j:ℝ)^4 := by
  rcases S.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h, Finset.sum_empty, zero_mul]
    positivity
  have hd : N ≤ (2:ℕ)^d := by
    refine hN.trans ?_
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (hgood k hk).1)
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) (j+1)
  have hp := prefix_spacing S b (N := N) hinj
    (B := 2^d*j^4) (fun i hi => (hgood i hi).2.2)
    (fun i hi l hl => (ZMod.natCast_eq_natCast_iff' _ _ _).mp ((hz i hi).trans (hz l hl).symm))
  have hc : (S.card:ℝ) * (N:ℝ) ≤ (2:ℝ)^d * (j:ℝ)^4 + (2:ℝ)^d := by
    exact_mod_cast hp.trans (Nat.add_le_add_left hd _)
  have sw := Finset.sum_le_card_nsmul S w ((1/2:ℝ)^d) hw
  rw [nsmul_eq_mul] at sw
  calc
    _ ≤ ((S.card:ℝ) * (1/2:ℝ)^d) * (N:ℝ) :=
      mul_le_mul_of_nonneg_right sw (by positivity)
    _ = ((S.card:ℝ) * (N:ℝ)) * (1/2:ℝ)^d := by ring
    _ ≤ ((2:ℝ)^d * (j:ℝ)^4 + (2:ℝ)^d) * (1/2:ℝ)^d :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 1 + (j:ℝ)^4 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      field_simp
      ring

end RL
