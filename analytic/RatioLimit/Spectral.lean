import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
Fourier estimate for one level of a tree. All inputs are *masses* on a
finite cyclic group. There is no factor 1/N in the convolution or the
transform. At modulus N = 3^n and translation d = 3^(n-1), the exceptional
frequencies d*a ≠ 0 are exactly those with primitive character.
-/

open Finset
open scoped ComplexConjugate

namespace RL
noncomputable section

variable {N : ℕ} [NeZero N]

def coeff (μ : ZMod N → ℝ) (a : ZMod N) : ℂ :=
  ∑ x, (μ x : ℂ) * ZMod.stdAddChar (x * a)

def conv (μ ν : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  ∑ y, μ y * ν (x - y)

theorem coeff_sub (f g : ZMod N → ℝ) (a : ZMod N) :
    coeff (fun x => f x - g x) a = coeff f a - coeff g a := by
  simp only [coeff, Complex.ofReal_sub, sub_mul, sum_sub_distrib]

theorem coeff_translate (f : ZMod N → ℝ) (d a : ZMod N) :
    coeff (fun x => f (x - d)) a = coeff f a * ZMod.stdAddChar (d * a) := by
  unfold coeff
  rw [sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.addRight d)
  intro x
  simp only [show (Equiv.addRight d) x = x + d by rfl, add_sub_cancel_right, add_mul, AddChar.map_add_eq_mul, mul_assoc]

theorem coeff_conv (μ ν : ZMod N → ℝ) (a : ZMod N) :
    coeff (conv μ ν) a = coeff μ a * coeff ν a := by
  calc
    _ = ∑ x, ∑ y, (μ y : ℂ) * ((ν (x-y) : ℂ) * ZMod.stdAddChar (x*a)) := by
      simp only [coeff, conv, Complex.ofReal_sum, sum_mul, Complex.ofReal_mul, mul_assoc]
    _ = _ := by
      rw [sum_comm]
      rw [coeff, sum_mul]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum]
      change (μ y : ℂ) * coeff (fun x => ν (x - y)) a = _
      rw [coeff_translate]
      ring

theorem norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply, Circle.norm_coe]

theorem char_orthogonality (x y : ZMod N) :
    (∑ a : ZMod N, ZMod.stdAddChar (x * a) * conj (ZMod.stdAddChar (y * a))) =
      if x = y then (N : ℂ) else 0 := by
  calc
    _ = ∑ a : ZMod N, ZMod.stdAddChar (a * (x-y)) := by
      apply sum_congr rfl
      intro a _
      rw [← Complex.inv_eq_conj (norm_stdAddChar (y*a)), ← AddChar.map_neg_eq_inv,
        ← AddChar.map_add_eq_mul, mul_comm a, sub_mul, sub_eq_add_neg]
    _ = _ := by
      rw [AddChar.sum_mulShift (x-y) (ZMod.isPrimitive_stdAddChar N), ZMod.card]
      simp [sub_eq_zero, apply_ite Nat.cast]

theorem parseval (f : ZMod N → ℝ) :
    ∑ a, ‖coeff f a‖^2 = (N : ℝ) * ∑ x, f x ^ 2 := by
  apply Complex.ofReal_injective
  calc
    _ = ∑ a, coeff f a * conj (coeff f a) := by
      simp only [Complex.ofReal_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    _ = ∑ a, ∑ x, ∑ y, (f x : ℂ) * (f y : ℂ) *
          (ZMod.stdAddChar (x * a) * conj (ZMod.stdAddChar (y * a))) := by
      apply sum_congr rfl
      intro a _
      simp only [coeff, map_sum, map_mul, Complex.conj_ofReal, sum_mul_sum]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      ring
    _ = ∑ x, ∑ y, (f x : ℂ) * (f y : ℂ) *
          (if x = y then (N : ℂ) else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      rw [← mul_sum, char_orthogonality]
    _ = _ := by
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true,
        Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_pow, mul_sum]
      apply sum_congr rfl
      intro x _
      ring

theorem spectral_dominance (f μ : ZMod N → ℝ) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hμ : ∀ x, 0 ≤ μ x)
    (hcap : ∀ x, μ x * N ≤ C) (hmass : ∑ x, μ x ≤ 1)
    (h : ∀ a, ‖coeff f a‖ ≤ ‖coeff μ a‖ * ε) :
    (∑ x, |f x|) ≤ Real.sqrt C * ε := by
  have bound : ∑ a, ‖coeff μ a‖^2 ≤ C := by
    rw [parseval, mul_sum]
    calc
      _ ≤ ∑ x, μ x * C := by
        apply sum_le_sum
        intro x _
        rw [show (N : ℝ) * μ x ^ 2 = μ x * (μ x * N) by ring]
        exact mul_le_mul_of_nonneg_left (hcap x) (hμ x)
      _ ≤ C := by rw [← sum_mul]; exact mul_le_of_le_one_left hC hmass
  apply (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg C) hε)).mp
  calc
    _ ≤ (N : ℝ) * ∑ x, f x ^ 2 := by
      simpa only [one_mul, one_pow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_one,
        sq_abs] using sum_mul_sq_le_sq_mul_sq univ (fun _ : ZMod N => (1 : ℝ)) (fun x => |f x|)
    _ = ∑ a, ‖coeff f a‖^2 := (parseval f).symm
    _ ≤ ∑ a, ‖coeff μ a‖^2 * ε^2 := by
      apply sum_le_sum
      intro a _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (h a) 2
    _ ≤ _ := by
      rw [← sum_mul, mul_pow, Real.sq_sqrt hC]
      exact mul_le_mul_of_nonneg_right bound (sq_nonneg _)

theorem conv_translation (μ ν : ZMod N → ℝ) (d : ZMod N) {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hμ : ∀ x, 0 ≤ μ x)
    (hcap : ∀ x, μ x * N ≤ C) (hmass : ∑ x, μ x ≤ 1)
    (hν : ∀ a : ZMod N, d * a ≠ 0 → ‖coeff ν a‖ ≤ ε) :
    (∑ x, |conv μ ν x - conv μ ν (x - d)|) ≤ 2 * Real.sqrt C * ε := by
  rw [show 2 * Real.sqrt C * ε = Real.sqrt C * (2 * ε) by ring]
  apply spectral_dominance (fun x => conv μ ν x - conv μ ν (x-d)) μ hC
    (mul_nonneg (by norm_num) hε) hμ hcap hmass
  intro a
  rw [coeff_sub, coeff_translate, coeff_conv, ← mul_one_sub, norm_mul, norm_mul]
  by_cases ha : d * a = 0
  · rw [ha, AddChar.map_zero_eq_one, sub_self, norm_zero, mul_zero]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hε)
  have hc : ‖1 - ZMod.stdAddChar (d*a)‖ ≤ 2 := by
    simpa only [norm_one, norm_stdAddChar, one_add_one_eq_two] using
      norm_sub_le (1 : ℂ) (ZMod.stdAddChar (d*a))
  rw [mul_assoc, mul_comm 2 ε]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hν a ha) hc (norm_nonneg _) hε) (norm_nonneg _)

/-- Uniform average of translates. When B*d = 0 and d has order B,
this is conditional expectation over the subgroup generated by d. -/
def trAverage (B : ℕ) (d : ZMod N) (f : ZMod N → ℝ) (x : ZMod N) : ℝ :=
  (∑ i : Fin B, f (x - (i.val : ZMod N) * d)) / (B : ℝ)

theorem avg_of_translations (B : ℕ) (hB : 0 < B) (d : ZMod N)
    (f : ZMod N → ℝ) {K : ℝ}
    (h : ∀ i : Fin B, (∑ x, |f x - f (x - (i.val : ZMod N)*d)|) ≤ K) :
    (∑ x, |f x - trAverage B d f x|) ≤ K := by
  have Bpos : 0 < (B : ℝ) := by exact_mod_cast hB
  have idn (x : ZMod N) : (f x - trAverage B d f x) * (B : ℝ) =
      ∑ i : Fin B, (f x - f (x - (i.val : ZMod N)*d)) := by
    rw [trAverage, sub_mul, div_mul_cancel₀ _ (ne_of_gt Bpos), sum_sub_distrib,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (f x)]
  apply le_of_mul_le_mul_right _ Bpos
  calc
    _ = ∑ x, |∑ i : Fin B, (f x - f (x - (i.val : ZMod N)*d))| := by
        simp only [← idn, abs_mul, abs_of_pos Bpos, sum_mul]
    _ ≤ ∑ x, ∑ i : Fin B, |f x - f (x - (i.val : ZMod N)*d)| := by
        exact sum_le_sum fun x _ => abs_sum_le_sum_abs _ _
    _ ≤ K * B := by
        rw [sum_comm]
        apply (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem conv_average (B : ℕ) (hB : 0 < B) (μ ν : ZMod N → ℝ) (d : ZMod N)
    {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε) (hμ : ∀ x, 0 ≤ μ x)
    (hcap : ∀ x, μ x * N ≤ C) (hmass : ∑ x, μ x ≤ 1)
    (hν : ∀ a : ZMod N, d * a ≠ 0 → ‖coeff ν a‖ ≤ ε) :
    (∑ x, |conv μ ν x - trAverage B d (conv μ ν) x|) ≤ 2 * Real.sqrt C * ε := by
  apply avg_of_translations B hB d (conv μ ν)
  intro i
  apply conv_translation μ ν _ hC hε hμ hcap hmass
  intro a ha
  apply hν a
  intro h
  exact ha (by rw [mul_assoc, h, mul_zero])

theorem norm_sum_le_sum_norm {ι α : Type*} [Fintype α] (S : Finset ι) (f : ι → α → ℝ) :
    (∑ x, |∑ i ∈ S, f i x|) ≤ ∑ i ∈ S, ∑ x, |f i x| := by
  rw [sum_comm (s := S)]
  exact sum_le_sum fun x _ => abs_sum_le_sum_abs _ _

theorem norm_conv_le (μ ν : ZMod N → ℝ) :
    (∑ x, |conv μ ν x|) ≤ (∑ x, |μ x|) * (∑ x, |ν x|) := by
  apply (norm_sum_le_sum_norm univ (fun y x => μ y * ν (x-y))).trans_eq
  rw [sum_mul]
  apply sum_congr rfl
  intro y _
  simp only [abs_mul, ← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight (-y)) _ _ (fun x => by
    change |ν (x-y)| = |ν (x + -y)|
    rw [sub_eq_add_neg])

theorem sum_conv_average (B : ℕ) (hB : 0 < B) (d : ZMod N)
    (S : Finset ℕ) (μ ν : ℕ → ZMod N → ℝ) (f : ZMod N → ℝ)
    {C ε δ : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hμ : ∀ i ∈ S, ∀ x, 0 ≤ μ i x)
    (hcap : ∀ i ∈ S, ∀ x, μ i x * N ≤ C)
    (hmass : ∀ i ∈ S, ∑ x, μ i x ≤ 1)
    (hν : ∀ i ∈ S, ∀ a : ZMod N, d * a ≠ 0 → ‖coeff (ν i) a‖ ≤ ε)
    (herr : (∑ x, |f x - ∑ i ∈ S, conv (μ i) (ν i) x|) ≤ δ) :
    (∑ x, |f x - trAverage B d f x|) ≤ 2 * δ + (S.card : ℝ) * (2 * Real.sqrt C * ε) := by
  apply avg_of_translations B hB d f
  intro j
  let t := (j.val : ZMod N) * d
  let g (x : ZMod N) := ∑ i ∈ S, conv (μ i) (ν i) x
  have he : (∑ x, |f x - g x|) ≤ δ := herr
  have he' : (∑ x, |f (x-t) - g (x-t)|) ≤ δ := by
    have e : (∑ x, |f (x-t) - g (x-t)|) = ∑ x, |f x - g x| :=
      Fintype.sum_equiv (Equiv.addRight (-t)) _ _ (fun x => by
        change |f (x-t) - g (x-t)| = |f (x + -t) - g (x + -t)|
        rw [sub_eq_add_neg x t])
    rw [e]
    exact he
  have main : (∑ x, |g x - g (x-t)|) ≤ (S.card : ℝ) * (2 * Real.sqrt C * ε) := by
    simp only [g, ← sum_sub_distrib]
    apply (norm_sum_le_sum_norm S
      (fun i x => conv (μ i) (ν i) x - conv (μ i) (ν i) (x-t))).trans
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro i hi
    apply conv_translation (μ i) (ν i) t hC hε (hμ i hi) (hcap i hi) (hmass i hi)
    intro a ha
    apply hν i hi a
    intro h
    exact ha (by rw [show t = (j.val : ZMod N) * d from rfl, mul_assoc, h, mul_zero])
  calc
    _ ≤ ∑ x, (|f x - g x| + |f (x-t) - g (x-t)| + |g x - g (x-t)|) := by
      apply sum_le_sum
      intro x _
      change |f x - f (x-t)| ≤ _
      rw [show f x - f (x-t) = (f x - g x - (f (x-t) - g (x-t))) + (g x - g (x-t)) by ring]
      exact (abs_add_le _ _).trans (add_le_add_left (abs_sub _ _) _)
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, two_mul δ]
      exact add_le_add (add_le_add he he') main

end
end RL
