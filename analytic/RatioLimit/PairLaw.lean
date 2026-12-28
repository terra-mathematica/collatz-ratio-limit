import RatioLimit.Pair
import RatioLimit.Spectral
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp

/-!
The distribution of a suffix in the Fourier estimate. Pair i consists of
positive gaps a,b. The index s i is their sum minus two, and t i = b - 1.
The second term of each pair in the Syracuse series has a coefficient x i
determined by the cumulative gap totals and the incoming affine factor.
The pair contributes x i * (2^b + 3). The odd-time ceiling constraints on
different pairs are independent after conditioning on s. A terminal weight
g may include arbitrary constraints on the even-time positions.
-/

open scoped Classical
open Finset
noncomputable section
namespace RL

variable {j N : ℕ} [NeZero N]

/-- Joint probability of prescribed pair totals, shifted down by two. -/
def pairWt (s : Fin j → ℕ) : ℝ := ∏ i, ((s i : ℝ) + 1) / 2 ^ (s i + 2)

theorem pairWt_nonneg (s : Fin j → ℕ) : 0 ≤ pairWt s :=
  prod_nonneg (fun _ _ => by positivity)

theorem pairWt_one_dim (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ) + 1) / 2 ^ (i + 2)) =
      1 - ((n : ℝ) + 2) / 2 ^ (n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ, show n+2 = n+1+1 from rfl, pow_succ (2 : ℝ) (n+1)]
    field_simp
    ring

theorem pairWt_sum_le (box : Finset (Fin j → ℕ)) : ∑ s ∈ box, pairWt s ≤ 1 := by
  let m (i : Fin j) := box.sup (fun s => s i)
  let grid := Fintype.piFinset (fun i : Fin j => range (m i + 1))
  have sub : box ⊆ grid := by
    intro s hs
    apply Fintype.mem_piFinset.mpr
    intro i
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun t => t i) hs))
  calc
    _ ≤ ∑ s ∈ grid, pairWt s :=
      sum_le_sum_of_subset_of_nonneg sub (fun s _ _ => pairWt_nonneg s)
    _ = ∏ i, ∑ k ∈ range (m i + 1), ((k : ℝ) + 1) / 2 ^ (k + 2) :=
      (Finset.prod_univ_sum (fun i : Fin j => range (m i + 1))
        (fun _ k => ((k : ℝ) + 1) / 2 ^ (k + 2))).symm
    _ ≤ ∏ _i : Fin j, (1 : ℝ) := by
      apply Finset.prod_le_prod₀
      · exact fun _ _ => sum_nonneg (fun _ _ => by positivity)
      · intro i _
        rw [pairWt_one_dim]
        exact sub_le_self _ (by positivity)
    _ = 1 := by simp

theorem pairWt_summable (j : ℕ) : Summable (@pairWt j) :=
  summable_of_sum_le (fun s => pairWt_nonneg s) pairWt_sum_le

/-- Exact residue at fixed pair totals, with the position of each split
    encoded by the second gap minus one. -/
def pairResidue {s : Fin j → ℕ} (x : Fin j → ZMod N)
    (t : ∀ i, Fin (s i + 1)) : ZMod N :=
  ∑ i, x i * (2 ^ ((t i).val + 1) + 3)

/-- Unrenormalized killing in the conditional uniform split law. -/
def pairAtom (s : Fin j → ℕ) (x : Fin j → ZMod N)
    (mask : ∀ i, Fin (s i + 1) → Prop) (z : ZMod N) : ℝ :=
  (∑ t : ∀ i, Fin (s i + 1),
    if ∀ i, mask i (t i) then
      (if pairResidue (s := s) x t = z then (1 : ℝ) else 0)
    else 0) / ∏ i, ((s i : ℝ) + 1)

def killedLaw (box : Finset (Fin j → ℕ)) (x : (Fin j → ℕ) → Fin j → ZMod N)
    (mask : ∀ s : Fin j → ℕ, ∀ i, Fin (s i + 1) → Prop)
    (g : (Fin j → ℕ) → ℝ) (z : ZMod N) : ℝ :=
  ∑ s ∈ box, pairWt s * (g s * pairAtom s (x s) (mask s) z)

/-- At a total-three pair the two phases are 5x and 7x. All other
    pair totals use bound one. -/
def taoFactor (s : ℕ) (x a : ZMod N) : ℝ :=
  if s = 1 then
    max (1/2) ‖(ZMod.stdAddChar (x * 5 * a) + ZMod.stdAddChar (x * 7 * a)) / 2‖
  else 1

def taoSum (box : Finset (Fin j → ℕ)) (x : (Fin j → ℕ) → Fin j → ZMod N)
    (a : ZMod N) : ℝ :=
  ∑ s ∈ box, pairWt s * ∏ i, taoFactor (s i) (x s i) a

omit [NeZero N] in
theorem pairAtom_nonneg (s : Fin j → ℕ) (x : Fin j → ZMod N)
    (mask : ∀ i, Fin (s i + 1) → Prop) (z : ZMod N) :
    0 ≤ pairAtom s x mask z := by
  refine div_nonneg (sum_nonneg ?_) (prod_nonneg (fun _ _ => by positivity))
  intro t _
  split_ifs <;> norm_num

theorem pairAtom_mass_le (s : Fin j → ℕ) (x : Fin j → ZMod N)
    (mask : ∀ i, Fin (s i + 1) → Prop) :
    ∑ z, pairAtom s x mask z ≤ 1 := by
  have hp : 0 < ∏ i, ((s i : ℝ) + 1) := prod_pos (fun _ _ => by positivity)
  unfold pairAtom
  rw [← sum_div, div_le_one hp, sum_comm]
  calc
    _ ≤ ∑ _t : ∀ i, Fin (s i + 1), (1 : ℝ) := by
      apply sum_le_sum
      intro t _
      simp only [Finset.sum_ite_irrel, Fintype.sum_ite_eq, sum_const_zero]
      split <;> norm_num
    _ = _ := by simp [Fintype.card_pi]

theorem killedLaw_l1 (box : Finset (Fin j → ℕ)) (x : (Fin j → ℕ) → Fin j → ZMod N)
    (mask : ∀ s : Fin j → ℕ, ∀ i, Fin (s i + 1) → Prop)
    (g : (Fin j → ℕ) → ℝ) :
    ∑ z, |killedLaw box x mask g z| ≤ ∑ s ∈ box, pairWt s * |g s| := by
  unfold killedLaw
  refine (sum_le_sum (fun z _ => abs_sum_le_sum_abs _ _)).trans ?_
  rw [sum_comm]
  apply sum_le_sum
  intro s _
  simp only [abs_mul, abs_of_nonneg (pairWt_nonneg s),
    abs_of_nonneg (pairAtom_nonneg s (x s) (mask s) _), ← mul_sum]
  rw [← mul_assoc]
  exact mul_le_of_le_one_right (mul_nonneg (pairWt_nonneg s) (abs_nonneg _))
    (pairAtom_mass_le s (x s) (mask s))

theorem killedLaw_l1_le (box : Finset (Fin j → ℕ)) (x : (Fin j → ℕ) → Fin j → ZMod N)
    (mask : ∀ s : Fin j → ℕ, ∀ i, Fin (s i + 1) → Prop)
    (g : (Fin j → ℕ) → ℝ) {A : ℝ} (hA : 0 ≤ A) (hg : ∀ s ∈ box, |g s| ≤ A)
    (hwt : ∑ s ∈ box, pairWt s ≤ 1) :
    ∑ z, |killedLaw box x mask g z| ≤ A := by
  refine (killedLaw_l1 box x mask g).trans ?_
  calc
    _ ≤ ∑ s ∈ box, pairWt s * A :=
      sum_le_sum (fun s hs => mul_le_mul_of_nonneg_left (hg s hs) (pairWt_nonneg s))
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_of_le_one_left hA hwt

theorem stdAddChar_sum (f : Fin j → ZMod N) :
    ZMod.stdAddChar (∑ i, f i) = ∏ i, ZMod.stdAddChar (f i) := by
  suffices ∀ b : Finset (Fin j),
      ZMod.stdAddChar (∑ i ∈ b, f i) = ∏ i ∈ b, ZMod.stdAddChar (f i) from this univ
  intro b
  induction b using Finset.induction_on with
  | empty => simp
  | @insert i b hi ih => rw [sum_insert hi, prod_insert hi, AddChar.map_add_eq_mul, ih]

/-- At fixed totals the character of the residue factors across the local splits. -/
theorem pairAtom_coeff_eq (s : Fin j → ℕ) (x : Fin j → ZMod N)
    (mask : ∀ i, Fin (s i + 1) → Prop) (a : ZMod N) :
    coeff (pairAtom s x mask) a =
      (∑ t : ∀ i, Fin (s i + 1), ∏ i, (if mask i (t i) then
         ZMod.stdAddChar (x i * (2 ^ ((t i).val + 1) + 3) * a) else 0)) /
        ∏ i, ((s i : ℂ) + 1) := by
  unfold coeff pairAtom
  simp only [Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_prod,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro t _
  rw [Finset.prod_ite_zero]
  simp only [mem_univ, forall_const]
  by_cases h : ∀ i, mask i (t i)
  · simp only [ite_eq_left h]
    rw [sum_eq_single (pairResidue (s := s) x t)]
    · simp [pairResidue, sum_mul, stdAddChar_sum]
    · intro z _ hne
      simp [Ne.symm hne]
    · simp
  · simp [h]

theorem taoFactor_three (s : ℕ) (x a : ZMod N) (hs : s = 1) :
    1/2 ≤ taoFactor s x a ∧
      ‖(∑ t : Fin (s + 1), ZMod.stdAddChar (x * (2 ^ (t.val + 1) + 3) * a)) /
        ((s : ℂ) + 1)‖ ≤ taoFactor s x a := by
  subst s
  rw [Fin.sum_univ_two]
  norm_num [taoFactor]

theorem pairAtom_coeff_le (s : Fin j → ℕ) (x : Fin j → ZMod N)
    (mask : ∀ i, Fin (s i + 1) → Prop) (a : ZMod N) :
    ‖coeff (pairAtom s x mask) a‖ ≤ ∏ i, taoFactor (s i) (x i) a := by
  rw [pairAtom_coeff_eq]
  exact killed_pair_bound s mask
    (fun i t => ZMod.stdAddChar (x i * (2 ^ (t.val + 1) + 3) * a))
    (fun i => taoFactor (s i) (x i) a)
    (fun _ _ => le_of_eq (norm_stdAddChar _))
    (fun i => taoFactor_three (s i) (x i) a)
    (fun i h => by simp [taoFactor, h])

theorem killedLaw_coeff_eq (box : Finset (Fin j → ℕ)) (x : (Fin j → ℕ) → Fin j → ZMod N)
    (mask : ∀ s : Fin j → ℕ, ∀ i, Fin (s i + 1) → Prop)
    (g : (Fin j → ℕ) → ℝ) (a : ZMod N) :
    coeff (killedLaw box x mask g) a =
      ∑ s ∈ box, (pairWt s : ℂ) * ((g s : ℂ) * coeff (pairAtom s (x s) (mask s)) a) := by
  simp only [coeff, killedLaw, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← mul_sum, ← mul_sum]

/-- The nonnegative averaged pair majorant is the sole analytic input to
    this Fourier bound. No uniformity over the masks is required of it. -/
theorem killedLaw_coeff_le (box : Finset (Fin j → ℕ)) (x : (Fin j → ℕ) → Fin j → ZMod N)
    (mask : ∀ s : Fin j → ℕ, ∀ i, Fin (s i + 1) → Prop)
    (g : (Fin j → ℕ) → ℝ) (a : ZMod N) {A T : ℝ} (hA : 0 ≤ A)
    (hg : ∀ s ∈ box, |g s| ≤ A) (ht : taoSum box x a ≤ T) :
    ‖coeff (killedLaw box x mask g) a‖ ≤ A * T := by
  rw [killedLaw_coeff_eq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht hA))
  unfold taoSum
  rw [mul_sum]
  apply sum_le_sum
  intro s hs
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (pairWt_nonneg s), mul_left_comm A]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hg s hs) (pairAtom_coeff_le s (x s) (mask s) a) (norm_nonneg _) hA)
    (pairWt_nonneg s)

end RL
