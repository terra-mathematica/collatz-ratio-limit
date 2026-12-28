import RatioLimit.Input
import Mathlib.Tactic.LinearCombination

/-!
Conductor reduction and the positive marked-pair estimate from Tao, §7.
At total three the two phases are 5x and 7x. A marked pair gives a
contraction q ≥ 1/2 for the ordinary mean. The same majorant works after
local killing by PairLaw. Only the unshifted conductor 3^(2*j) occurs
in the estimate proved in TaoBridge.lean.
-/

open Finset
noncomputable section
namespace RL

def reduce3 (r m : ℕ) : ZMod (3^(r+m)) →+* ZMod (3^m) :=
  ZMod.castHom (pow_dvd_pow 3 (by omega : m ≤ r+m)) _

theorem reduce3_std (r m : ℕ) (b : ZMod (3^(r+m))) :
    ZMod.stdAddChar (3^r * b) = ZMod.stdAddChar (reduce3 r m b) := by
  obtain ⟨z, rfl⟩ := ZMod.intCast_surjective b
  have hh : (((3:ℤ)^r * z : ℤ) : ZMod (3^(r+m))) = 3^r * (z : ZMod (3^(r+m))) := by
    push_cast
    rfl
  rw [← hh, map_intCast (reduce3 r m), ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, pow_add]
  push_cast
  congr 1
  field_simp

theorem two_mul_inv_ternary (m : ℕ) :
    (2:ZMod (3^m)) * (2:ZMod (3^m))⁻¹ = 1 := by
  simpa only [Nat.cast_ofNat] using ZMod.coe_mul_inv_eq_one 2
    ((by decide : Nat.Coprime 2 3).pow_right m)

theorem reduce3_inv_two (r m : ℕ) :
    reduce3 r m ((2:ZMod (3^(r+m)))⁻¹) = (2:ZMod (3^m))⁻¹ := by
  symm
  apply ZMod.inv_eq_of_mul_eq_one
  simpa only [map_mul, map_one, map_ofNat] using
    congrArg (reduce3 r m) (two_mul_inv_ternary (r+m))

/-- The suffix frequency after projection and the dyadic rescaling. -/
def suffixFreq (r m d : ℕ) (a : ZMod (3^(r+m))) : ZMod (3^m) :=
  reduce3 r m (((2:ZMod (3^(r+m)))⁻¹)^d * a)

theorem suffixFreq_primitive (r m d : ℕ) (hm : 0 < m) (a : ZMod (3^(r+m)))
    (ha : 3^(r+m-1) * a ≠ 0) : 3^(m-1) * suffixFreq r m d a ≠ 0 := by
  intro h
  let b := ((2:ZMod (3^(r+m)))⁻¹)^d * a
  have h0 : 3^r * (3^(m-1) * b) = 0 := by
    apply ZMod.injective_stdAddChar
    rw [reduce3_std, map_mul (reduce3 r m), map_pow (reduce3 r m), map_ofNat (reduce3 r m)]
    change ZMod.stdAddChar (3^(m-1)*suffixFreq r m d a) = _
    rw [h]
    simp
  apply ha
  calc
    _ = (2:ZMod (3^(r+m)))^d * (3^r * (3^(m-1) * b)) := by
      rw [show r+m-1 = r+(m-1) by omega, pow_add (3 : ZMod (3^(r+m))) r (m-1)]
      unfold b
      have hh := congrArg (fun x : ZMod (3^(r+m)) => x^d) (two_mul_inv_ternary (r+m))
      simp only [mul_pow, one_pow] at hh
      linear_combination -(3^r * 3^(m-1) * a) * hh
    _ = 0 := by rw [h0, mul_zero]

theorem taoFactor_nonneg {N : ℕ} [NeZero N] (s : ℕ) (x a : ZMod N) :
    0 ≤ taoFactor s x a := by
  unfold taoFactor
  split
  · exact le_max_of_le_right (norm_nonneg _)
  · exact zero_le_one

theorem taoFactor_le_one {N : ℕ} [NeZero N] (s : ℕ) (x a : ZMod N) :
    taoFactor s x a ≤ 1 := by
  unfold taoFactor
  split
  · apply max_le (by norm_num)
    rw [norm_div, Complex.norm_ofNat, div_le_one (by norm_num)]
    exact (norm_add_le _ _).trans (by rw [norm_stdAddChar, norm_stdAddChar]; norm_num)
  · exact le_rfl

theorem shifted_std (r m d i e : ℕ) (k a : ZMod (3^(r+m))) :
    ZMod.stdAddChar (3^(r+i) * ((2:ZMod (3^(r+m)))⁻¹)^(d+e) * k * a) =
      ZMod.stdAddChar
        (3^i * ((2:ZMod (3^m))⁻¹)^e * reduce3 r m k * suffixFreq r m d a) := by
  let t := (2:ZMod (3^(r+m)))⁻¹
  have hh : 3^(r+i) * t^(d+e) * k * a = 3^r * (3^i * t^e * k * (t^d * a)) := by
    rw [pow_add (3 : ZMod (3^(r+m))) r i, pow_add t d e]
    ring
  rw [hh, reduce3_std]
  unfold t suffixFreq
  simp only [map_mul, map_pow, map_ofNat, reduce3_inv_two]

theorem taoSum_shift (j r d : ℕ) (box : Finset (Fin j → ℕ)) (a : ZMod (3^(r+2*j))) :
    taoSum box (phaseX (r+2*j) r d) a =
      taoSum box (phaseX (2*j) 0 0) (suffixFreq r (2*j) d a) := by
  unfold taoSum
  refine sum_congr rfl ?_
  intro s _
  refine congrArg (fun t : ℝ => pairWt s * t) ?_
  refine prod_congr rfl ?_
  intro i _
  have hx (k : ZMod (3^(r+2*j))) :
      ZMod.stdAddChar (phaseX (r+2*j) r d s i * k * a) =
      ZMod.stdAddChar (phaseX (2*j) 0 0 s i * reduce3 r (2*j) k * suffixFreq r (2*j) d a) := by
    simp only [phaseX, zero_add]
    exact shifted_std r (2*j) d (2*i.val) (pairsD s (i.val+1)) k a
  simp only [taoFactor, hx, map_ofNat]

/-- At the original modulus a designated pair has total three and
    its two-way mean has norm at most q. -/
def whitePair {j : ℕ} (a : ZMod (3^(2*j))) (q : ℝ) (s : Fin j → ℕ) (i : Fin j) : Prop :=
  let x := phaseX (2*j) 0 0 s i
  s i = 1 ∧ ‖(ZMod.stdAddChar (x * 5 * a) + ZMod.stdAddChar (x * 7 * a)) / 2‖ ≤ q

/-- Positive estimate (Tao, §7, Lemma 7.2 and Proposition 7.3).
    The contraction q may be exp(-ε³). The count is for unmodified pairs.
    All finite truncations use the original probability weights. -/
def TaoMarks (C : ℝ) : Prop :=
  ∃ q : ℝ, 1/2 ≤ q ∧ q ≤ 1 ∧
    ∀ j : ℕ, 0 < j → ∀ a : ZMod (3^(2*j)), 3^(2*j-1) * a ≠ 0 →
      ∃ marked : (Fin j → ℕ) → Finset (Fin j),
        (∀ s, ∀ i ∈ marked s, whitePair a q s i) ∧
        ∀ box : Finset (Fin j → ℕ),
          ∑ s ∈ box, pairWt s * q^(marked s).card ≤ taoRate C j

theorem taoFactor_prod_le {j : ℕ} {a : ZMod (3^(2*j))} {q : ℝ} (hq : 1/2 ≤ q)
    (s : Fin j → ℕ) (W : Finset (Fin j)) (hw : ∀ i ∈ W, whitePair a q s i) :
    ∏ i, taoFactor (s i) (phaseX (2*j) 0 0 s i) a ≤ q^W.card := by
  calc
    _ ≤ ∏ i : Fin j, if i ∈ W then q else 1 := by
      apply prod_le_prod₀ (fun _ _ => taoFactor_nonneg _ _ _)
      intro i _
      split
      · rename_i hi
        obtain ⟨hs, hq'⟩ := hw i hi
        rw [taoFactor, ite_eq_left hs]
        exact max_le hq hq'
      · exact taoFactor_le_one _ _ _
    _ = _ := by
      rw [← prod_filter]
      simp

theorem taoBound_of_marks {C : ℝ} (h : TaoMarks C) : TaoBound C := by
  obtain ⟨q, hq, _, hmarks⟩ := h
  intro j r d hj box a ha
  have hp := suffixFreq_primitive r (2*j) d (by omega) a ha
  obtain ⟨W, hw, hsum⟩ := hmarks j hj (suffixFreq r (2*j) d a) hp
  rw [taoSum_shift]
  exact le_trans
    (sum_le_sum (fun s _ =>
      mul_le_mul_of_nonneg_left (taoFactor_prod_le hq s (W s) (hw s)) (pairWt_nonneg s)))
    (hsum box)

end RL
