import RatioLimit.Input
import RatioLimit.PrefixWords
import RatioLimit.Mixture
import Mathlib.Analysis.Normed.Group.Tannery

namespace RL
open Finset Cuts Filter
open scoped Topology
noncomputable section

/-- Scalar input. F is the capped mean extended by zero off (0,2/3]. -/
structure Wren (F : ℝ → ℝ) (c A : ℝ) : Prop where
  c_nonneg : 0 ≤ c
  nonneg : 0 ≤ A
  bound : ∀ t, |F t - c| ≤ A
  limit : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 c)

def weight (w : List ℕ) := (1/2:ℝ)^total w

def offset (n : ℕ) (w : List ℕ) : ZMod (3^n) :=
  numerator w * ((2:ZMod (3^n))⁻¹)^total w

theorem clear_offset (n : ℕ) (w : List ℕ) :
    (numerator w : ZMod (3^n)) = 2^(total w) * offset n w := by
  have h := ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right n)
  push_cast at h
  unfold offset
  rw [mul_left_comm, ← mul_pow, h, one_pow, mul_one]

def pay {j : ℕ} (F : ℝ → ℝ) (c y : ℝ) (n d : ℕ) (s : Fin j → ℕ) :=
  F (y * ((2:ℝ)^(d+pairsD s j) / 3^n)) - c

abbrev Masks (j : ℕ) :=
  ℕ → ∀ s : Fin j → ℕ, ∀ i, Fin (s i + 1) → Prop

def block {j : ℕ} (F : ℝ → ℝ) (c y : ℝ) (n r : ℕ)
    (S : Finset (List ℕ)) (box : Finset (Fin j → ℕ)) (mask : Masks j) :=
  mixture S total weight (offset n)
    (fun d => killedLaw box (phaseX n r d) (mask d) (pay F c y n d))

def contrast (n : ℕ) (f : ZMod (3^n) → ℝ) :=
  ∑ x, |f x - trAverage 3 (3^(n-1)) f x|

variable {F : ℝ → ℝ} {c A C : ℝ} {n r j : ℕ}
theorem high (hw : Wren F c A) (hc : 0 ≤ C) (ht : TaoBound C) (y : ℝ)
    (S : Finset (List ℕ)) (box : Finset (Fin j → ℕ)) (mask : Masks j)
    (hlen : ∀ u ∈ S, u.length = r) (hn : n = r+2*j) (hj : j = n/20) :
    contrast n (block F c y n r S box mask) ≤ cost A C j := by
  subst n
  let ν := fun d => killedLaw box (phaseX (r+2*j) r d) (mask d) (pay F c y (r+2*j) d)
  have hν (d : ℕ) : ∑ x, |ν d x| ≤ A :=
    killedLaw_l1_le _ _ _ _ hw.nonneg (fun _ _ => hw.bound _) (pairWt_sum_le box)
  have pos : ∀ u ∈ S, 0 ≤ weight u := fun u _ => by unfold weight; positivity
  obtain ⟨hm,h₁,h₂,h₃⟩ := prefix_moments S (j := j) (r := r) (by omega) (by omega) hlen
  by_cases h : j = 0
  · rw [cost, ite_eq_left h]
    refine (diff_le_twice _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine (mixture_bound S total weight _ ν pos).trans ?_
    have he : ∑ i ∈ S, weight i * A ≤ A := by
      rw [← sum_mul]
      exact mul_le_of_le_one_left hw.nonneg hm
    exact (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hν _) (pos i hi))).trans he
  rw [cost, ite_eq_right h]
  have ha := hw.nonneg
  refine mixture_high S total numerator weight (offset (r+2*j)) ν _ ha
    (by unfold taoRate; positivity) (Nat.pow_le_pow_right (by decide) (by omega)) pos
    (fun _ _ => le_rfl) hm ?_ (fun i _ => clear_offset _ i)
    (prefix_bad_mass S total numerator weight (by omega) pos h₁ h₂ h₃) hν ?_
  · intro i hi k hk hd hb
    exact spacing ((hlen i hi).trans (hlen k hk).symm) hd hb
  · intro d a hprim
    exact killedLaw_coeff_le box _ _ _ a ha (fun _ _ => hw.bound _)
      (ht j r d (by omega) box a hprim)
end
end RL
