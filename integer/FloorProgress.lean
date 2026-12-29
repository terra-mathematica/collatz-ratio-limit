import FloorBound
import PositiveBlock
import MixDigit

/-!
Selected subdensities on successively longer prefixes. The consecutive
blocks have lengths 1,2,...,n. A change to the (n+1)-st subdensity has
one cost for the additional restriction and one for the finer modulus.
-/
namespace IntegerRoots.Gap.Floor
open RL Cuts Finset PositiveBlock Filter
open scoped Classical Topology
noncomputable section

def H (n : ℕ) := act (chain n) (D n)

theorem chain_len (n : ℕ) (w : List ℕ) (hw : w ∈ chain n) : w.length = span n :=
  (chain_bounds hw).1

theorem good_len (n : ℕ) (w : List ℕ) (hw : w ∈ good n) : w.length = n :=
  (mem_good.mp hw).1

theorem H_le (n x : ℕ) : H n x ≤ D (span n+n) x :=
  act_le (chain_len n) n x

theorem H_period (n : ℕ) : Period (span n+n) (H n) :=
  act_period (chain_len n) (D_period n)

theorem H_large : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, ∃ y : ℕ, c ≤ H n y := by
  obtain ⟨c,hc,h⟩ := chain_weight
  refine ⟨c,hc,fun n => ?_⟩
  by_contra! hbad
  have hp : (range (3^(span n+n))).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  have hk := sum_lt_sum_of_nonempty hp (fun i _ => hbad i)
  unfold H at hk
  rw [act_mass (chain_len n) (D_period n),D_mass,sum_const,card_range,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,pow_add,mul_right_comm _ _ c] at hk
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h n) (by positivity : 0 ≤ (3:ℝ)^span n))
    (by positivity : 0 ≤ (3:ℝ)^n))) hk

theorem period_extend {a b : ℕ} (h : a ≤ b) {f : ℕ → ℝ} (hf : Period a f) :
    Period b f :=
  fun _ _ he => hf _ _ (Nat.ModEq.of_dvd (pow_dvd_pow _ h) he)

theorem rejected (n : ℕ) :
    ∑ y ∈ range (3^(2*n+2)), |D (2*n+2) y - act (good (n+1)) (D (n+1)) y| ≤
      (3:ℝ)^(2*n+2) * (2*(999/1000:ℝ)^(n+1)) := by
  rw [show 2*n+2=n+1+(n+1) by omega]
  have h (y : ℕ) := act_le (good_len (n+1)) (n+1) y
  simp_rw [fun y => abs_of_nonneg (sub_nonneg.mpr (h y))]
  rw [sum_sub_distrib,D_mass,act_mass (good_len _) (D_period _),D_mass,pow_add]
  have hh := mul_le_mul_of_nonneg_left (PositiveBlock.mass (n+1))
    (by positivity : 0 ≤ (3:ℝ)^(n+1) * 3^(n+1))
  linarith only [hh]

theorem H_step :
    ∃ C K : ℝ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ x : ℕ,
    |H (n+1) x - H n x| ≤ (((3 * span n : ℕ) : ℝ)+1)*(C+1)*
      (K/((n:ℝ)+1)^5 + 2*(999/1000:ℝ)^(n+1)) := by
  obtain ⟨K,hk,hwin⟩ := Mix.digit_window
  obtain ⟨C,hc,hc'⟩ := chain_size
  refine ⟨C,K,hc.le,hk,?_⟩
  filter_upwards [hc',eventually_ge_atTop 20] with n hn hu
  intro x
  have hf : Period (2*n+2) (act (good (n+1)) (D (n+1))) := by
    rw [show 2*n+2=n+1+(n+1) by omega]
    exact act_period (good_len _) (D_period _)
  have hg := period_extend (show n ≤ 2*n+2 by omega) (D_period n)
  have hb (w) (hw : w ∈ chain n) : total w ≤ 3 * span n := (chain_bounds hw).2
  unfold H
  rw [show chain (n+1)=join (chain n) (good (n+1)) by rfl,act_join (good_len _)]
  apply act_bound hc.le (chain_len n) hb hn hf hg
  rw [mul_add]
  have he (y : ℕ) :
      |act (good (n+1)) (D (n+1)) y - D n y| ≤
      |D (2*n+2) y - D n y| + |D (2*n+2) y - act (good (n+1)) (D (n+1)) y| := by
    rw [abs_sub_comm _ (D n y),abs_sub_comm (D (2*n+2) y) (D n y)]
    exact abs_sub_le _ _ _
  apply (sum_le_sum (s:=range (3^(2*n+2))) (fun i _ => he i)).trans
  rw [sum_add_distrib]
  exact add_le_add (hwin n hu) (rejected n)

end
end IntegerRoots.Gap.Floor
