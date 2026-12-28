import RatioLimit.Analytic
import TaoCollatz.Sec7.Reduction

/-!
The positive Pascal-vector estimate in Tao, Proposition 7.3, is enough for
the marked pairs of the capped tree. We apply Trevor Morris's Lean theorem
before the reduction to the characteristic function. No estimate for a
modified random walk is used.
-/

namespace RL
open Finset TaoCollatz
open scoped Classical
noncomputable section

namespace TaoBridge

/-- On each pair our coordinate records the total minus two. -/
def totals {j : ℕ} : (Fin j → ℕ) ↪ (Fin j → ℕ) where
  toFun s i := s i + 2
  inj' := by
    intro s t h
    funext i
    exact Nat.add_right_cancel (congrFun h i)

theorem mass {j : ℕ} (s : Fin j → ℕ) :
    ((pascal.iid j) (totals s)).toReal = pairWt s := by
  rw [PMF.iid_apply_eq_prod, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro i _
  change (pascal (s i + 2)).toReal = _
  rw [pascal_toReal, ite_eq_right (by omega), Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  simp [div_eq_mul_inv, inv_pow]

theorem prefix_eq {j : ℕ} (s : Fin j → ℕ) (u : ℕ) (hu : u ≤ j) :
    pre (totals s) u = pairsD s u := by
  let f (k : ℕ) := if h : k < j then s ⟨k,h⟩ + 2 else 0
  change ∑ k ∈ range u, f k = _
  calc
    _ = ∑ k ∈ range j, if k < u then f k else 0 := by
      rw [← sum_filter, show (range j).filter (· < u) = range u by
        ext k
        simp only [mem_filter, mem_range]
        omega]
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => if k < u then f k else 0) j]
      apply sum_congr rfl
      intro i _
      simp [f, i.isLt]

/-- The upstream character uses a minus sign. Taking the representative of
`-a` gives the standard character with our frequency `a`. -/
theorem character {n : ℕ} (a x : ZMod (3^n)) :
    eC (-(((-a).val : ℚ) * x.val) / 3^n) = ZMod.stdAddChar (x * a) := by
  have h : ((-(((-a).val : ℤ) * x.val) : ℤ) : ZMod (3^n)) = x * a := by
    push_cast
    simp [mul_comm]
  rw [← h, ZMod.stdAddChar_coe]
  unfold eC
  push_cast
  congr 1
  ring

theorem primitive {n : ℕ} (hn : 1 ≤ n) (a : ZMod (3^n))
    (ha : 3^(n-1) * a ≠ 0) : ¬ 3 ∣ (-a).val := by
  rintro ⟨k,hk⟩
  have hs : -a = 3 * (k : ZMod (3^n)) := by
    rw [← ZMod.natCast_zmod_val (-a), hk, Nat.cast_mul, Nat.cast_ofNat]
  apply ha
  apply neg_eq_zero.mp
  rw [← mul_neg, hs, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have hz : (3 : ZMod (3^n))^n = 0 := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (3^n)
  rw [hz, zero_mul]

theorem two_phases {n : ℕ} (a x : ZMod (3^n)) :
    fCond n (-a).val x 3 =
      (ZMod.stdAddChar (x * 5 * a) + ZMod.stdAddChar (x * 7 * a)) / 2 := by
  have hI : Icc 1 (3 - 1) = ({1, 2} : Finset ℕ) := by decide
  unfold fCond
  rw [hI, sum_pair (by decide : (1:ℕ) ≠ 2)]
  rw [character, character]
  norm_num
  ring

/-- Use exactly the marks counted by the renewal theorem. -/
def marks (n ξ : ℕ) {j : ℕ} (b : Fin j → ℕ) : Finset (Fin j) :=
  univ.filter fun i => b i = 3 ∧ white n ξ i (pre b (i.val+1))

def q := Real.exp (-(epsBW : ℝ)^3)

theorem q_bounds : 1/2 ≤ q ∧ q ≤ 1 := by
  have he : (epsBW : ℝ) = 1 / 10 ^ 1000 := by
    unfold epsBW
    push_cast
    norm_num
  unfold q
  constructor
  · apply le_trans _ (Real.add_one_le_exp _)
    have hε : (epsBW : ℝ) ≤ 1/2 := by
      rw [he]
      apply one_div_le_one_div_of_le (by norm_num)
      exact (by norm_num : (2:ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by decide))
    have hc := pow_le_pow_left₀ (by rw [he]; positivity) hε 3
    linarith
  · rw [Real.exp_le_one_iff, he]
    exact neg_nonpos.mpr (by positivity)

theorem marked {j : ℕ} (a : ZMod (3^(2*j))) (s : Fin j → ℕ) (i : Fin j)
    (hi : i ∈ marks (2*j) (-a).val (totals s)) : whitePair a q s i := by
  obtain ⟨hs,hw⟩ := (mem_filter.mp hi).2
  change s i + 2 = 3 at hs
  refine ⟨by omega, ?_⟩
  have hx : phaseX (2*j) 0 0 s i = xArg (2*j) i.val (pre (totals s) (i.val+1)) := by
    rw [prefix_eq s _ i.isLt]
    simp only [phaseX, xArg, zero_add]
  rw [hx, ← two_phases, fCond_three_norm]
  exact white_cos_bound _ _ _ _ hw

/-- We keep the number of coordinates separate from the conductor until
specializing the upstream theorem to even conductors. -/
def damping (n ξ : ℕ) {j : ℕ} (b : Fin j → ℕ) : ℝ :=
  Real.exp (-((epsBW : ℝ)^3) * ((marks n ξ b).card : ℝ))

theorem damping_eq (n ξ : ℕ) {j : ℕ} (b : Fin j → ℕ) :
    damping n ξ b = q^(marks n ξ b).card := by
  rw [damping, mul_comm, Real.exp_natCast_mul]
  rfl

/-- Only an injection is needed. The unrepresented Pascal vectors carry
nonnegative mass, and this controls every finite truncation at once. -/
theorem finite_box {j : ℕ} (n ξ : ℕ) (box : Finset (Fin j → ℕ)) :
    ∑ s ∈ box, pairWt s * q^(marks n ξ (totals s)).card ≤
      (pascal.iid j).expect (damping n ξ) := by
  let f (b : Fin j → ℕ) := ((pascal.iid j) b).toReal * damping n ξ b
  have hn : ∀ b, 0 ≤ f b := fun _ => mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le
  have hs : Summable f := by
    refine Summable.of_nonneg_of_le hn ?_
      (ENNReal.summable_toReal (pascal.iid j).tsum_coe_ne_top)
    intro b
    apply mul_le_of_le_one_right ENNReal.toReal_nonneg
    rw [damping_eq]
    exact pow_le_one₀ (le_trans (by norm_num) q_bounds.1) q_bounds.2
  calc
    _ = ∑ b ∈ box.map totals, f b := by
      rw [sum_map]
      exact sum_congr rfl fun s _ => by unfold f; rw [mass, damping_eq]
    _ ≤ _ := hs.sum_le_tsum _ (fun b _ => hn b)

/-- Tao gives `C (2j)⁻⁶`. For positive `j` that is at most `C (j+1)⁻⁶`. -/
theorem rate {C : ℝ} (hc : 0 ≤ C) {j : ℕ} (hj : 0 < j) :
    C * ((2*j : ℕ) : ℝ)^(-(6:ℝ)) ≤ taoRate C j := by
  rw [Real.rpow_neg (by positivity), show (6:ℝ) = ((6:ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← div_eq_mul_inv]
  apply div_le_div_of_nonneg_left hc (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show j+1 ≤ 2*j by omega)

end TaoBridge

open TaoBridge in
/-- The positive estimate needed by the ratio limit, obtained from the
unrestricted renewal estimate at exponent six. -/
theorem tao_input : TaoInput := by
  obtain ⟨C,hC,H⟩ := renewal_white_encounters 6 (by norm_num)
  refine ⟨C,hC.le,q,q_bounds.1,q_bounds.2,?_⟩
  intro j hj a ha
  have hn : 1 ≤ 2*j := by omega
  have h := H (2*j) (-a).val (primitive hn a ha) hn
  change (pascal.iid (2*j/2)).expect (damping (2*j) (-a).val) ≤ _ at h
  rw [show 2*j/2 = j by omega] at h
  refine ⟨fun s => marks (2*j) (-a).val (totals s), marked a, ?_⟩
  intro box
  exact (finite_box _ _ box).trans (h.trans (rate hC.le hj))

end
end RL
