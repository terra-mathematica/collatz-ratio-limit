import RatioLimit.Blocks
import RatioLimit.ThreeAdic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
A summable, possibly signed, weighting of words defines an L¹ density by
spreading each word uniformly on one residue class modulo 3^length. The
calculation on cylinders distinguishes words long enough to specify the
whole target residue from shorter words that only specify a parent.
-/

open MeasureTheory
namespace RL
noncomputable section

theorem res3_cast {a b : ℕ} (h : a ≤ b) (z : ℤ_[3]) : (res3 b z).cast = res3 a z :=
  DFunLike.congr_fun (PadicInt.zmod_cast_comp_toZModPow (p := 3) a b h) z

theorem offset_cast {a b : ℕ} (h : a ≤ b) (w : List ℕ) :
    (offset b w).cast = offset a w := by
  have hu : IsUnit (2 : ZMod (3^a)) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 (3^a)).mpr ((show Nat.Coprime 2 3 by decide).pow_right a)
  apply (hu.pow (Cuts.total w)).mul_left_cancel
  have he := congrArg (ZMod.castHom (pow_dvd_pow 3 h) (ZMod (3^a))) (clear_offset b w)
  rw [map_natCast, map_mul, map_pow, map_ofNat, ZMod.castHom_apply] at he
  exact he.symm.trans (clear_offset a w)

def density (p : List ℕ → ℝ) (z : ℤ_[3]) : ℝ :=
  ∑' w : List ℕ, if res3 w.length z = offset w.length w then p w * (3 : ℝ)^w.length else 0

private def wordTerm (p : List ℕ → ℝ) (w : List ℕ) (z : ℤ_[3]) : ℝ :=
  if res3 w.length z = offset w.length w then p w * (3 : ℝ)^w.length else 0

private theorem wordTerm_indicator (p : List ℕ → ℝ) (w : List ℕ) :
    wordTerm p w = {z | res3 w.length z = offset w.length w}.indicator
      (fun _ => p w * (3 : ℝ)^w.length) := by
  funext z
  simp [wordTerm, Set.indicator_apply]

private theorem wordTerm_integrable (p : List ℕ → ℝ) (w : List ℕ) :
    Integrable (wordTerm p w) m3 := by
  rw [wordTerm_indicator]
  exact (integrable_const _).indicator (measurable_cylinder res3_generate _ _)

private theorem wordTerm_integral (p : List ℕ → ℝ) (w : List ℕ) :
    (∫ z, wordTerm p w z ∂m3) = p w := by
  rw [wordTerm_indicator, integral_indicator_const _ (measurable_cylinder res3_generate _ _),
    smul_eq_mul, m3_cylinder]
  field_simp

private theorem wordTerm_integral_norm (p : List ℕ → ℝ) (w : List ℕ) :
    (∫ z, ‖wordTerm p w z‖ ∂m3) = ‖p w‖ := by
  rw [← wordTerm_integral (fun v => ‖p v‖) w]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  simp [wordTerm, apply_ite norm, norm_mul]

private theorem wordTerm_summable (p : List ℕ → ℝ) (hp : Summable p) :
    Summable fun w => ∫ z, ‖wordTerm p w z‖ ∂m3 :=
  hp.norm.congr fun w => (wordTerm_integral_norm p w).symm

private theorem wordTerm_decomposition (p : List ℕ → ℝ) (hp : Summable p) :
    Integrable (density p) m3 ∧ ∀ᵐ z ∂m3, Summable (fun w => wordTerm p w z) := by
  let F (w : List ℕ) := (wordTerm_integrable p w).toL1 _
  have hs : Summable (fun w => ‖F w‖) := by
    apply (wordTerm_summable p hp).congr
    intro w
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(wordTerm_integrable p w).coeFn_toL1] with z hz
    exact congrArg norm hz.symm
  have h : ∀ᵐ z ∂m3, HasSum (fun w => wordTerm p w z) ((∑' w, F w) z) := by
    have hc : ∀ᵐ z ∂m3, ∀ w, F w z = wordTerm p w z :=
      ae_all_iff.mpr fun w => (wordTerm_integrable p w).coeFn_toL1
    filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hs), hc]
      with z hz hz'
    exact hz.congr_fun fun w => (hz' w).symm
  exact ⟨(L1.integrable_coeFn _).congr (h.mono fun _ hz => hz.tsum_eq.symm),
    h.mono fun _ hz => hz.summable⟩

theorem density_summable (p : List ℕ → ℝ) (hp : Summable p) :
    ∀ᵐ z ∂m3, Summable (fun w : List ℕ =>
      if res3 w.length z = offset w.length w then p w * (3 : ℝ)^w.length else 0) :=
  (wordTerm_decomposition p hp).2

theorem density_integrable (p : List ℕ → ℝ) (hp : Summable p) : Integrable (density p) m3 :=
  (wordTerm_decomposition p hp).1

theorem density_integral (p : List ℕ → ℝ) (hp : Summable p) :
    (∫ z, density p z ∂m3) = ∑' w, p w := by
  have h := integral_tsum_of_summable_integral_norm (wordTerm_integrable p) (wordTerm_summable p hp)
  simp_rw [wordTerm_integral] at h
  exact h.symm

theorem density_sub (p q : List ℕ → ℝ) (hp : Summable p) (hq : Summable q) (c : ℝ) :
    density (fun w => p w - c*q w) =ᵐ[m3] fun z => density p z - c*density q z := by
  filter_upwards [(wordTerm_decomposition p hp).2, (wordTerm_decomposition q hq).2] with z hz hz'
  change _ = (∑' w, wordTerm p w z) - c * ∑' w, wordTerm q w z
  rw [← tsum_mul_left, ← hz.tsum_sub (hz'.mul_left c)]
  apply tsum_congr
  intro w
  simp only [wordTerm]
  split <;> ring

private theorem wordTerm_cylinder (p : List ℕ → ℝ) (w : List ℕ) (n : ℕ) (x : ZMod (3^n)) :
    (∫ z in {z | res3 n z = x}, wordTerm p w z ∂m3) =
      if n ≤ w.length then (if offset n w = x then p w else 0)
      else (if (x.cast : ZMod (3^w.length)) = offset w.length w
        then p w / (3 : ℝ)^(n-w.length) else 0) := by
  rw [wordTerm_indicator, setIntegral_indicator (measurable_cylinder res3_generate _ _)]
  by_cases hn : n ≤ w.length
  · rw [ite_eq_left hn]
    have h (z : ℤ_[3]) (hz : res3 w.length z = offset w.length w) : res3 n z = offset n w := by
      rw [← res3_cast hn, hz, offset_cast hn]
    by_cases hx : offset n w = x
    · rw [ite_eq_left hx, Set.inter_eq_right.mpr (fun z hz => (h z hz).trans hx), setIntegral_const,
        smul_eq_mul, m3_cylinder]
      field_simp
    · have hd : Disjoint {z | res3 n z = x} {z | res3 w.length z = offset w.length w} :=
        Set.disjoint_left.mpr fun z hz hz' => hx ((h z hz').symm.trans hz)
      rw [ite_eq_right hx, Set.disjoint_iff_inter_eq_empty.mp hd, setIntegral_empty]
  · rw [ite_eq_right hn]
    have hle := Nat.le_of_not_ge hn
    have h (z : ℤ_[3]) (hz : res3 n z = x) : res3 w.length z = x.cast := by
      rw [← res3_cast hle, hz]
    by_cases hx : (x.cast : ZMod (3^w.length)) = offset w.length w
    · rw [ite_eq_left hx, Set.inter_eq_left.mpr (fun z hz => (h z hz).trans hx), setIntegral_const,
        smul_eq_mul, m3_cylinder]
      rw [show (3:ℝ)^n = (3:ℝ)^w.length * (3:ℝ)^(n-w.length) from
        by rw [← pow_add, Nat.add_sub_of_le hle]]
      field_simp
    · have hd : Disjoint {z | res3 n z = x} {z | res3 w.length z = offset w.length w} :=
        Set.disjoint_left.mpr fun z hz hz' => hx ((h z hz).symm.trans hz')
      rw [ite_eq_right hx, Set.disjoint_iff_inter_eq_empty.mp hd, setIntegral_empty]

theorem density_cylinder (p : List ℕ → ℝ) (hp : Summable p) (n : ℕ) (x : ZMod (3^n)) :
    cylinderMass m3 res3 (density p) n x =
      ∑' w : List ℕ, if n ≤ w.length then (if offset n w = x then p w else 0)
      else (if (x.cast : ZMod (3^w.length)) = offset w.length w
        then p w / (3 : ℝ)^(n-w.length) else 0) := by
  have hs : Summable (fun w => ∫ z in {z | res3 n z = x}, ‖wordTerm p w z‖ ∂m3) := by
    refine (wordTerm_summable p hp).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) ?_
    intro w
    exact setIntegral_le_integral (wordTerm_integrable p w).norm
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
  have he := integral_tsum_of_summable_integral_norm
    (fun w => (wordTerm_integrable p w).integrableOn) hs
  simp_rw [wordTerm_cylinder] at he
  exact he.symm

end
end RL
