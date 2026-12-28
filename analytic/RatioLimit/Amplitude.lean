import RatioLimit.Results

/-!
The scalar limit is strictly positive by the unit-tree comparison alone.
Nonunits have no odd step and contribute at most sqrt(4y) after rescaling.
Thus the pointwise volume limit on units is also a genuine equivalent.
-/
namespace RL
open MeasureTheory Filter
open scoped Topology Classical
noncomputable section

private theorem nonunit_illegal {z : ℤ_[3]} (hz : z ∉ units3)
    {w : List ℕ} (hw : w ≠ []) : ¬legal3 z w := by
  have hm : res3 1 z = 0 := not_ne_iff.mp hz
  rw [← coord3_root z, ← label3_cast z [] (by decide : 1 ≤ 2), ZMod.natCast_eq_zero_iff] at hm
  have hzero : label3 z [] % 3 = 0 := Nat.mod_eq_zero_of_dvd hm
  induction w with
  | nil => contradiction
  | cons e v ih =>
    intro h
    have hc := (labels3 z).tail e v h
    by_cases hv : v = []
    · subst v
      have hh := ((labels3 z).step e [] hc).mp h
      rw [Front.admissible,Nat.mul_mod,hzero,mul_zero] at hh
      contradiction
    exact ih hv hc

theorem nonunit_tree (y : ℝ) {z : ℤ_[3]} (hz : z ∉ units3) :
    M y z = (runLength y:ℝ) ∧ R y z = 0 := by
  constructor
  · rw [M,tsum_eq_single []]
    · have h : res3 [].length z = offset [].length [] := (labels3 z).root
      simp only [h, survives, passing, and_self, ite_true]
      simp [height,Cuts.total]
    · intro w hw
      exact ite_eq_right fun h => nonunit_illegal hz hw h.1
  · rw [R,density,tsum_eq_single []]
    · simp [exit]
    · intro w hw
      exact ite_eq_right (nonunit_illegal hz hw)

private theorem square_le_two_pow (k : ℕ) : (k:ℝ)^2 ≤ 2 * 2^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    by_cases h : k < 3
    · have ha : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases ha with rfl | rfl | rfl <;> norm_num
    have hk : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
    rw [pow_succ (2:ℝ) k,Nat.cast_succ]
    nlinarith [mul_self_nonneg ((k:ℝ)-3)]

theorem mean_estimate {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    1/2 ≤ (∫ z, Φ y z ∂m3) ∧ (∫ z, Φ y z ∂m3) ≤ 40 + Real.sqrt (4*y) := by
  have hh : y * (runLength y:ℝ) ≤ Real.sqrt (4*y) := by
    refine Real.le_sqrt_of_sq_le ?_
    have he := (runLength_band hy hu).2.2
    have hsq := square_le_two_pow (runLength y)
    calc
      _ = y^2 * (runLength y:ℝ)^2 := mul_pow _ _ _
      _ ≤ y^2 * (2 * 2^runLength y) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = (2*y)*(2^runLength y*y) := by ring
      _ ≤ (2*y)*2 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = 4*y := by ring
  have hb : ∀ᵐ z ∂m3, (1/2:ℝ) * R y z ≤ Φ y z ∧ Φ y z ≤ 40 * R y z + Real.sqrt (4*y) := by
    filter_upwards [(ae_restrict_iff' units_measurable).mp (actual_bounds hy hu)] with z hz
    by_cases h : z ∈ units3
    · obtain ⟨_,_,hl,hh'⟩ := hz h
      exact ⟨by linarith only [hl],hh'.trans (le_add_of_nonneg_right (by positivity))⟩
    · obtain ⟨hM,hR⟩ := nonunit_tree y h
      rw [Φ,hM,hR,mul_zero,mul_zero,zero_add]
      exact ⟨by positivity,hh⟩
  have hi := phi_integrable hy
  have hr := front_integrable hy
  constructor
  · have hlo := integral_mono_ae (hr.const_mul (1/2:ℝ)) hi (hb.mono fun _ h => h.1)
    rw [integral_const_mul,front_integral hy,mul_one] at hlo
    exact hlo
  · have h1 : Integrable (fun z => 40 * R y z) m3 := hr.const_mul 40
    have h2 : Integrable (fun _ : ℤ_[3] => Real.sqrt (4*y)) m3 := integrable_const _
    refine (integral_mono_ae hi (h1.add h2) (hb.mono fun _ h => h.2)).trans_eq ?_
    rw [integral_add' h1 h2,integral_const_mul,front_integral hy,mul_one]
    simp

theorem mean_bounds {c : ℝ} (hw : WrenMean c) : 1/2 ≤ c ∧ c ≤ 40 := by
  have he : ∀ᶠ y : ℝ in 𝓝[>]0,
      1/2 ≤ (∫ z, Φ y z ∂m3) ∧ (∫ z, Φ y z ∂m3) ≤ 40 + Real.sqrt (4*y) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with y hy
    exact mean_estimate hy.1 hy.2.le
  have hs : Tendsto (fun y : ℝ => 40 + Real.sqrt (4*y)) (𝓝[>]0) (𝓝 40) := by
    have ht : Tendsto (fun y : ℝ => y) (𝓝[>]0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [mul_zero,Real.sqrt_zero,add_zero] using ((ht.const_mul 4).sqrt.const_add 40)
  exact ⟨ge_of_tendsto hw (he.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hw hs (he.mono fun _ h => h.2)⟩

theorem ae_amplitude {c : ℝ} {ρ : ℤ_[3] → ℝ} (hw : WrenMean c) (hρ : SyracuseDensity ρ)
    (hΦ : ∀ᵐ z ∂m3, Tendsto (fun y => Φ y z) (𝓝[>]0) (𝓝 (c*ρ z))) :
    ∀ᵐ z ∂m3.restrict units3, Tendsto (fun y => M y z / (c * ρ z / y)) (𝓝[>]0) (𝓝 1) := by
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (mean_bounds hw).1
  filter_upwards [density_pos_units hρ.1 hρ.2.2.2 hρ.2.1,ae_restrict_of_ae hΦ] with z hp hz
  have hh := hz.div_const (c*ρ z)
  rw [div_self (mul_pos hc hp).ne'] at hh
  simpa only [Φ,div_div_eq_mul_div,mul_comm (M _ z)] using hh

theorem ae_equivalent {c : ℝ} {ρ : ℤ_[3] → ℝ} (hw : WrenMean c) (hρ : SyracuseDensity ρ)
    (hΦ : ∀ᵐ z ∂m3, Tendsto (fun y => Φ y z) (𝓝[>]0) (𝓝 (c*ρ z))) :
    ∀ᵐ z ∂m3.restrict units3, Asymptotics.IsEquivalent (𝓝[>]0)
      (fun y => M y z) (fun y => c * ρ z / y) := by
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (mean_bounds hw).1
  filter_upwards [density_pos_units hρ.1 hρ.2.2.2 hρ.2.1,ae_amplitude hw hρ hΦ] with z hp hz
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr hz
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (div_pos (mul_pos hc hp) (show (0:ℝ)<y from hy)).ne'

end
end RL
