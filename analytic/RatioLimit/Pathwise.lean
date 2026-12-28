import RatioLimit.Maximal
import RatioLimit.TailQuotient

/-!
Theorems for review. The common full-measure set and the supremum
in these statements cover every positive real scale up to the cap.
-/
namespace RL
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {c : ℝ}

/--
At a unit the front is positive, with explicit ratio bounds, for every y. -/
theorem simultaneous_bounds :
    ∀ᵐ z ∂m3.restrict units3, ∀ y : ℝ, 0 < y → y ≤ 1 →
      0 < R y z ∧ 0 < Φ y z ∧ R y z ≤ 2 * Φ y z ∧ Φ y z ≤ 40 * R y z :=
  ae_actual_tree.mono fun _ hz y hy hu => unitTree_bounds (hz y hy hu)

/-- Strong maximal convergence of both densities, including existence
and integrability of the supremum. -/
theorem maximal_densities_of_inputs (ht : TaoInput) (hw : WrenMean c) :
    ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → Integrable (leftSup (deviation c ρ) δ) m3) ∧
      Tendsto (fun δ => ∫ z, leftSup (deviation c ρ) δ z ∂m3) (𝓝[>]0) (𝓝 0) := by
  obtain ⟨ρ,hr,_⟩ := front_L1 ht
  exact ⟨ρ,hr,maximal_limit ht hw hr⟩

/-- Uniform-in-scale version of the original absolute error. -/
theorem maximal_absolute_of_inputs (ht : TaoInput) (hw : WrenMean c) :
    let F := fun y z => |Φ y z - c * R y z|
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → Integrable (leftSup F δ) m3) ∧
    Tendsto (fun δ => ∫ z, leftSup F δ z ∂m3) (𝓝[>]0) (𝓝 0) := by
  intro F
  obtain ⟨g,hg,hg'⟩ := full_dom_of_inputs ht hw
  obtain ⟨ρ,hr,hl,_⟩ := almost_sure_of_inputs ht hw
  let b := fun z => (1 + |c|) * g z
  have hi : Integrable b m3 := hg.const_mul _
  have hb : ∀ᵐ z ∂m3, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ F t z ∧ F t z ≤ b z := by
    filter_upwards [hg'] with z hz t ht' hu
    refine ⟨abs_nonneg _, (abs_sub _ _).trans ?_⟩
    rw [abs_mul]
    have h := hz t ht' hu
    have hu1 : |Φ t z| ≤ g z := (le_add_of_nonneg_right (abs_nonneg _)).trans h
    have hu2 : |R t z| ≤ g z := (le_add_of_nonneg_left (abs_nonneg _)).trans h
    exact (add_le_add hu1 (mul_le_mul_of_nonneg_left hu2 (abs_nonneg c))).trans_eq
      (by unfold b; ring)
  have hm (t : ℝ) (ht' : 0 < t) (_ : t ≤ 1) : AEMeasurable (F t) m3 :=
    ((phi_integrable ht').sub ((front_integrable ht').const_mul c)).abs.aemeasurable
  have hc : ∀ᵐ z ∂m3, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ContinuousWithinAt (fun s => F s z) (Set.Iic t) t := by
    filter_upwards [ae_scale_continuous] with z hz t ht' hu
    obtain ⟨h1,h2⟩ := hz t ht' hu
    exact (h1.sub (continuousWithinAt_const.mul h2)).abs
  refine ⟨fun _ h u => leftSup_integrable _ hm hc b hi hb h u, leftSup_dct _ hm hc b hi hb ?_⟩
  filter_upwards [hl] with z hz
  simpa only [F,Φ,sub_self,abs_zero] using (hz.1.sub (hz.2.const_mul c)).abs

/-- Ordinary and weighted powers of the quotient error, maximized
over all positive real scales up to δ, then integrated on the units. -/
theorem maximal_ratios_of_inputs (ht : TaoInput) (hw : WrenMean c) (p : ℝ) (hp : 1 ≤ p) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      IntegrableOn (leftSup (qError c p) δ) units3 m3 ∧
      IntegrableOn (leftSup (moment c p) δ) units3 m3) ∧
    Tendsto (fun δ => ∫ z in units3, leftSup (qError c p) δ z ∂m3) (𝓝[>]0) (𝓝 0) ∧
    Tendsto (fun δ => ∫ z in units3, leftSup (moment c p) δ z ∂m3) (𝓝[>]0) (𝓝 0) := by
  obtain ⟨a,b⟩ := quotient_tail (ae_quotient_of_inputs ht hw) p hp
  obtain ⟨d,e⟩ := weighted_tail (ae_quotient_of_inputs ht hw) (full_dom_of_inputs ht hw) p hp
  exact ⟨fun δ h u => ⟨a δ h u,d δ h u⟩,b,e⟩

end
end RL
