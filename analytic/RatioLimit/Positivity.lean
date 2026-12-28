import RatioLimit.SyracuseFour
import RatioLimit.Invariant
import RatioLimit.Weighted

/-!
Strict positivity on the units. Multiplication by four maps the zero set
into itself up to null sets. Invariance of Haar measure makes this an
equality up to null sets. The invariant-function lemma and positive mass
on both unit classes rule out a zero set of positive measure there.
-/

namespace RL
open MeasureTheory
noncomputable section

theorem density_four_ae {ρ : ℤ_[3] → ℝ} (hρ : Integrable ρ m3)
    (hμ : ∀ n x, cylinderMass m3 res3 ρ n x = syracuse n x) :
    ∀ᵐ z ∂m3, ρ (four z) ≤ 4 * ρ z := by
  have hc : Integrable (fun z => ρ (four z)) m3 := four_preserving.integrable_comp_of_integrable hρ
  let f := fun z => 4 * ρ z - ρ (four z)
  have hf : Integrable f m3 := (hρ.const_mul 4).sub hc
  have hpos : ∀ n x, 0 ≤ cylinderMass m3 res3 f n x := by
    intro n x
    unfold f
    rw [cylinderMass, integral_sub (hρ.const_mul 4).integrableOn hc.integrableOn,
      integral_const_mul]
    change 0 ≤ 4 * cylinderMass m3 res3 ρ n x - cylinderMass m3 res3 (ρ ∘ four) n x
    rw [four_mass hρ, hμ, hμ]
    exact sub_nonneg.mpr (syracuse_four n x)
  exact (nonneg_of_cylinderMass hf hpos).mono fun _ hz => sub_nonneg.mp hz

private theorem four_invariant_of_le {g : ℤ_[3] → ℝ} (hg : Integrable g m3)
    (he : ∀ᵐ z ∂m3, g z ≤ g (four z)) : ∀ᵐ z ∂m3, g (four z) = g z := by
  have hmap : AEStronglyMeasurable g (m3.map four) := by
    rw [four_preserving.map_eq]
    exact hg.1
  have h := integral_map four_preserving.measurable.aemeasurable hmap
  rw [four_preserving.map_eq] at h
  have hc := four_preserving.integrable_comp_of_integrable hg
  have h0 : 0 ≤ᵐ[m3] (fun z => g (four z) - g z) := he.mono fun _ hz => sub_nonneg.mpr hz
  have hi : (∫ z, g (four z) - g z ∂m3) = 0 := by
    change (∫ z, (g ∘ four) z - g z ∂m3) = 0
    rw [integral_sub hc hg]
    exact sub_eq_zero.mpr h.symm
  exact ((integral_eq_zero_iff_of_nonneg_ae h0 (hc.sub hg)).mp hi).mono
    fun _ hz => sub_eq_zero.mp hz

theorem density_pos_units {ρ : ℤ_[3] → ℝ} (hρ : Integrable ρ m3)
    (hμ : ∀ n x, cylinderMass m3 res3 ρ n x = syracuse n x)
    (hp : ∀ᵐ z ∂m3, 0 ≤ ρ z) : ∀ᵐ z ∂m3.restrict units3, 0 < ρ z := by
  classical
  let S := units3 ∩ ρ ⁻¹' {0}
  let g := S.indicator (fun _ => (1:ℝ))
  have hs : NullMeasurableSet S m3 := units_measurable.nullMeasurableSet.inter
    (hρ.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0))
  have hg : Integrable g m3 := (integrable_const 1).indicator₀ hs
  have h0 (z : ℤ_[3]) (hz : res3 1 z = 0) : g z = 0 := by
    exact Set.indicator_of_notMem (show z ∉ S from fun h => h.1 hz) _
  have hle : ∀ᵐ z ∂m3, g z ≤ g (four z) := by
    filter_upwards [density_four_ae hρ hμ, four_preserving.quasiMeasurePreserving.ae hp]
      with z hz hp'
    by_cases h : z ∈ S
    · have h' : four z ∈ S := by
        refine ⟨?_, ?_⟩
        · change res3 1 (four z) ≠ 0
          rw [res3_one_four]
          exact h.1
        · have hz' : ρ z = 0 := h.2
          rw [hz',mul_zero] at hz
          exact le_antisymm hz hp'
      simp only [g, Set.indicator_of_mem h, Set.indicator_of_mem h', le_refl]
    · simp only [g, Set.indicator_of_notMem h]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have he := four_invariant_step hg h0 (four_invariant_of_le hg hle)
  have hc (x : ZMod (3^1)) (hx : x ≠ 0) : 3 * cylinderMass m3 res3 g 1 x = 0 := by
    by_contra hn
    have hr : ρ =ᵐ[m3.restrict {z | res3 1 z = x}] (fun _ => (0:ℝ)) := by
      filter_upwards [ae_restrict_mem (measurable_cylinder res3_generate 1 x), ae_restrict_of_ae he]
        with z hz hz'
      change res3 1 z = x at hz
      rw [hz] at hz'
      have hzs : z ∈ S := by
        by_contra hns
        exact hn (hz'.symm.trans (Set.indicator_of_notMem hns _))
      exact hzs.2
    have hm : cylinderMass m3 res3 ρ 1 x = 0 :=
      (integral_congr_ae hr).trans (integral_zero _ _)
    rw [hμ] at hm
    exact (syracuse_unit_pos x hx).ne' hm
  filter_upwards [ae_restrict_mem units_measurable, ae_restrict_of_ae he, ae_restrict_of_ae hp]
    with z hz he' hp'
  refine lt_of_le_of_ne hp' ?_
  intro hn
  have hzs : z ∈ S := ⟨hz,hn.symm⟩
  have hg1 : g z = 1 := Set.indicator_of_mem hzs _
  exact one_ne_zero (hg1.symm.trans (he'.trans (hc _ hz)))

end
end RL
