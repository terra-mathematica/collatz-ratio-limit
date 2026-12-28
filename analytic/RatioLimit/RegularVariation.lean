import RatioLimit.Amplitude

/-!
For a fixed typical unit, the random amplitude cancels under a change of
scale. The multiplier can depend on the scale as long as it tends to a
strictly positive limit. There is one common set for all such multipliers.
-/
namespace RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem ae_changing_scale {c : ℝ} {ρ : ℤ_[3] → ℝ} (hw : WrenMean c)
    (hρ : SyracuseDensity ρ)
    (hΦ : ∀ᵐ z ∂m3, Tendsto (fun y => Φ y z) (𝓝[>]0) (𝓝 (c*ρ z))) :
    ∀ᵐ z ∂m3.restrict units3, ∀ (u : ℝ → ℝ) (l : ℝ), 0 < l →
      Tendsto u (𝓝[>]0) (𝓝 l) →
      Tendsto (fun y => M (u y * y) z / M y z) (𝓝[>]0) (𝓝 (1/l)) := by
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) (mean_bounds hw).1
  filter_upwards [density_pos_units hρ.1 hρ.2.2.2 hρ.2.1,ae_restrict_of_ae hΦ] with z hp hz
  intro u l hl hu
  have hh : ∀ᶠ y : ℝ in 𝓝[>]0, 0 < u y * y := by
    filter_upwards [(tendsto_order.mp hu).1 0 hl,self_mem_nhdsWithin] with y h h'
    exact mul_pos h (show 0 < y from h')
  have ht : Tendsto (fun y => u y * y) (𝓝[>]0) (𝓝[>]0) := by
    have h : Tendsto (fun y : ℝ => y) (𝓝[>]0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hu.mul h,hh⟩
  have hp' := mul_pos hc hp
  have H := (hz.comp ht).div (hu.mul hz) (mul_pos hl hp').ne'
  have he : c*ρ z / (l*(c*ρ z)) = 1/l := by
    simpa only [one_mul] using mul_div_mul_right (1:ℝ) l hp'.ne'
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [hh] with y hy
  simp only [Pi.div_apply,Function.comp_apply,Φ]
  rw [← mul_assoc, mul_div_mul_left _ _ hy.ne']


theorem ae_regular_variation {c : ℝ} {ρ : ℤ_[3] → ℝ} (hw : WrenMean c)
    (hρ : SyracuseDensity ρ)
    (hΦ : ∀ᵐ z ∂m3, Tendsto (fun y => Φ y z) (𝓝[>]0) (𝓝 (c*ρ z))) :
    ∀ᵐ z ∂m3.restrict units3, ∀ l : ℝ, 0 < l →
      Tendsto (fun y => M (l * y) z / M y z) (𝓝[>]0) (𝓝 (1/l)) :=
  (ae_changing_scale hw hρ hΦ).mono fun _ hz l hl => hz (fun _ => l) l hl tendsto_const_nhds

end
end RL
