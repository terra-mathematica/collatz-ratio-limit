import RatioLimit.LowAE
import RatioLimit.GridAE
import RatioLimit.Scale
import RatioLimit.RegularVariation

/-!
Almost-sure limits for the whole real scale parameter.
Project at n digits along a sparse grid. Each remainder has summable
L¹ costs, and the low part is controlled by one scalar renewal limit.
A countable family of grids and the oscillation lemma give every y.
-/
namespace RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

variable {ρ : ℤ_[3] → ℝ} {c : ℝ}

/-- The scales in a sequence need not be monotone. -/
theorem fast_scales_of_inputs (ht : TaoInput) (hw : WrenMean c) (hr : SyracuseDensity ρ)
    (u : ℕ → ℝ) (hu : ∀ n : ℕ, 0 < u n ∧ u n ≤ (1/256:ℝ)^n) :
    ∀ᵐ z ∂m3, Tendsto (fun n => Φ (u n) z) atTop (𝓝 (c * ρ z)) ∧
      Tendsto (fun n => R (u n) z) atTop (𝓝 (ρ z)) := by
  obtain ⟨A,ha⟩ := wren_bound hw
  have hp := project_rho ht hr
  obtain ⟨C,hc,hm⟩ := ht
  have ht' := taoBound_of_marks hm
  let f := fun n => density (signed c (u n))
  have hs := project_ae f (fun n => density_integrable _ (signed_sum (hu n).1 c))
    (fun k => cost A C ((k+1)/20)) (fun _ => cost_nonneg ha.nonneg hc _)
    (levelCost_moment ha.nonneg hc) (fun n => level_signed_bound ha hc ht' (hu n).1)
  have he := project_ae (fun n => R (u n)) (fun n => front_integrable (hu n).1)
    (fun k => cost 1 C ((k+1)/20)) (fun _ => cost_nonneg zero_le_one hc _)
    (levelCost_moment zero_le_one hc) (fun n => front_level_le hc ht' (hu n).1)
  have hfe : ∀ᵐ z ∂m3, ∀ n : ℕ, f n z = Φ (u n) z - c * R (u n) z :=
    ae_all_iff.mpr fun n => signed_ae c (hu n).1
  filter_upwards [hp,hs,he,hfe] with z hz hs' he' hfe'
  have hl : Tendsto (fun n => R (u n) z) atTop (𝓝 (ρ z)) := by
    simpa only [sub_add_cancel,zero_add] using he'.add (low_front_limit hr hu hz)
  have hf : Tendsto (fun n => f n z) atTop (𝓝 0) := by
    simpa only [sub_add_cancel,zero_add, f] using hs'.add (low_signed_limit hr ha hu hz)
  refine ⟨?_,hl⟩
  simpa only [hfe',sub_add_cancel,zero_add] using hf.add (hl.const_mul c)

theorem convergence_on_grids (ht : TaoInput) (hw : WrenMean c) (hr : SyracuseDensity ρ) :
    AlongGrid c ρ := by
  intro j L hj hjL
  apply fast_scales_of_inputs ht hw hr
  intro n
  have hl : 0 < L := hj.trans_le hjL
  have he : (j:ℝ) / L ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hjL)
  exact ⟨by unfold gridY; positivity,mul_le_of_le_one_left (by positivity) he⟩

/-- One exceptional null set suffices for all positive real scales. -/
theorem ae_limits_of_inputs (ht : TaoInput) (hw : WrenMean c) (hr : SyracuseDensity ρ) :
    ∀ᵐ z ∂m3, Tendsto (fun y => Φ y z) (𝓝[>]0) (𝓝 (c * ρ z)) ∧
      Tendsto (fun y => R y z) (𝓝[>]0) (𝓝 (ρ z)) :=
  ae_interpolate (convergence_on_grids ht hw hr) ae_scale_bounds

theorem ae_quotient_of_inputs (ht : TaoInput) (hw : WrenMean c) :
    ∀ᵐ z ∂m3.restrict units3, Tendsto (fun y => Φ y z / R y z) (𝓝[>]0) (𝓝 c) := by
  obtain ⟨ρ,hr,hpos,_⟩ := positive_density_of_inputs ht
  filter_upwards [ae_restrict_of_ae (ae_limits_of_inputs ht hw hr), hpos] with z hz hp
  have hx := hz.1.div hz.2 hp.ne'
  rw [mul_div_cancel_right₀ c hp.ne'] at hx
  exact hx

/-- Self-contained existential formulation on Haar space and its units. -/
theorem almost_sure_of_inputs (ht : TaoInput) (hw : WrenMean c) :
    ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧
      (∀ᵐ z ∂m3, Tendsto (fun y => y * M y z) (𝓝[>]0) (𝓝 (c * ρ z)) ∧
        Tendsto (fun y => R y z) (𝓝[>]0) (𝓝 (ρ z))) ∧
      (∀ᵐ z ∂m3.restrict units3, 0 < ρ z ∧
        Tendsto (fun y => y * M y z / R y z) (𝓝[>]0) (𝓝 c) ∧
        Asymptotics.IsEquivalent (𝓝[>]0) (fun y => M y z) (fun y => c * ρ z / y)) := by
  obtain ⟨ρ,hr,hpos,_⟩ := positive_density_of_inputs ht
  have h := ae_limits_of_inputs ht hw hr
  exact ⟨ρ,hr,h,hpos.and ((ae_quotient_of_inputs ht hw).and
    (ae_equivalent hw hr (h.mono fun _ hz => hz.1)))⟩

/-- Almost every unit has the same growth factor at any fixed relative
change of scale, even if the change tends to its limit along the tree. -/
theorem changing_scale_of_inputs (ht : TaoInput) (hw : WrenMean c) :
    ∀ᵐ z ∂m3.restrict units3, ∀ (u : ℝ → ℝ) (l : ℝ), 0 < l →
      Tendsto u (𝓝[>]0) (𝓝 l) →
      Tendsto (fun y => M (u y * y) z / M y z) (𝓝[>]0) (𝓝 (1/l)) := by
  obtain ⟨ρ,hr,_⟩ := front_L1 ht
  exact ae_changing_scale hw hr ((ae_limits_of_inputs ht hw hr).mono fun _ hz => hz.1)

end
end RL
