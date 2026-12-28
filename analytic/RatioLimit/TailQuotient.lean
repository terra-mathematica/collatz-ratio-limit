import RatioLimit.TailDCT
import RatioLimit.ScaleContinuity
import RatioLimit.Quotient

/-!
For the ordinary and front-weighted ratio errors, take the supremum
over every real scale in (0,δ] before integrating on the units.
The measurability proof extends the scale family by zero off the units.
-/

namespace RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem ae_actual_tree :
    ∀ᵐ z ∂m3.restrict units3, ∀ y : ℝ, 0 < y → y ≤ 1 → UnitTree y (Φ y z) (R y z) := by
  filter_upwards [ae_restrict_mem units_measurable, ae_restrict_of_ae ae_scale_summable]
    with z hz hs y hy hu
  rw [volume_density, R, density_treeObs3, density_treeObs3]
  obtain ⟨hv,hr⟩ := hs y hy hu
  exact tree_of_summable hy hu (labels3 z) (unit3 z hz) hv hr

theorem leftSup_units (F : ℝ → ℤ_[3] → ℝ)
    (hm : ∀ t : ℝ, 0 < t → t ≤ 1 → AEMeasurable (F t) (m3.restrict units3))
    (hc : ∀ᵐ z ∂m3.restrict units3, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ContinuousWithinAt (fun s => F s z) (Set.Iic t) t)
    (g : ℤ_[3] → ℝ) (hg : IntegrableOn g units3 m3)
    (hb : ∀ᵐ z ∂m3.restrict units3, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ F t z ∧ F t z ≤ g z)
    (hl : ∀ᵐ z ∂m3.restrict units3, Tendsto (fun t => F t z) (𝓝[>]0) (𝓝 0)) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → IntegrableOn (leftSup F δ) units3 m3) ∧
    Tendsto (fun δ => ∫ z in units3, leftSup F δ z ∂m3) (𝓝[>]0) (𝓝 0) := by
  let G := fun t => units3.indicator (F t)
  have hm' (t : ℝ) (ht : 0 < t) (hu : t ≤ 1) : AEMeasurable (G t) m3 :=
    (aemeasurable_indicator_iff units_measurable).mpr (hm t ht hu)
  have hc' : ∀ᵐ z ∂m3, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ContinuousWithinAt (fun s => G s z) (Set.Iic t) t := by
    filter_upwards [(ae_restrict_iff' units_measurable).mp hc] with z hz t ht hu
    by_cases h : z ∈ units3
    · simpa only [G, Set.indicator_of_mem h] using hz h t ht hu
    · simp only [G,Set.indicator_of_notMem h]
      exact continuousWithinAt_const
  have hb' : ∀ᵐ z ∂m3, ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → G t z ≤ B := by
    filter_upwards [(ae_restrict_iff' units_measurable).mp hb] with z hz
    refine ⟨|g z|,fun t ht hu => ?_⟩
    by_cases h : z ∈ units3
    · simpa only [G,Set.indicator_of_mem h] using (hz h t ht hu).2.trans (le_abs_self (g z))
    · simp only [G,Set.indicator_of_notMem h]
      exact abs_nonneg _
  have hδ (δ : ℝ) (hy : 0 < δ) (hu : δ ≤ 1) :
      AEStronglyMeasurable (leftSup F δ) (m3.restrict units3) := by
    have hh := (leftSup_measurable G hm' hc' hb' hy hu).restrict (s := units3)
    refine (hh.congr ?_).aestronglyMeasurable
    filter_upwards [ae_restrict_mem units_measurable] with z hz
    simp only [leftSup,G,Set.indicator_of_mem hz]
  have hB (δ : ℝ) (hy : 0 < δ) (hu : δ ≤ 1) :
      ∀ᵐ z ∂m3.restrict units3, ‖leftSup F δ z‖ ≤ g z := by
    filter_upwards [hb] with z hz
    obtain ⟨h0,h1⟩ := leftSup_bound F g hz hy hu
    rwa [Real.norm_eq_abs,abs_of_nonneg h0]
  have hv : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ y ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
  refine ⟨fun δ hy hu => Integrable.mono' hg (hδ δ hy hu) (hB δ hy hu), ?_⟩
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := leftSup F) (f := fun _ => 0) g (hv.mono fun δ hy => hδ δ hy.1 hy.2)
    (hv.mono fun δ hy => hB δ hy.1 hy.2) hg
    ((hb.and hl).mono fun _ hz => leftSup_zero F g hz.1 hz.2)
  simpa only [integral_zero] using h

private theorem qError_all (c p : ℝ) (hp : 1 ≤ p) :
    ∀ᵐ z ∂m3.restrict units3, ∀ y : ℝ, 0 < y → y ≤ 1 →
      0 ≤ qError c p y z ∧ qError c p y z ≤ (40+|c|)^p ∧
      R y z * qError c p y z = moment c p y z := by
  filter_upwards [ae_actual_tree] with z hz y hy hu
  have hh := unitTree_bounds (hz y hy hu)
  have hr := hh.1
  have hf := hh.2.1
  unfold qError moment
  refine ⟨by positivity, ?_, ?_⟩
  · refine Real.rpow_le_rpow (abs_nonneg _) ((abs_sub _ _).trans ?_) (by linarith)
    rw [abs_of_pos (div_pos hf hr)]
    exact add_le_add (by rw [div_le_iff₀ hr]; exact hh.2.2.2) le_rfl
  · rw [div_sub' hr.ne',mul_comm (R y z) c,abs_div,abs_of_pos hr,
      Real.div_rpow (abs_nonneg _) hr.le,Real.rpow_sub_one hr.ne',div_div_eq_mul_div]
    ring

private theorem qError_zero {c : ℝ}
    (hq : ∀ᵐ z ∂m3.restrict units3, Tendsto (fun y => Φ y z / R y z) (𝓝[>]0) (𝓝 c))
    (p : ℝ) (hp : 1 ≤ p) :
    ∀ᵐ z ∂m3.restrict units3, Tendsto (fun y => qError c p y z) (𝓝[>]0) (𝓝 0) := by
  filter_upwards [hq] with z hz
  have hp' : 0 < p := zero_lt_one.trans_le hp
  simpa only [qError,sub_self,abs_zero,Real.zero_rpow hp'.ne'] using
    (hz.sub_const c).abs.rpow_const (p := p) (Or.inr hp'.le)

theorem quotient_tail {c : ℝ}
    (hq : ∀ᵐ z ∂m3.restrict units3, Tendsto (fun y => Φ y z / R y z) (𝓝[>]0) (𝓝 c))
    (p : ℝ) (hp : 1 ≤ p) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → IntegrableOn (leftSup (qError c p) δ) units3 m3) ∧
    Tendsto (fun δ => ∫ z in units3, leftSup (qError c p) δ z ∂m3) (𝓝[>]0) (𝓝 0) := by
  refine leftSup_units _ ?_ ?_ (fun _ => (40+|c|)^p) (integrable_const _) ?_ (qError_zero hq p hp)
  · intro y hy _
    have hh : AEMeasurable (fun z => Φ y z / R y z - c) m3 :=
      ((phi_integrable hy).aemeasurable.div (front_integrable hy).aemeasurable).sub aemeasurable_const
    unfold qError
    simpa only [Real.norm_eq_abs] using (hh.norm.pow_const p).restrict (s := units3)
  · filter_upwards [ae_actual_tree,ae_restrict_of_ae ae_scale_continuous] with z hz hs y hy hu
    obtain ⟨hf,hr⟩ := hs y hy hu
    have hne := (unitTree_bounds (hz y hy hu)).1.ne'
    have hh : ContinuousWithinAt (fun s => Φ s z / R s z - c) (Set.Iic y) y :=
      (hf.div hr hne).sub continuousWithinAt_const
    exact hh.abs.rpow_const (Or.inr (by linarith))
  · exact (qError_all c p hp).mono fun _ hz y hy hu => ⟨(hz y hy hu).1,(hz y hy hu).2.1⟩

theorem weighted_tail {c : ℝ}
    (hq : ∀ᵐ z ∂m3.restrict units3, Tendsto (fun y => Φ y z / R y z) (𝓝[>]0) (𝓝 c))
    (henv : ∃ g : ℤ_[3] → ℝ, Integrable g m3 ∧ ∀ᵐ z ∂m3, ∀ y : ℝ, 0 < y → y ≤ 1 →
      |Φ y z| + |R y z| ≤ g z)
    (p : ℝ) (hp : 1 ≤ p) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → IntegrableOn (leftSup (moment c p) δ) units3 m3) ∧
    Tendsto (fun δ => ∫ z in units3, leftSup (moment c p) δ z ∂m3) (𝓝[>]0) (𝓝 0) := by
  obtain ⟨g,hg,hb⟩ := henv
  have hB : ∀ᵐ z ∂m3.restrict units3, ∀ y : ℝ, 0 < y → y ≤ 1 →
      0 ≤ moment c p y z ∧ moment c p y z ≤ g z * qError c p y z ∧
      g z * qError c p y z ≤ g z * (40+|c|)^p := by
    filter_upwards [ae_actual_tree, ae_restrict_of_ae hb, qError_all c p hp] with z hz hs hh y hy hu
    have hr := (unitTree_bounds (hz y hy hu)).1
    have hg' : R y z ≤ g z := (le_abs_self _).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hs y hy hu))
    obtain ⟨h0,h1,he⟩ := hh y hy hu
    rw [← he]
    exact ⟨mul_nonneg hr.le h0,mul_le_mul_of_nonneg_right hg' h0,
      mul_le_mul_of_nonneg_left h1 (hr.le.trans hg')⟩
  refine leftSup_units _ ?_ ?_ (fun z => g z * (40+|c|)^p)
    (hg.mul_const _).integrableOn ?_ ?_
  · intro y hy hu
    exact (moment_estimate c hp hy hu).1.aemeasurable
  · filter_upwards [ae_actual_tree,ae_restrict_of_ae ae_scale_continuous] with z hz hs y hy hu
    obtain ⟨hf,hr⟩ := hs y hy hu
    have hne := (unitTree_bounds (hz y hy hu)).1
    have hh : ContinuousWithinAt (fun s => Φ s z - c * R s z) (Set.Iic y) y :=
      hf.sub (continuousWithinAt_const.mul hr)
    have h₁ := hh.abs.rpow_const (p := p) (Or.inr (by linarith))
    have h₂ := hr.rpow_const (p := p-1) (Or.inl hne.ne')
    exact h₁.div h₂ (Real.rpow_pos_of_pos hne _).ne'
  · filter_upwards [hB] with z hz y hy hu
    obtain ⟨ha,hb',hc⟩ := hz y hy hu
    exact ⟨ha,hb'.trans hc⟩
  · filter_upwards [hB,qError_zero hq p hp] with z hz h
    have ht := h.const_mul (g z)
    rw [mul_zero] at ht
    have hx : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ y ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (hx.mono fun y hy => (hz y hy.1 hy.2).1)
      (hx.mono fun y hy => (hz y hy.1 hy.2).2.1)

end
end RL
