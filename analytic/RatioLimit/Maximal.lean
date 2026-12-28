import RatioLimit.AlmostSure
import RatioLimit.ScaleDom
import RatioLimit.ScaleContinuity
import RatioLimit.TailDCT

/-!
Majorize every real scale at once by an integrable function.
This upgrades both pointwise limits to convergence in mean of
the supremum over the entire interval (0,δ].
-/
namespace RL
open Filter MeasureTheory
open scoped Topology
noncomputable section

variable {ρ : ℤ_[3] → ℝ} {c : ℝ}

theorem coarse_dom (ht : TaoInput) (hw : WrenMean c) :
    ∃ g : ℤ_[3] → ℝ, Integrable g m3 ∧ ∀ᵐ z ∂m3, ∀ n : ℕ,
      |Φ ((1/256:ℝ)^n) z| + |R ((1/256:ℝ)^n) z| ≤ g z := by
  obtain ⟨ρ,hr,_⟩ := front_L1 ht
  obtain ⟨g,hg,hp⟩ := rho_dom ht hr
  obtain ⟨A,ha⟩ := wren_bound hw
  obtain ⟨C,hc,hm⟩ := ht
  have ht' := taoBound_of_marks hm
  let u := fun n : ℕ => (1/256:ℝ)^n
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  let f := fun n => density (signed c (u n))
  obtain ⟨s,hs,hs'⟩ := project_dom f (fun n => density_integrable _ (signed_sum (hu n) c))
    (fun k => cost A C ((k+1)/20)) (fun _ => cost_nonneg ha.nonneg hc _)
    (levelCost_moment ha.nonneg hc) (fun n => level_signed_bound ha hc ht' (hu n))
  obtain ⟨r,hr',hr''⟩ := project_dom (fun n => R (u n)) (fun n => front_integrable (hu n))
    (fun k => cost 1 C ((k+1)/20)) (fun _ => cost_nonneg zero_le_one hc _)
    (levelCost_moment zero_le_one hc) (fun n => front_level_le hc ht' (hu n))
  have hfe : ∀ᵐ z ∂m3, ∀ n : ℕ, f n z = Φ (u n) z - c * R (u n) z :=
    ae_all_iff.mpr fun n => signed_ae c (hu n)
  obtain ⟨K,hK,hk⟩ := projected_signed hr ha zero_lt_one
  let v := fun z => r z + g z + 8
  let w := fun z => s z + g z + K + |project (f 0) 0 z|
  have hv : Integrable v m3 := (hr'.add hg).add (integrable_const _)
  have hw' : Integrable w m3 :=
    ((hs.add hg).add (integrable_const _)).add (project_integrable _ _).abs
  refine ⟨fun z => w z + (|c|+1)*v z, hw'.add (hv.const_mul _), ?_⟩
  filter_upwards [hp,hs',hr'',hfe] with z h1 h2 h3 h4 n
  have hpow : (9/16:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hR : |R (u n) z| ≤ v z := by
    have hh := projected_front hr (hu n) (n := n) le_rfl z
    unfold v
    have ha1 := abs_sub_le (R (u n) z) (project (R (u n)) n z) 0
    have ha2 := abs_sub_le (project (R (u n)) n z) (project ρ n z) 0
    simp only [sub_zero] at ha1 ha2
    linarith only [ha1,ha2,h1 n,h3 n,hh,hpow]
  have hf : |f n z| ≤ w z := by
    have hp' : |project (f n) n z| ≤ g z + K + |project (f 0) 0 z| := by
      by_cases hn : n = 0
      · subst n
        linarith [h1 0, abs_nonneg (project ρ 0 z)]
      · have hb := hk n (by omega) _ (hu n) le_rfl z
        change |project (f n) n z| ≤ 1 * project ρ n z + _ at hb
        linarith [h1 n, le_abs_self (project ρ n z),mul_le_of_le_one_right hK hpow,
          abs_nonneg (project (f 0) 0 z)]
    have hi := abs_sub_le (f n z) (project (f n) n z) 0
    simp only [sub_zero] at hi
    unfold w
    linarith [h2 n]
  rw [h4 n] at hf
  have hi := abs_sub_le (Φ (u n) z) (c * R (u n) z) 0
  simp only [sub_zero,abs_mul] at hi
  change |Φ (u n) z| + |R (u n) z| ≤ _
  linarith [mul_le_mul_of_nonneg_left hR (abs_nonneg c)]

theorem full_dom_of_inputs (ht : TaoInput) (hw : WrenMean c) :
    ∃ g : ℤ_[3] → ℝ, Integrable g m3 ∧ ∀ᵐ z ∂m3, ∀ y : ℝ, 0 < y → y ≤ 1 →
      |Φ y z| + |R y z| ≤ g z := by
  obtain ⟨g,hg,h⟩ := coarse_dom ht hw
  exact ae_all_dom g hg h

def deviation (c : ℝ) (ρ : ℤ_[3] → ℝ) (y : ℝ) (z : ℤ_[3]) :=
  |Φ y z - c * ρ z| + |R y z - ρ z|

theorem maximal_limit (ht : TaoInput) (hw : WrenMean c) (hr : SyracuseDensity ρ) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → Integrable (leftSup (deviation c ρ) δ) m3) ∧
    Tendsto (fun δ => ∫ z, leftSup (deviation c ρ) δ z ∂m3) (𝓝[>]0) (𝓝 0) := by
  obtain ⟨g,hg,hg'⟩ := full_dom_of_inputs ht hw
  let b := fun z => g z + |c*ρ z| + |ρ z|
  have hi : Integrable b m3 := (hg.add (hr.1.const_mul c).abs).add hr.1.abs
  have hb : ∀ᵐ z ∂m3, ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ deviation c ρ t z ∧ deviation c ρ t z ≤ b z := by
    filter_upwards [hg'] with z hz t ht' hu
    unfold deviation b
    exact ⟨by positivity,by linarith [hz t ht' hu,abs_sub (Φ t z) (c * ρ z),abs_sub (R t z) (ρ z)]⟩
  have hm (t : ℝ) (ht' : 0 < t) (_ : t ≤ 1) : AEMeasurable (deviation c ρ t) m3 :=
    (((phi_integrable ht').sub (hr.1.const_mul c)).abs.add
      ((front_integrable ht').sub hr.1).abs).aemeasurable
  have hc : ∀ᵐ z ∂m3, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ContinuousWithinAt (fun s => deviation c ρ s z) (Set.Iic t) t := by
    filter_upwards [ae_scale_continuous] with z hz t ht' hu
    obtain ⟨h1,h2⟩ := hz t ht' hu
    exact (h1.sub continuousWithinAt_const).abs.add (h2.sub continuousWithinAt_const).abs
  refine ⟨fun _ h u => leftSup_integrable _ hm hc b hi hb h u, leftSup_dct _ hm hc b hi hb ?_⟩
  filter_upwards [ae_limits_of_inputs ht hw hr] with z hz
  simpa only [deviation,sub_self,abs_zero,zero_add] using
    (hz.1.sub_const (c * ρ z)).abs.add (hz.2.sub_const (ρ z)).abs

end
end RL
