import RatioLimit.ThreeAdic

/-!
Cauchy convergence for the full real parameter y ↓ 0 in L¹(m₃).
Evaluation of a cylinder mass is a contraction for the L¹ distance, so
the limiting real-valued density has the limiting cylinder masses.
-/

open Filter MeasureTheory
open scoped Topology
namespace RL
noncomputable section

theorem exists_density_limit (f : ℝ → ℤ_[3] → ℝ)
    (hi : ∀ y, 0 < y → Integrable (f y) m3)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ,
      0 < u → u < δ → 0 < v → v < δ → (∫ z, |f u z - f v z| ∂m3) < ε) :
    ∃ ρ : ℤ_[3] → ℝ, Integrable ρ m3 ∧
      Tendsto (fun y => ∫ z, |f y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0) := by
  let F : ℝ → Lp ℝ 1 m3 := fun y => if hy : 0 < y then (hi y hy).toL1 _ else 0
  have he (y : ℝ) (hy : 0 < y) : (F y : ℤ_[3] → ℝ) =ᵐ[m3] f y := by
    simp only [F, dite_eq_left hy]
    exact (hi y hy).coeFn_toL1
  have h : Cauchy (map F (𝓝[>] (0:ℝ))) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := hc ε hε
    refine ⟨F '' Set.Ioo 0 δ, image_mem_map (Ioo_mem_nhdsGT hδ), ?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [L1.dist_eq_integral_dist]
    refine lt_of_eq_of_lt (integral_congr_ae ?_) (hd u v hu.1 hu.2 hv.1 hv.2)
    filter_upwards [he u hu.1, he v hv.1] with z h1 h2
    rw [Real.dist_eq, h1, h2]
  obtain ⟨ρ,hρ⟩ := cauchy_iff_exists_le_nhds.mp h
  have ht : Tendsto F (𝓝[>] 0) (𝓝 ρ) := hρ
  refine ⟨ρ, L1.integrable_coeFn ρ, (tendsto_iff_dist_tendsto_zero.mp ht).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [L1.dist_eq_integral_dist]
  apply integral_congr_ae
  filter_upwards [he y hy] with z hz
  rw [Real.dist_eq, hz]

theorem cylinder_dist_le {f g : ℤ_[3] → ℝ} (hf : Integrable f m3) (hg : Integrable g m3)
    (n : ℕ) (x : ZMod (3^n)) :
    dist (cylinderMass m3 res3 f n x) (cylinderMass m3 res3 g n x) ≤
      ∫ z, |f z - g z| ∂m3 := by
  rw [Real.dist_eq, cylinderMass, cylinderMass,
    ← integral_sub hf.integrableOn hg.integrableOn]
  exact abs_integral_le_integral_abs.trans
    (setIntegral_le_integral (hf.sub hg).abs (Eventually.of_forall fun _ => abs_nonneg _))

theorem cylinder_limit (f : ℝ → ℤ_[3] → ℝ) (hi : ∀ y, 0 < y → Integrable (f y) m3)
    (ρ : ℤ_[3] → ℝ) (hρ : Integrable ρ m3)
    (hl : Tendsto (fun y => ∫ z, |f y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0))
    (n : ℕ) (x : ZMod (3^n)) :
    Tendsto (fun y => cylinderMass m3 res3 (f y) n x) (𝓝[>] 0)
      (𝓝 (cylinderMass m3 res3 ρ n x)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact cylinder_dist_le (hi y hy) hρ n x

end
end RL
