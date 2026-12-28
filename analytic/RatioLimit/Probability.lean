import RatioLimit.Complete

/-!
Preservation of probability mass and nonnegativity by the L¹ limit.
Cylinder masses characterize any integrable density up to null sets.
-/

open Filter MeasureTheory
open scoped Topology
namespace RL
noncomputable section

theorem density_limit_nonneg (f : ℝ → ℤ_[3] → ℝ) (hi : ∀ y, 0 < y → Integrable (f y) m3)
    (ρ : ℤ_[3] → ℝ) (hρ : Integrable ρ m3)
    (hl : Tendsto (fun y => ∫ z, |f y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0))
    (hf : ∀ y, 0 < y → ∀ z, 0 ≤ f y z) : ∀ᵐ z ∂m3, 0 ≤ ρ z := by
  let g (z : ℤ_[3]) := max (-ρ z) 0
  have hg : Integrable g m3 := hρ.neg_part
  have hg0 : 0 ≤ g := fun _ => le_max_right _ _
  have he : (∫ z, g z ∂m3) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hg0)
    refine ge_of_tendsto hl ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine integral_mono hg ((hi y hy).sub hρ).abs (fun z => ?_)
    apply max_le _ (abs_nonneg _)
    exact (neg_le_sub_iff_le_add.mpr (by simpa using hf y hy z)).trans (le_abs_self _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg hg0 hg).mp he] with z hz
  exact neg_nonpos.mp (le_max_left (-ρ z) (0:ℝ) |>.trans_eq hz)

theorem density_limit_integral (f : ℝ → ℤ_[3] → ℝ) (hi : ∀ y, 0 < y → Integrable (f y) m3)
    (ρ : ℤ_[3] → ℝ) (hρ : Integrable ρ m3)
    (hl : Tendsto (fun y => ∫ z, |f y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0))
    (hm : ∀ y, 0 < y → (∫ z, f y z ∂m3) = 1) : (∫ z, ρ z ∂m3) = 1 := by
  have ht : Tendsto (fun y => ∫ z, f y z ∂m3) (𝓝[>] 0) (𝓝 (∫ z, ρ z ∂m3)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hl
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [Real.dist_eq, ← integral_sub (hi y hy) hρ]
    exact abs_integral_le_integral_abs
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hm y hy).symm

theorem density_unique {f g : ℤ_[3] → ℝ} (hf : Integrable f m3) (hg : Integrable g m3)
    (he : ∀ n x, cylinderMass m3 res3 f n x = cylinderMass m3 res3 g n x) :
    f =ᵐ[m3] g := by
  let u := fun z => f z - g z
  have hu : Integrable u m3 := hf.sub hg
  have hzero (n : ℕ) (x : ZMod (3^n)) : cylinderMass m3 res3 u n x = 0 := by
    unfold cylinderMass u
    rw [integral_sub hf.integrableOn hg.integrableOn]
    exact sub_eq_zero.mpr (he n x)
  have hmass : (∫ z, u z ∂m3) = 0 := by
    have h := hzero 0 0
    have : Subsingleton (ZMod (3^0)) := inferInstanceAs (Subsingleton (ZMod 1))
    have hall : {z | res3 0 z = 0} = Set.univ :=
      Set.eq_univ_of_forall (fun _ => Subsingleton.elim _ _)
    rwa [cylinderMass, hall, setIntegral_univ] at h
  have hz : levelError (cylinderMass m3 res3 u) = (fun _ => 0) := by
    funext n
    simp [levelError, trAverage, hzero]
  have h := integral_le_levels_of_generate m3 res3 u res3_generate res3_refine hu
    (by rw [hz]; exact summable_zero)
  rw [hmass, hz, tsum_zero, abs_zero, add_zero] at h
  have h0 : 0 ≤ fun z => |u z| := fun _ => abs_nonneg _
  have hae := (integral_eq_zero_iff_of_nonneg h0 hu.abs).mp
    (le_antisymm h (integral_nonneg h0))
  filter_upwards [hae] with z hz'
  exact sub_eq_zero.mp (abs_eq_zero.mp hz')

end
end RL
