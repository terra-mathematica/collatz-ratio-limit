import RatioLimit.FourMap
import RatioLimit.OrbitFour
import RatioLimit.HaarWords

/-!
An integrable function supported on the units and invariant a.e. under
multiplication by four is constant a.e. on each of the two unit classes.
-/

namespace RL
open MeasureTheory
noncomputable section

theorem res3_one_four (z : ℤ_[3]) : res3 1 (four z) = res3 1 z := by
  rw [res3_four, show (4 : ZMod (3^1)) = 1 by decide, one_mul]

private theorem zero_on_nonunits {g : ℤ_[3] → ℝ} (h0 : ∀ z, res3 1 z = 0 → g z = 0)
    (n : ℕ) (hn : 1 ≤ n) (x : ZMod (3^n)) (hx : (x.cast : ZMod (3^1)) = 0) :
    cylinderMass m3 res3 g n x = 0 := by
  calc
    _ = ∫ _ in {z | res3 n z = x}, (0 : ℝ) ∂m3 := by
      refine setIntegral_congr_fun (measurable_cylinder res3_generate n x) ?_
      intro z hz
      apply h0
      change res3 n z = x at hz
      rw [← res3_cast hn,hz,hx]
    _ = _ := integral_zero _ _

private theorem invariant_mass_zero {g : ℤ_[3] → ℝ} (hg : Integrable g m3)
    (h0 : ∀ z, res3 1 z = 0 → g z = 0) (he : ∀ᵐ z ∂m3, g (four z) = g z)
    (hm : ∀ x, cylinderMass m3 res3 g 1 x = 0) :
    ∀ n x, cylinderMass m3 res3 g n x = 0 := by
  have hr := cylinderMass_refine m3 res3 g (measurable_cylinder res3_generate) res3_refine hg
  have h4 (n : ℕ) (x : ZMod (3^n)) :
      cylinderMass m3 res3 g n (4*x) = cylinderMass m3 res3 g n x := by
    rw [← four_mass hg]
    exact integral_congr_ae (ae_restrict_of_ae he)
  intro n
  cases n with
  | zero =>
    intro x
    rw [← hr]
    simp [hm]
  | succ k =>
    induction k with
    | zero => exact hm
    | succ k ih =>
      intro x
      have h := four_flat k _ _ (h4 _) (zero_on_nonunits h0 _ (by omega)) (hr _) x
      rw [ih] at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem four_invariant_step {g : ℤ_[3] → ℝ} (hg : Integrable g m3)
    (h0 : ∀ z, res3 1 z = 0 → g z = 0) (he : ∀ᵐ z ∂m3, g (four z) = g z) :
    ∀ᵐ z ∂m3, g z = 3 * cylinderMass m3 res3 g 1 (res3 1 z) := by
  let c (x : ZMod (3^1)) := 3 * cylinderMass m3 res3 g 1 x
  let u := fun z => g z - c (res3 1 z)
  have hc := integrable_res3 1 c
  have hu : Integrable u m3 := hg.sub hc
  have hu0 (z : ℤ_[3]) (hz : res3 1 z = 0) : u z = 0 := by
    have hm := zero_on_nonunits h0 1 le_rfl 0 (by rw [ZMod.cast_zero])
    simp [u,c,hz,hm,h0 z hz]
  have hue : ∀ᵐ z ∂m3, u (four z) = u z := by
    filter_upwards [he] with z hz
    simp only [u,hz,res3_one_four]
  have hum (x : ZMod (3^1)) : cylinderMass m3 res3 u 1 x = 0 := by
    have hi : (∫ z in {z | res3 1 z = x}, c (res3 1 z) ∂m3) =
        (∫ _ in {z | res3 1 z = x}, c x ∂m3) := by
      apply setIntegral_congr_fun (measurable_cylinder res3_generate 1 x)
      intro z hz
      exact congrArg c hz
    unfold u
    rw [cylinderMass,integral_sub hg.integrableOn hc.integrableOn,hi,
      setIntegral_const,smul_eq_mul,m3_cylinder]
    unfold c cylinderMass
    ring
  have hz : u =ᵐ[m3] (fun _ => (0:ℝ)) := by
    refine density_unique hu (integrable_const 0) (fun n x => ?_)
    rw [invariant_mass_zero hu hu0 hue hum]
    exact (integral_zero _ _).symm
  filter_upwards [hz] with z hz'
  exact sub_eq_zero.mp hz'

end
end RL
