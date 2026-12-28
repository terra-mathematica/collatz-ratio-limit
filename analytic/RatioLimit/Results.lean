import RatioLimit.Quotient
import RatioLimit.Positivity

/-!
The results about the quotient itself use the strict positivity of
the limiting density on the units. No inverse moment of R is assumed.
-/
namespace RL
open Filter MeasureTheory
open scoped Topology
noncomputable section

theorem positive_density_of_inputs (ht : TaoInput) :
    ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧ (∀ᵐ z ∂m3.restrict units3, 0 < ρ z) ∧
    Tendsto (fun y => ∫ z, |R y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ,hρ,hl⟩ := front_L1 ht
  exact ⟨ρ,hρ,density_pos_units hρ.1 hρ.2.2.2 hρ.2.1,hl⟩

/-- Unweighted L^p convergence of the actual quotient on the units. -/
theorem quotient_limit_of_inputs {c : ℝ} (ht : TaoInput) (hw : WrenMean c) (p : ℝ) (hp : 1 ≤ p) :
    Tendsto (fun y => ∫ z in units3, |y * M y z / R y z - c|^p ∂m3)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨ρ,hρ,hpos,hl⟩ := positive_density_of_inputs ht
  exact unweighted_of_positive ht hw hρ hl hpos p hp

end
end RL
