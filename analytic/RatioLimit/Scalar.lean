import RatioLimit.ScalarLimit
import RatioLimit.ScalarBounds
import RatioLimit.ScalarIdentity

/-!
The constant in all the ratio limits is defined by a fixed interval
integral of the mean tree size. Its definition involves no limit, choice
of a subsequence, or numerical approximation.
-/
namespace RL
open Filter MeasureTheory
open scoped Topology
noncomputable section

/-- The constant is determined by the mean tree size just below the cap. -/
def cStar : ℝ := (2 - ∫ y in (2/3:ℝ)..1, meanΦ y / y) / Real.log (4/3)

/-- Scalar mean convergence for the actual Haar tree. -/
theorem wren_mean : WrenMean cStar := by
  obtain ⟨c,hc⟩ := scalar_converges meanΦ meanΦ_bound meanΦ_mono meanΦ_rec
  have he : c = cStar := mean_identity (show WrenMean c from hc)
  exact he ▸ (show WrenMean c from hc)

theorem mean_limit :
    Tendsto (fun y => ∫ z, y * M y z ∂m3) (𝓝[>] (0:ℝ)) (𝓝 cStar) :=
  wren_mean

theorem cStar_bounds : 3 ≤ cStar ∧ cStar ≤ 6 := mean_bounds_strong wren_mean

theorem cStar_pos : 0 < cStar := lt_of_lt_of_le (by norm_num) cStar_bounds.1

end
end RL
