import RatioLimit.Grid
import RatioLimit.Results

/-!
The geometric grids form a countable family. A single full-measure set
therefore works for all the tests needed in grid_interpolate.
-/
namespace RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

def gridY (j L n : ℕ) := ((j:ℝ)/L) * (1/256:ℝ)^n

def AlongGrid (c : ℝ) (ρ : ℤ_[3] → ℝ) :=
  ∀ j L : ℕ, 0 < j → j ≤ L → ∀ᵐ z ∂m3,
    Tendsto (fun n => Φ (gridY j L n) z) atTop (𝓝 (c * ρ z)) ∧
    Tendsto (fun n => R (gridY j L n) z) atTop (𝓝 (ρ z))

theorem ae_interpolate {c : ℝ} {ρ : ℤ_[3] → ℝ} (hgrid : AlongGrid c ρ)
    (hcomp : ∀ᵐ z ∂m3, ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 →
      0 ≤ M v z ∧ M v z ≤ M u z ∧ |R u z - R v z| ≤ 3 * v * (M u z - M v z)) :
    ∀ᵐ z ∂m3, Tendsto (fun y => Φ y z) (𝓝[>]0) (𝓝 (c*ρ z)) ∧
      Tendsto (fun y => R y z) (𝓝[>]0) (𝓝 (ρ z)) := by
  have hh : ∀ᵐ z ∂m3, ∀ j L : ℕ, 0 < j → j ≤ L →
      Tendsto (fun n => Φ (gridY j L n) z) atTop (𝓝 (c * ρ z)) ∧
      Tendsto (fun n => R (gridY j L n) z) atTop (𝓝 (ρ z)) := by
    refine ae_all_iff.mpr fun j => ae_all_iff.mpr fun L => ?_
    by_cases hj : 0 < j
    · by_cases hL : j ≤ L
      · exact (hgrid j L hj hL).mono fun _ hz _ _ => hz
      · exact Eventually.of_forall fun _ _ h => False.elim (hL h)
    · exact Eventually.of_forall fun _ h => False.elim (hj h)
  filter_upwards [hh,hcomp] with z hz hc
  exact grid_interpolate (M := fun y => M y z) (R := fun y => R y z)
    (r := 1/256) (K := 3) (by norm_num) (by norm_num) (by norm_num)
    (fun u v hu huv _ hv => hc u v hu huv hv) hz

end
end RL
