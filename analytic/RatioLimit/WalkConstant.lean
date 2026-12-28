import RatioLimit.ScalarWalk
import RatioLimit.WalkPaths

namespace RL
open Filter
open scoped Topology
noncomputable section

/-- Average the minimum prefix product over fair words with factors 2 and 2/3.
The empty prefix contributes 1 to the minimum. -/
theorem walk_constant :
    Tendsto (fun n : ℕ => (∑ w : Fin n → Bool, walkPrefixMin (List.ofFn w)) / (2:ℝ)^n)
      atTop (𝓝 (cStar * Real.log (4/3) / 2)) :=
  walkMean_limit.congr' (Eventually.of_forall fun n =>
    walk_paths walkMean (fun _ => rfl) (fun _ _ => rfl) n)

/-- A quantitative form of the finite-word characterization. -/
theorem walk_constant_error (n : ℕ) :
    let W := (∑ w : Fin n → Bool, walkPrefixMin (List.ofFn w)) / (2:ℝ)^n
    0 ≤ W - cStar * Real.log (4/3) / 2 ∧
    W - cStar * Real.log (4/3) / 2 ≤ 2 * ((Real.sqrt (1/2) + Real.sqrt (3/2))/2)^n := by
  dsimp only
  rw [← walk_paths walkMean (fun _ => rfl) (fun _ _ => rfl) n]
  exact walkMean_error n

end
end RL
