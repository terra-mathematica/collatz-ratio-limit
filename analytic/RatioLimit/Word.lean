import RatioLimit.Blocks

open Cuts
open scoped Classical
noncomputable section
namespace RL

/-- Ceiling tests up to, but excluding, level n. The gap encoded by e is e+1. -/
def passing (y : ℝ) (n : ℕ) : List ℕ → Prop
  | [] => True
  | e :: w => passing y n w ∧
      (w.length+1 < n → y * ((2:ℝ)^total (e::w) / 3^(w.length+1)) ≤ 2/3)

/-- Signed contribution at level n of the reversed word w. -/
def wordMass (F : ℝ → ℝ) (c y : ℝ) (n : ℕ) (w : List ℕ) (z : ZMod (3^n)) : ℝ :=
  if passing y n w ∧ offset n w = z then
    weight w * (F (y * ((2:ℝ)^total w / 3^n)) - c)
  else 0

end RL
