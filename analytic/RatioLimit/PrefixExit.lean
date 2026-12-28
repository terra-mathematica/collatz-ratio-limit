import RatioLimit.Word
import RatioLimit.PrefixSurvival

open Cuts
open scoped Classical
noncomputable section
namespace RL

def height (y : ℝ) (w : List ℕ) := y * ((2:ℝ)^total w / 3^w.length)

def exit (y : ℝ) (w : List ℕ) :=
  if w ≠ [] ∧ passing y w.length w ∧ 2/3 < height y w then weight w else 0

def survives (y : ℝ) (w : List ℕ) := passing y (w.length+1) w

theorem passing_above (y : ℝ) (w : List ℕ) {n : ℕ} (h : w.length < n) :
    passing y n w ↔ survives y w := by
  induction w generalizing n with
  | nil => simp [survives,passing]
  | cons e w ih =>
    simp only [List.length_cons] at h
    change passing y n (e::w) ↔ passing y (w.length+1+1) (e::w)
    rw [passing,passing,ih (by omega),ih (n := w.length+1+1) (by omega)]
    simp [h]

theorem survives_cons (y : ℝ) (e : ℕ) (w : List ℕ) :
    survives y (e::w) ↔ survives y w ∧ height y (e::w) ≤ 2/3 := by
  change passing y (w.length+1+1) (e::w) ↔ _
  rw [passing,passing_above y w (by omega)]
  simp [height]

theorem exit_cons (y : ℝ) (e : ℕ) (w : List ℕ) :
    exit y (e::w) =
      if survives y w ∧ 2/3 < height y (e::w) then weight (e::w) else 0 := by
  unfold exit
  simp only [List.length_cons, passing, Nat.lt_irrefl, false_implies, and_true,
    ne_eq, List.cons_ne_nil, not_false_eq_true, true_and]
  rfl

theorem exit_nonneg (y : ℝ) (w : List ℕ) : 0 ≤ exit y w := by
  unfold exit weight
  split <;> positivity

end RL
