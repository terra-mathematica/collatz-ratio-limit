import RatioLimit.Analytic
import RatioLimit.FrontLevel

namespace RL
open Filter MeasureTheory Finset
open scoped Topology Classical
noncomputable section

/-- Distribution of the first n ternary digits, without the real ceiling. -/
def syracuse (n : ℕ) (x : ZMod (3^n)) : ℝ :=
  ∑' w : List ℕ, if w.length = n ∧ offset n w = x then weight w else 0

theorem height_small (w : List ℕ) : ∀ᶠ y : ℝ in 𝓝[>] 0, height y w ≤ 2/3 := by
  have hh : Tendsto (fun y : ℝ => height y w) (𝓝[>] 0) (𝓝 0) := by
    unfold height
    simpa only [zero_mul, id_eq] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const ((2:ℝ)^Cuts.total w / 3^w.length)
  exact (hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 2/3))).mono fun _ h => le_of_lt h

theorem passes_small (w : List ℕ) : ∀ᶠ y : ℝ in 𝓝[>] 0, survives y w := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => trivial
  | cons e w ih =>
    filter_upwards [ih, height_small (e::w)] with y h h' using (survives_cons _ _ _).mpr ⟨h,h'⟩

theorem before_small (n : ℕ) (w : List ℕ) : ∀ᶠ y : ℝ in 𝓝[>] 0, passing y n w := by
  induction w with
  | nil => exact Eventually.of_forall fun _ => trivial
  | cons e w ih =>
    filter_upwards [ih, height_small (e::w)] with y h h'
    rw [passing]
    exact ⟨h,fun _ => h'⟩

theorem fixed_word_limit (n : ℕ) (x : ZMod (3^n)) :
    Tendsto (fun y => atoms (fun _ => 1) 0 y n x) (𝓝[>] 0) (𝓝 (syracuse n x)) := by
  refine tendsto_tsum_of_dominated_convergence (wordSum n) ?_ ?_
  · intro w
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [before_small n w] with y hy
    simp [wordMass,hy,ite_and]
  · refine Eventually.of_forall fun y w => ?_
    have hp : 0 ≤ weight w := by unfold weight; positivity
    simp only [wordMass,wordProb,Real.norm_eq_abs, sub_zero,mul_one]
    split_ifs <;> simp_all [abs_of_nonneg hp]

def prior (n : ℕ) (w : List ℕ) := if w.length < n then weight w else 0

theorem prior_sum (n : ℕ) : Summable (prior n) := by
  induction n with
  | zero => unfold prior; simp
  | succ n ih =>
    refine (ih.add (wordSum n)).congr fun w => ?_
    unfold prior wordProb
    split_ifs <;> first | omega | simp

theorem fixed_short_limit (n : ℕ) (x : ZMod (3^n)) :
    Tendsto (fun y => ∑' w, short (exit y) n x w) (𝓝[>] 0) (𝓝 0) := by
  refine sum_zero_limit (fun y => short (exit y) n x) (prior n) (prior_sum n) ?_ ?_
  · intro y w
    by_cases h : n ≤ w.length
    · simp [short,h,prior,not_lt.mpr h]
    rw [prior, ite_eq_left (lt_of_not_ge h), short,ite_eq_right h]
    have hp : 0 ≤ weight w := by unfold weight; positivity
    unfold exit
    split_ifs
    all_goals first | exact ⟨div_nonneg hp (by positivity),div_le_self hp (one_le_pow₀ (by norm_num))⟩
                    | simp [hp]
  intro w
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [passes_small w] with y h
  simp [short,exit_survives h]

theorem front_limit (n : ℕ) (x : ZMod (3^n)) :
    Tendsto (fun y => cylinderMass m3 res3 (R y) n x) (𝓝[>] 0) (𝓝 (syracuse n x)) := by
  have hh := (fixed_word_limit n x).add (fixed_short_limit n x)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using
    (front_cylinder_decomposition (show 0 < y from hy) n x).symm

end
end RL
