import RatioLimit.Analytic

/-!
The exit measure at level n has a particularly simple long part. If
a prefix survives strictly *before* n, the first exit is either at n
or later with conditional probability one. Shorter words do not affect
the difference of the two consecutive projections.
-/

namespace RL
open MeasureTheory Finset Filter Cuts
open scoped Topology Classical
noncomputable section

theorem front_tail {y : ℝ} (hy : 0 < y) (u : List ℕ) :
    ∑' v : List ℕ, exit y (v++u) =
      if passing y u.length u then weight u else 0 := by
  by_cases hu : u = []
  · subst u
    simpa [passing, weight, total] using (exit_sum hy).tsum_eq
  by_cases hp : survives y u
  · have hh := (survives_before hu).mp hp
    have hq : HasSum (fun v => exit y (v++u)) (weight u * 1) := by
      refine ((exit_sum (height_pos hy u)).mul_left (weight u)).congr_fun ?_
      intro v
      by_cases he : v = []
      · subst v
        simp [exit_survives hp, show exit (height y u) [] = 0 by simp [exit]]
      rw [exit_cat y v u he, ite_eq_left hp]
    rw [hq.tsum_eq, mul_one, ite_eq_left hh.1]
  · rw [tsum_eq_single []]
    · rw [List.nil_append, exit]
      rw [survives_before hu] at hp
      by_cases hh : passing y u.length u
      · have hb := lt_of_not_ge (fun h => hp ⟨hh,h⟩)
        rw [ite_eq_left ⟨hu,hh,hb⟩, ite_eq_left hh]
      · simp [hh]
    intro v hne
    rw [exit_cat y v u hne, ite_eq_right hp]

theorem front_atoms {y : ℝ} (hy : 0 < y) (n : ℕ) (x : ZMod (3^n)) :
    ∑' w : List ℕ, long (exit y) n x w =
      ∑' w : List ℕ, if w.length = n then wordMass (fun _ => 1) 0 y n w x else 0 := by
  rw [split_long n _ (long_sum (exit_sum hy).summable n x)
    (fun w h => by simp [long,not_le.mpr h])]
  apply tsum_congr
  intro u
  by_cases hl : u.length = n
  · have he (v : List ℕ) : n ≤ (v ++ u).length := by simp [hl]
    simp only [ite_eq_left hl,long,ite_eq_left (he _),offset_cat u hl]
    by_cases hz : offset n u = x
    · simp only [ite_eq_left hz]
      rw [front_tail hy u]
      simp [wordMass,hz,hl]
    · simp [hz,wordMass]
  · simp [hl]

theorem front_cylinder_decomposition {y : ℝ} (hy : 0 < y) (n : ℕ) (x : ZMod (3^n)) :
    cylinderMass m3 res3 (R y) n x =
      atoms (fun _ => 1) 0 y n x + ∑' w, short (exit y) n x w := by
  have hs := (exit_sum hy).summable
  rw [R, density_cylinder _ hs, atoms, ← front_atoms hy n x,
    ← (long_sum hs n x).tsum_add (short_sum hs n x)]
  apply tsum_congr
  intro w
  simp only [long,short]
  split <;> simp

theorem front_projection_identity {y : ℝ} (hy : 0 < y) (n : ℕ) :
    levelError (cylinderMass m3 res3 (R y)) n =
      contrast (n+1) (atoms (fun _ => 1) 0 y (n+1)) := by
  unfold levelError contrast
  refine sum_congr rfl ?_
  intro x _
  simp only [trAverage, Nat.add_sub_cancel, front_cylinder_decomposition hy (n+1),
    short_translate, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  congr 1
  ring

/-- At fixed y and n every terminal height is at least y/3^n. To reuse
    the general estimate, extend the constant one by zero below that
    strictly positive threshold. This does not use a renewal hypothesis. -/
theorem front_level_le {C : ℝ} (hc : 0 ≤ C) (ht : TaoBound C) {y : ℝ} (hy : 0 < y)
    (n : ℕ) : levelError (cylinderMass m3 res3 (R y)) n ≤ cost 1 C ((n+1)/20) := by
  let a := y / 3^(n+1)
  let F : ℝ → ℝ := fun t => if a ≤ t then 1 else 0
  have ha : 0 < a := by unfold a; positivity
  have hw : Wren F 0 1 := by
    refine ⟨le_rfl, zero_le_one, ?_, ?_⟩
    · intro t
      unfold F
      split <;> simp
    · refine Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Ioo_mem_nhdsGT ha] with t ht'
      exact (ite_eq_right (not_le.mpr ht'.2)).symm
  have he : atoms (fun _ => 1) 0 y (n+1) = atoms F 0 y (n+1) := by
    funext x
    apply tsum_congr
    intro w
    have h : a ≤ y * ((2:ℝ)^total w / 3^(n+1)) := by
      unfold a
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right hy.le (one_le_pow₀ (by norm_num))) (by positivity)
    simp only [wordMass, F, ite_eq_left h]
  rw [front_projection_identity hy, he]
  exact (atoms_le hw hc ht y n).trans (envelope_bound hw hc ht y n).2

end
end RL
