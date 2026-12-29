import UniformRoot

/-!
Boundedness concerns all shortcut orbits. It permits cycles other than
the known one. If every orbit is bounded then a fixed finite set of
labels cannot supply visits to arbitrarily large roots.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

def BoundedOrbits : Prop := ∀ x : ℕ, 0 < x → ∃ B : ℕ, ∀ t : ℕ, T^[t] x ≤ B

theorem finite_bound (h : BoundedOrbits) (H : ℕ) :
    ∃ B : ℕ, ∀ x : ℕ, 0 < x → x ≤ H → ∀ t : ℕ, T^[t] x ≤ B := by
  induction H with
  | zero => exact ⟨0,fun _ _ h' => by omega⟩
  | succ H ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := h (H+1) (by omega)
    refine ⟨max B C,?_⟩
    intro x hx hh t
    rcases eq_or_lt_of_le hh with he|hl
    · subst x
      exact (hC t).trans (le_max_right _ _)
    exact (hB x hx (by omega) t).trans (le_max_left _ _)

theorem no_large_roots (h : BoundedOrbits) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, max |M 1 n| |R 1 n| < ε*n := by
  obtain ⟨H,hH⟩ := bounded_source he
  obtain ⟨B,hB⟩ := finite_bound h H
  filter_upwards [eventually_gt_atTop B] with n hn
  by_contra! hh
  have hp : 0 < n := by omega
  rw [← one_mul (M 1 n)] at hh
  obtain ⟨w,hw,hv⟩ := hH n hp 1 zero_lt_one le_rfl single_one hh
  have hl := ((mem_words zero_lt_one le_rfl).mp hw).1
  have ht := hB _ (value_pos hp hl) hv (total w)
  rw [(reaches hl).1] at ht
  omega

theorem tiny_of_bounded (h : BoundedOrbits) :
    Tendsto (fun n : ℕ => M 1 n / (n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [no_large_roots h he,eventually_gt_atTop 0] with n hh hn
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    div_lt_iff₀ (by positivity)]
  exact (le_max_left _ _).trans_lt hh

theorem exit_tiny_of_bounded (h : BoundedOrbits) :
    Tendsto (fun n : ℕ => R 1 n / (n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [no_large_roots h he,eventually_gt_atTop 0] with n hh hn
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    div_lt_iff₀ (by positivity)]
  exact (le_max_right _ _).trans_lt hh

end
end IntegerRoots.Gap.Uniform
