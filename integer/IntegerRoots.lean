import RatioLimit.Unconditional

/-!
For use with Terra Mathematica, collatz-ratio-limit v1.0.0.
The model, rooted at the actual natural cast in the 3-adics.
The estimates in this file do not assume convergence for any orbit.
-/
namespace IntegerRoots
open RL
open scoped Classical Topology
noncomputable section

theorem digits {z : ℤ_[3]} {w : List ℕ} {a : ℕ} (h : coord3 z w = a) :
    label3 z w = a % 9 := by
  rw [label3, h, res3, map_natCast, ZMod.val_natCast]
  rfl

theorem next_nat {z : ℤ_[3]} {w : List ℕ} {a e : ℕ}
    (hc : coord3 z w = a) (hl : legal3 z (e::w)) :
    ∃ b : ℕ, coord3 z (e::w) = b ∧ 3*b+1 = 2^(e+1)*a := by
  have ha := ((labels3 z).step e w ((labels3 z).tail e w hl)).mp hl
  rw [Front.admissible, digits hc, Nat.mul_mod] at ha
  have hm : (2^(e+1)*a)%3 = 1 := by
    rw [Nat.mul_mod, ← Nat.mod_mod_of_dvd a (by decide : 3 ∣ 9)]
    exact ha
  let b := (2^(e+1)*a)/3
  have he : 3*b+1 = 2^(e+1)*a := by unfold b; omega
  refine ⟨b, ?_, he⟩
  have he' : (3:ℤ_[3])*b+1 = 2^(e+1)*(a:ℤ_[3]) := by exact_mod_cast he
  have hs := coord3_step z e w hl
  rw [hc, ← he'] at hs
  exact mul_left_cancel₀ (by norm_num : (3:ℤ_[3]) ≠ 0) (add_right_cancel hs)

/-- Each admitted odd step uses at least one half unit of the initial
    budget n/y. No simple-path or cycle assumption is required. -/
theorem budget {n : ℕ} {y : ℝ} (hy : 0 < y) {w : List ℕ}
    (hl : legal3 n w) (hs : survives y w) :
    ∃ a : ℕ, coord3 n w = a ∧
      (a:ℝ) / height y w + (w.length : ℝ)/2 ≤ (n:ℝ)/y := by
  induction w with
  | nil =>
    refine ⟨n, coord3_root _, ?_⟩
    simp [height, Cuts.total]
  | cons e w ih =>
    obtain ⟨hp, htop⟩ := (survives_cons y e w).mp hs
    obtain ⟨a, ha, bound⟩ := ih ((labels3 (n:ℤ_[3])).tail e w hl) hp
    obtain ⟨b,hb,he⟩ := next_nat ha hl
    have hr : 3*(b:ℝ)+1 = 2^(e+1)*(a:ℝ) := by exact_mod_cast he
    have hpos := height_pos hy (e::w)
    have hcost : 1/2 ≤ 1/(3 * height y (e::w)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hid : (b:ℝ)/height y (e::w) + 1/(3*height y (e::w)) =
        (a:ℝ)/height y w := by
      rw [height_cons]
      have h := height_pos hy w
      field_simp
      linarith
    refine ⟨b, hb, ?_⟩
    rw [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem depth {n : ℕ} {y : ℝ} (hy : 0 < y) {w : List ℕ}
    (hl : legal3 n w) (hs : survives y w) :
    w.length ≤ ⌈2*((n:ℝ)/y)⌉₊ := by
  obtain ⟨a,_,h⟩ := budget hy hl hs
  have hp := height_pos hy w
  have h' : (w.length:ℝ) ≤ 2*((n:ℝ)/y) := by
    linarith [show 0 ≤ (a:ℝ)/height y w by positivity]
  exact_mod_cast h'.trans (Nat.le_ceil _)

private theorem controlled {n N : ℕ} {p : List ℕ → ℝ}
    (hp : Summable p) (h0 : ∀ w, 0 ≤ p w)
    (bound : ∀ w, legal3 n w → p w ≠ 0 → w.length ≤ N) :
    Summable (treeObs (legal3 n) p) := by
  refine Summable.of_nonneg_of_le ?_ ?_ (hp.mul_left ((3:ℝ)^N))
  · intro w
    unfold treeObs
    split
    · exact mul_nonneg (by positivity) (h0 w)
    · exact le_rfl
  · intro w
    unfold treeObs
    split
    · rename_i hl
      by_cases he : p w = 0
      · simp [he]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (bound w hl he)) (h0 w)
    · exact mul_nonneg (by positivity) (h0 w)

theorem volume_at_nat (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable (treeObs (legal3 n) (volume y)) := by
  apply controlled (N := ⌈2*((n:ℝ)/y)⌉₊) (volume_sum hy) (volume_nonneg hy)
  intro w hl hw
  apply depth hy hl
  by_contra h
  exact hw (by simp [volume, h])

theorem exit_at_nat (n : ℕ) {y : ℝ} (hy : 0 < y) :
    Summable (treeObs (legal3 n) (exit y)) := by
  apply controlled (N := ⌈2*((n:ℝ)/y)⌉₊ + 1) (exit_sum hy).summable (exit_nonneg y)
  rintro (_|⟨e,w⟩) hl hw
  · simp
  have hs : survives y w := by
    by_contra h
    exact hw (by simp [exit_cons,h])
  exact Nat.succ_le_succ (depth hy ((labels3 (n:ℤ_[3])).tail e w hl) hs)

/-- The bounds from the finite live-tree theorem hold at EVERY positive
    integer unit, even on a cycle, at all real caps in the allowed range. -/
theorem comparison (n : ℕ) (hn : n % 3 ≠ 0) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    0 < R y n ∧ 0 < y*M y n ∧ R y n ≤ 2*(y*M y n) ∧ y*M y n ≤ 40*R y n := by
  have h : label3 n [] % 3 ≠ 0 := by
    rw [digits (a := n) (coord3_root _)]
    omega
  have a := tree_of_summable hy hu (labels3 (n:ℤ_[3])) h (volume_at_nat n hy) (exit_at_nat n hy)
  rw [← density_treeObs3, ← density_treeObs3, ← volume_density] at a
  exact unitTree_bounds a
end
end IntegerRoots

