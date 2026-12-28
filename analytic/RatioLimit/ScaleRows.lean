import RatioLimit.Weighted

/-!
Comparison between two real scales at a fixed ternary root. A parent has
one run length, interpreted as zero if it was never reached. Its entire
row of first exits depends on the scale only through this integer.
Whenever the row changes, the run length has dropped by at least one.
-/
namespace RL
open MeasureTheory Filter
open scoped Classical Topology
noncomputable section

def runAt (z : ℤ_[3]) (y : ℝ) (w : List ℕ) : ℕ :=
  if legal3 z w ∧ survives y w then runLength (height y w) else 0

def rowExit (z : ℤ_[3]) (y : ℝ) (w : List ℕ) (e : ℕ) :=
  treeObs (legal3 z) (exit y) (e::w)

def rowMass (z : ℤ_[3]) (y : ℝ) (w : List ℕ) := ∑' e, rowExit z y w e

variable {u v y : ℝ} {w : List ℕ} {z : ℤ_[3]}

theorem height_le_of_survives (hy : y ≤ 1) (hs : survives y w) :
    height y w ≤ 1 := by
  by_cases hn : w = []
  · subst w
    simpa [height,Cuts.total] using hy
  linarith [((survives_before hn).mp hs).2]

theorem scale_height (h : u ≤ v) (w : List ℕ) : height u w ≤ height v w := by
  unfold height
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem scale_survives (h : u ≤ v) (hs : survives v w) : survives u w := by
  induction w with
  | nil => trivial
  | cons e w ih =>
    rw [survives_cons] at hs ⊢
    exact ⟨ih hs.1,(scale_height h _).trans hs.2⟩

theorem runAt_mono (z : ℤ_[3]) (w : List ℕ) (hu : 0 < u) (h : u ≤ v) (hv : v ≤ 1) :
    runAt z v w ≤ runAt z u w := by
  by_cases hh : legal3 z w ∧ survives v w
  · have hs := scale_survives h hh.2
    rw [runAt, ite_eq_left hh, runAt, ite_eq_left ⟨hh.1,hs⟩]
    have hb := (runLength_band (height_pos hu w) (height_le_of_survives (h.trans hv) hs)).2
    have hc := (runLength_band (height_pos (hu.trans_le h) w)
      (height_le_of_survives hv hh.2)).2
    rw [← admissible_height (height_pos hu w) hb]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (scale_height h w)
      (by positivity)) (by norm_num)).trans ((admissible_height (height_pos
        (hu.trans_le h) w) hc _).mpr le_rfl)
  · simp [runAt,hh]

theorem runAt_pos (hy : 0 < y) (hu : y ≤ 1) :
    0 < runAt z y w ↔ legal3 z w ∧ survives y w := by
  by_cases h : legal3 z w ∧ survives y w
  · rw [runAt,ite_eq_left h]
    exact iff_of_true (runLength_band (height_pos hy w) (height_le_of_survives hu h.2)).1 h
  · simp [runAt,h]

theorem runAt_volume (z : ℤ_[3]) (y : ℝ) (w : List ℕ) :
    treeObs (legal3 z) (volume y) w = y * (runAt z y w : ℝ) := by
  by_cases h : legal3 z w
  · by_cases hs : survives y w
    · rw [accepted_volume h hs, runAt, ite_eq_left ⟨h,hs⟩]
    · simp [runAt,treeObs,volume,hs]
  · simp [treeObs,h,runAt]

theorem rowExit_formula (z : ℤ_[3]) (hy : 0 < y) (hu : y ≤ 1)
    (w : List ℕ) (e : ℕ) :
    rowExit z y w e = if legal3 z (e::w) ∧ 0 < runAt z y w ∧ runAt z y w ≤ e
      then 3^(e::w).length * weight (e::w) else 0 := by
  unfold rowExit treeObs
  rw [exit_cons]
  by_cases hl : legal3 z (e::w)
  · have hlw := (labels3 z).tail _ _ hl
    by_cases hs : survives y w
    · have hp : 0 < runAt z y w := (runAt_pos hy hu).mpr ⟨hlw,hs⟩
      have hb := (runLength_band (height_pos hy w) (height_le_of_survives hu hs)).2
      have he : 2/3 < height y (e::w) ↔ runAt z y w ≤ e := by
        rw [height_cons, ← not_le, admissible_height (height_pos hy w) hb,
          runAt,ite_eq_left ⟨hlw,hs⟩]
        omega
      simp [hl,hs,hp,he,mul_ite]
    · simp [hl,hs,runAt]
  · simp [hl]

theorem rowExit_nonneg (z : ℤ_[3]) (y : ℝ) (w : List ℕ) (e : ℕ) :
    0 ≤ rowExit z y w e := by
  unfold rowExit treeObs
  split
  · exact mul_nonneg (by positivity) (exit_nonneg _ _)
  · exact le_rfl

theorem rowMass_nonneg (z : ℤ_[3]) (y : ℝ) (w : List ℕ) :
    0 ≤ rowMass z y w := tsum_nonneg (rowExit_nonneg z y w)


theorem rowExit_shift_le (z : ℤ_[3]) (hy : 0 < y) (hu : y ≤ 1) (w : List ℕ)
    (e : ℕ) :
    rowExit z y w (e + runAt z y w) ≤ (3*y/2)*(1/2:ℝ)^e := by
  rw [rowExit_formula z hy hu]
  split
  · rename_i h
    obtain ⟨hl,hs⟩ := (runAt_pos hy hu).mp h.2.1
    have hb := (runLength_band (height_pos hy w) (height_le_of_survives hu hs)).2
    let k := runAt z y w
    have hk : 1 < 2^k * height y w := by
      unfold k
      rw [runAt, ite_eq_left ⟨hl,hs⟩]
      exact hb.1
    let p : ℝ := 3^w.length * weight w
    have hp : 0 ≤ p := by unfold p weight; positivity
    have hs' : p * (1/2:ℝ)^k ≤ y := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have hh := mul_le_mul_of_nonneg_left hk.le hp
      rw [mul_one,mul_comm ((2:ℝ)^k),← mul_assoc] at hh
      exact hh.trans_eq (congrArg (fun x : ℝ => x*2^k) (normalized_weight y w))
    calc
      _ = (3/2:ℝ)*(p * (1/2:ℝ)^k)*(1/2:ℝ)^e := by
        simp only [p,k,List.length_cons,weight,Cuts.total,pow_add,pow_one]
        ring
      _ ≤ (3/2:ℝ)*y*(1/2:ℝ)^e := by gcongr
      _ = _ := by ring
  · positivity

theorem rowExit_sum (z : ℤ_[3]) (hy : 0 < y) (hu : y ≤ 1) (w : List ℕ) :
    Summable (rowExit z y w) ∧ rowMass z y w ≤ 3*y := by
  let k := runAt z y w
  have hh : HasSum (fun e : ℕ => (3*y/2)*(1/2:ℝ)^e) (3*y) := by
    have hs := (hasSum_geometric_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
      (by norm_num)).mul_left (3*y/2)
    convert hs using 1
    ring
  have hs : Summable (fun e => rowExit z y w (e+k)) :=
    Summable.of_nonneg_of_le (fun _ => rowExit_nonneg _ _ _ _)
      (rowExit_shift_le z hy hu w) hh.summable
  refine ⟨(summable_nat_add_iff k).mp hs, ?_⟩
  have hr : Function.support (rowExit z y w) ⊆ Set.range (fun e => e+k) := by
    intro e he
    have hk : k ≤ e := by
      by_contra ht
      apply he
      rw [rowExit_formula z hy hu, ite_eq_right (fun h => ht h.2.2)]
    exact ⟨e-k,Nat.sub_add_cancel hk⟩
  have hi : Function.Injective (fun e => e+k) := fun _ _ h => Nat.add_right_cancel h
  unfold rowMass
  rw [← hi.tsum_eq hr]
  exact (hs.tsum_le_tsum (rowExit_shift_le z hy hu w) hh.summable).trans_eq hh.tsum_eq

theorem rowMass_zero (hy : 0 < y) (hu : y ≤ 1) (hk : runAt z y w = 0) :
    rowMass z y w = 0 := by
  simp [rowMass,rowExit_formula z hy hu,hk]

theorem rowMass_bound (z : ℤ_[3]) (hy : 0 < y) (hu : y ≤ 1) (w : List ℕ) :
    rowMass z y w ≤ (3*y)*(runAt z y w:ℝ) := by
  by_cases hk : runAt z y w = 0
  · rw [rowMass_zero hy hu hk, hk, Nat.cast_zero, mul_zero]
  have hp : 1 ≤ runAt z y w := Nat.one_le_iff_ne_zero.mpr hk
  exact (rowExit_sum z hy hu w).2.trans (le_mul_of_one_le_right
    (by positivity) (by exact_mod_cast hp))

theorem row_diff (z : ℤ_[3]) (w : List ℕ) (hu : 0 < u) (h : u ≤ v) (hv : v ≤ 1) :
    |rowMass z u w - rowMass z v w| ≤ 3*v*((runAt z u w:ℝ) - runAt z v w) := by
  have hp := hu.trans_le h
  rcases (runAt_mono z w hu h hv).eq_or_lt with he|hl
  · have eq : rowMass z u w = rowMass z v w := by
      simp only [rowMass, rowExit_formula z hp hv, rowExit_formula z hu (h.trans hv), he]
    rw [eq,he,sub_self,sub_self,mul_zero,abs_zero]
  have hl' : (runAt z v w:ℝ) + 1 ≤ runAt z u w := by exact_mod_cast Nat.succ_le_of_lt hl
  refine le_trans ?_ (le_mul_of_one_le_right (show 0 ≤ 3*v by positivity)
    (show (1:ℝ) ≤ runAt z u w - (runAt z v w:ℝ) by linarith))
  rw [abs_sub_le_iff]
  constructor
  · linarith [(rowExit_sum z hu (h.trans hv) w).2,rowMass_nonneg z v w]
  · linarith [(rowExit_sum z hp hv w).2,rowMass_nonneg z u w]

end
end RL
