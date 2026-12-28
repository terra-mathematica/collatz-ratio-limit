import RatioLimit.ScaleRows

/-!
Almost-everywhere summability simultaneously for all positive real scales
up to one. Grouping exits by parent also controls total variation of the
front over an interval by the change of vertex count.
-/
namespace RL
open MeasureTheory Filter
open scoped Classical Topology
noncomputable section

def counted (z : ℤ_[3]) (y : ℝ) (w : List ℕ) : ℝ := runAt z y w

theorem M_counted (z : ℤ_[3]) (y : ℝ) : M y z = ∑' w, counted z y w := by
  apply tsum_congr
  intro w
  unfold counted runAt legal3
  split_ifs <;> simp

theorem counted_nonneg (z : ℤ_[3]) (y : ℝ) (w : List ℕ) : 0 ≤ counted z y w :=
  Nat.cast_nonneg _

theorem counted_le (z : ℤ_[3]) {u v : ℝ} (hu : 0 < u) (h : u ≤ v) (hv : v ≤ 1) :
    ∀ w, counted z v w ≤ counted z u w :=
  fun w => Nat.cast_le.mpr (runAt_mono z w hu h hv)

theorem ae_counted : ∀ᵐ z ∂m3, ∀ y : ℝ, 0 < y → y ≤ 1 → Summable (counted z y) := by
  have hh : ∀ᵐ z ∂m3, ∀ n : ℕ, Summable (treeObs (legal3 z)
      (volume (1/(2:ℝ)^n))) :=
    ae_all_iff.mpr (fun n => summable_treeObs3 _ (volume_sum (by positivity)))
  filter_upwards [hh] with z hz y hy hu
  obtain ⟨n,hn⟩ := dyadic_lower hy
  let a := 1/(2:ℝ)^n
  have ha : 0 < a := by unfold a; positivity
  have hl : a ≤ y := (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr (by linarith)
  refine Summable.of_nonneg_of_le (counted_nonneg z y) (counted_le z ha hl hu) ?_
  refine ((hz n).div_const a).congr ?_
  intro w
  change treeObs (legal3 z) (volume a) w / a = _
  rw [runAt_volume, mul_div_cancel_left₀ _ ha.ne']
  rfl

variable {z : ℤ_[3]} {u v y : ℝ}

theorem row_summable (hy : 0 < y) (hu : y ≤ 1) (hs : Summable (counted z y)) :
    Summable (rowMass z y) :=
  Summable.of_nonneg_of_le (rowMass_nonneg z y) (rowMass_bound z hy hu) (hs.mul_left (3*y))

theorem rows_exit (hy : 0 < y) (hu : y ≤ 1) (hs : Summable (counted z y)) :
    Summable (treeObs (legal3 z) (exit y)) ∧ R y z = ∑' w, rowMass z y w := by
  let a := fun p : List ℕ × ℕ => p.2 :: p.1
  let f := treeObs (legal3 z) (exit y)
  have hi : Function.Injective a := by
    rintro ⟨w,e⟩ ⟨w',e'⟩ h
    obtain ⟨he,hw⟩ := List.cons.inj h
    exact Prod.ext hw he
  have hz : ∀ w ∉ Set.range a, f w = 0 := by
    intro w hw
    cases w with
    | nil => simp [f,treeObs,exit]
    | cons e w => exact (hw ⟨(w,e),rfl⟩).elim
  have hp : Function.support f ⊆ Set.range a := fun w hw => by
    by_contra hn
    exact hw (hz w hn)
  have sh : Summable (f ∘ a) :=
    (summable_prod_of_nonneg (fun p => rowExit_nonneg z y p.1 p.2)).mpr
      ⟨fun w => (rowExit_sum z hy hu w).1, row_summable hy hu hs⟩
  refine ⟨(hi.summable_iff hz).mp sh,?_⟩
  rw [R, density_treeObs3, ← hi.tsum_eq hp]
  exact sh.tsum_prod

theorem ae_scale_summable : ∀ᵐ z ∂m3, ∀ y : ℝ, 0 < y → y ≤ 1 →
    Summable (treeObs (legal3 z) (volume y)) ∧ Summable (treeObs (legal3 z) (exit y)) := by
  filter_upwards [ae_counted] with z hz y hy hu
  have hs := hz y hy hu
  exact ⟨(hs.mul_left y).congr (fun w => (runAt_volume z y w).symm),
    (rows_exit hy hu hs).1⟩

theorem scales_of_counted (hu : 0 < u) (h : u ≤ v) (hv : v ≤ 1)
    (hs : Summable (counted z u)) :
    0 ≤ M v z ∧ M v z ≤ M u z ∧ |R u z - R v z| ≤ 3 * v * (M u z - M v z) := by
  have hp := hu.trans_le h
  have ht := Summable.of_nonneg_of_le (counted_nonneg z v) (counted_le z hu h hv) hs
  have sr := row_summable hu (h.trans hv) hs
  have st := row_summable hp hv ht
  rw [M_counted,M_counted,(rows_exit hu (h.trans hv) hs).2,(rows_exit hp hv ht).2]
  refine ⟨tsum_nonneg (counted_nonneg z v),ht.tsum_le_tsum (counted_le z hu h hv) hs,?_⟩
  rw [← hs.tsum_sub ht, ← tsum_mul_left, abs_sub_le_iff, ← sr.tsum_sub st, ← st.tsum_sub sr]
  have hb : Summable (fun w => 3 * v * (counted z u w - counted z v w)) :=
    (hs.sub ht).mul_left (3 * v)
  exact ⟨(sr.sub st).tsum_le_tsum (fun w => (abs_sub_le_iff.mp (row_diff z w hu h hv)).1) hb,
    (st.sub sr).tsum_le_tsum (fun w => (abs_sub_le_iff.mp (row_diff z w hu h hv)).2) hb⟩

theorem ae_scale_bounds : ∀ᵐ z ∂m3, ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 →
    0 ≤ M v z ∧ M v z ≤ M u z ∧ |R u z - R v z| ≤ 3 * v * (M u z - M v z) := by
  filter_upwards [ae_counted] with z hz u v hu h hv
  exact scales_of_counted hu h hv (hz u hu (h.trans hv))

end
end RL
