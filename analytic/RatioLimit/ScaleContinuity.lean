import RatioLimit.Scale

/-!
For every root in the common full-measure set, and every y in (0,1],
both counts and exit weights are locally constant to the left of y.
Equality at a threshold retains the corresponding vertex.
-/
namespace RL
open MeasureTheory Filter
open scoped Classical Topology
noncomputable section

private theorem left_height (y : ℝ) (w : List ℕ) :
    Tendsto (fun t => height t w) (𝓝[≤] y) (𝓝 (height y w)) := by
  unfold height
  exact (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iic y)
    (tendsto_id (x := 𝓝 y))).mul_const _

private theorem left_fails {y : ℝ} {w : List ℕ} (h : ¬ survives y w) :
    ∀ᶠ t : ℝ in 𝓝[≤] y, ¬ survives t w := by
  induction w with
  | nil => exact False.elim (h trivial)
  | cons e w ih =>
    rw [survives_cons] at h
    by_cases hw : survives y w
    · have ht := lt_of_not_ge (fun h' => h ⟨hw,h'⟩)
      filter_upwards [(left_height y (e::w)).eventually_const_lt ht] with t hh
      exact fun he => (not_le.mpr hh) ((survives_cons t e w).mp he).2
    · filter_upwards [ih hw] with t hh
      exact fun he => hh ((survives_cons t e w).mp he).1

theorem left_runAt (z : ℤ_[3]) (w : List ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    ∀ᶠ t : ℝ in 𝓝[≤] y, runAt z t w = runAt z y w := by
  by_cases hl : legal3 z w
  · by_cases hs : survives y w
    · have hb := (runLength_band (height_pos hy w) (height_le_of_survives hu hs)).2
      let k := runLength (height y w)
      have ht := ((left_height y w).const_mul ((2:ℝ)^k)).eventually_const_lt hb.1
      filter_upwards [ht, Ioc_mem_nhdsLE hy] with t hh hty
      refine le_antisymm ?_ (runAt_mono z w hty.1 hty.2 hu)
      have hs' := scale_survives hty.2 hs
      rw [runAt, ite_eq_left ⟨hl,hs'⟩, runAt, ite_eq_left ⟨hl,hs⟩]
      have he : ∃ k : ℕ, 1 < 2^k * height t w := ⟨k,hh⟩
      rw [runLength, dite_eq_left he]
      exact Nat.find_min' he hh
    · filter_upwards [left_fails hs] with t ht
      simp [runAt,hs,ht]
  · exact Eventually.of_forall fun _ => by simp [runAt,hl]

theorem left_counts {z : ℤ_[3]} {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (hs : Summable (counted z (y/2))) :
    ∀ᶠ t : ℝ in 𝓝[≤] y, M t z = M y z := by
  have hf := eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  have he : ∀ᶠ t : ℝ in 𝓝[≤] y, ∀ w ∈ {w | ¬counted z (y/2) w < 1},
      runAt z t w = runAt z y w :=
    hf.eventually_all.mpr fun w _ => left_runAt z w hy hu
  filter_upwards [he,Ioc_mem_nhdsLE (show y/2 < y by linarith)] with t het hty
  rw [M_counted,M_counted]
  apply tsum_congr
  intro w
  by_cases hw : counted z (y/2) w < 1
  · have hh : runAt z (y/2) w < 1 := by exact_mod_cast (show (runAt z (y/2) w:ℝ) < 1 from hw)
    have h1 := runAt_mono z w (show 0 < y/2 by positivity) hty.1.le (hty.2.trans hu)
    have h2 := runAt_mono z w (show 0 < t by linarith [hty.1]) hty.2 hu
    exact congrArg Nat.cast (show runAt z t w = runAt z y w by omega)
  · exact congrArg Nat.cast (het w hw)

theorem ae_scale_constant : ∀ᵐ z ∂m3, ∀ y : ℝ, 0 < y → y ≤ 1 →
    ∀ᶠ t : ℝ in 𝓝[≤] y, M t z = M y z ∧ R t z = R y z := by
  filter_upwards [ae_counted,ae_scale_bounds] with z hs hb y hy hu
  have hc := left_counts hy hu (hs (y/2) (by positivity) (by linarith))
  filter_upwards [hc,Ioc_mem_nhdsLE hy] with t ht hty
  have hr := (hb t y hty.1 hty.2 hu).2.2
  rw [ht,sub_self,mul_zero] at hr
  exact ⟨ht,sub_eq_zero.mp (abs_nonpos_iff.mp hr)⟩

theorem ae_scale_continuous : ∀ᵐ z ∂m3, ∀ y : ℝ, 0 < y → y ≤ 1 →
    ContinuousWithinAt (fun t => Φ t z) (Set.Iic y) y ∧
    ContinuousWithinAt (fun t => R t z) (Set.Iic y) y := by
  filter_upwards [ae_scale_constant] with z hz y hy hu
  have h := hz y hy hu
  have hm : Tendsto (fun t => M t z) (𝓝[≤] y) (𝓝 (M y z)) :=
    tendsto_const_nhds.congr' (h.mono fun _ he => he.1.symm)
  exact ⟨(continuousWithinAt_id.tendsto.mul hm),
    tendsto_const_nhds.congr' (h.mono fun _ he => he.2.symm)⟩

end
end RL
