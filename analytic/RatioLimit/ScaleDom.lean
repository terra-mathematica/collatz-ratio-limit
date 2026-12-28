import RatioLimit.Scale

/-!
A single integrable envelope on the coarse grid controls all real scales.
The front oscillation is charged to the change in the count.
-/
namespace RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

private theorem coarse_grid (y : ℝ) (hy : 0 < y) (hu : y ≤ 1) :
    ∃ n : ℕ, (1/256:ℝ)^(n+1) ≤ y ∧ y ≤ (1/256:ℝ)^n := by
  obtain ⟨k,hk⟩ := ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/256:ℝ) by norm_num)
      (by norm_num))).2 y hy).exists
  have hex : ∃ k : ℕ, (1/256:ℝ)^k < y := ⟨k,hk⟩
  let l := Nat.find hex
  have hl : (1/256:ℝ)^l < y := Nat.find_spec hex
  have hp : 1 ≤ l := Nat.one_le_iff_ne_zero.mpr fun h => by
    rw [h,pow_zero] at hl
    exact (not_lt.mpr hu) hl
  refine ⟨l-1, ?_, ?_⟩
  · rw [Nat.sub_add_cancel hp]
    exact hl.le
  exact le_of_not_gt (Nat.find_min hex (show l-1 < l by omega))

theorem ae_all_dom (f : ℤ_[3] → ℝ) (hf : Integrable f m3)
    (hd : ∀ᵐ z ∂m3, ∀ n : ℕ, |Φ ((1/256:ℝ)^n) z| + |R ((1/256:ℝ)^n) z| ≤ f z) :
    ∃ g : ℤ_[3] → ℝ, Integrable g m3 ∧ ∀ᵐ z ∂m3, ∀ y : ℝ, 0 < y → y ≤ 1 →
      |Φ y z| + |R y z| ≤ g z := by
  refine ⟨fun z => 1025 * f z, hf.const_mul _, ?_⟩
  filter_upwards [hd,ae_scale_bounds] with z hz hs y hy hu
  obtain ⟨n,hlo,hhi⟩ := coarse_grid y hy hu
  let u := (1/256:ℝ)^(n+1)
  let v := (1/256:ℝ)^n
  have hp : 0 < u := by unfold u; positivity
  have hv : v ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have he : v = 256*u := by unfold u v; rw [pow_succ]; ring
  obtain ⟨hm,hc,_⟩ := hs u y hp hlo hu
  obtain ⟨hn,_,hr⟩ := hs y v hy hhi hv
  have hf1 : u * M u z ≤ f z :=
    (le_abs_self (Φ u z)).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hz (n+1)))
  have hf2 : |R v z| ≤ f z := (le_add_of_nonneg_left (abs_nonneg _)).trans (hz n)
  have hb : v * M y z ≤ 256*f z := by
    refine le_trans (mul_le_mul_of_nonneg_left hc (by unfold v; positivity)) ?_
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left hf1 (by norm_num)
  have hp' : |Φ y z| ≤ 256*f z := by
    rw [Φ, abs_of_nonneg (mul_nonneg hy.le hm)]
    exact (mul_le_mul_of_nonneg_right hhi hm).trans hb
  have hr' := (abs_sub_le (R y z) (R v z) (0:ℝ))
  rw [sub_zero,sub_zero] at hr'
  have hn' := mul_nonneg (show 0 ≤ v by unfold v; positivity) hn
  linarith

end
end RL
