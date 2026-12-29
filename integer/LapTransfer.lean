import IntegerRoots

/-!
The geometric reassembly of all inverse laps. A layer is already
normalized by its own initial height. This file *assumes* first-visit
limits and the decomposition of the two published series. It discharges
the infinite summation and ratio steps, including the zero-lap case.
-/
open RL Filter
open scoped Topology
namespace IntegerRoots
noncomputable section

def lap (b r : ℝ) (f : ℝ → ℝ) (y : ℝ) (j : ℕ) :=
  if j = 0 ∨ b*y ≤ r^j then r^j * f (y/r^j) else 0

def layers (b r : ℝ) (f : ℝ → ℝ) (y : ℝ) := ∑' j, lap b r f y j

theorem one_lap {b r a : ℝ} {f : ℝ → ℝ} (hr : 0 ≤ r)
    (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) (j : ℕ) :
    Tendsto (fun y => lap b r f y j) (𝓝[>] 0) (𝓝 (r^j*a)) := by
  by_cases h : r^j = 0
  · simp [lap,h]
  have hp := lt_of_le_of_ne (pow_nonneg hr j) (Ne.symm h)
  have hc : Tendsto (fun y : ℝ => y/r^j) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0) |>
        tendsto_id.mono_left).div_const (r^j)
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact div_pos (show 0 < y from hy) hp
  have ht : Tendsto (fun y : ℝ => b*y) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).const_mul b
  apply ((hf.comp hc).const_mul (r^j)).congr'
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with y hy
  exact (ite_eq_left (Or.inr (le_of_lt hy) : j = 0 ∨ b*y ≤ r^j)).symm

theorem reassemble {b r a U : ℝ} {f : ℝ → ℝ} (hr : 0 ≤ r) (hu : r < 1)
    (hb : ∀ y, 0 < y → |f y| ≤ U) (hf : Tendsto f (𝓝[>] 0) (𝓝 a)) :
    Tendsto (layers b r f) (𝓝[>] 0) (𝓝 (a/(1-r))) := by
  have hg := summable_geometric_of_lt_one hr hu
  have hm : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ j : ℕ, ‖lap b r f y j‖ ≤ r^j*U := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have py : 0 < y := hy
    have hU := (abs_nonneg _).trans (hb y py)
    intro j
    rw [Real.norm_eq_abs, lap]
    split
    · by_cases h : r^j = 0
      · simp [h]
      have hp := lt_of_le_of_ne (pow_nonneg hr j) (Ne.symm h)
      rw [abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (hb _ (div_pos py hp)) hp.le
    · rw [abs_zero]
      exact mul_nonneg (pow_nonneg hr j) hU
  have hl := tendsto_tsum_of_dominated_convergence (hg.mul_right U)
     (one_lap (b:=b) hr hf) hm
  rw [tsum_mul_right, tsum_geometric_of_lt_one hr hu, mul_comm, ← div_eq_mul_inv] at hl
  exact hl

/-- All analytic and combinatorial obligations for the first-visit route
are explicit. Here m y = y*M°(y,n), q y = y*Q°(y,n). -/
structure FirstVisitData (n : ℕ) where
  m : ℝ → ℝ
  q : ℝ → ℝ
  b : ℝ
  r : ℝ
  a : ℝ
  nonneg : 0 ≤ r
  small : r < 1
  positive : 0 < a
  bm : ∀ y, 0 < y → |m y| ≤ (n:ℝ)
  bq : ∀ y, 0 < y → |q y| ≤ 2*(n:ℝ)
  count : ∀ᶠ y in 𝓝[>] (0:ℝ), layers b r m y = y*M y n
  exit : ∀ᶠ y in 𝓝[>] (0:ℝ), layers b r q y = R y n
  first_count : Tendsto m (𝓝[>] 0) (𝓝 (cStar*a))
  first_exit : Tendsto q (𝓝[>] 0) (𝓝 a)

theorem integer_quotient_of_first_visits {n : ℕ} (d : FirstVisitData n) :
    Tendsto (fun y => y*M y n) (𝓝[>] 0) (𝓝 (cStar*d.a/(1-d.r))) ∧
    Tendsto (fun y => R y n) (𝓝[>] 0) (𝓝 (d.a/(1-d.r))) ∧
    Tendsto (fun y => y*M y n/R y n) (𝓝[>] 0) (𝓝 cStar) := by
  have hm := (reassemble (b:=d.b) d.nonneg d.small d.bm d.first_count).congr' d.count
  have hq := (reassemble (b:=d.b) d.nonneg d.small d.bq d.first_exit).congr' d.exit
  have ht := sub_pos.mpr d.small
  have hl := hm.div hq (div_pos d.positive ht).ne'
  rw [div_div_div_cancel_right₀ ht.ne', mul_div_cancel_right₀ _ d.positive.ne'] at hl
  exact ⟨hm,hq,hl⟩
end
end IntegerRoots

