import RatioLimit.Unconditional

/-!
Scalar transfer for finite arrays of signed sources.

The coefficients are grouped before taking absolute values. Uniform
boundedness of that total variation and concentration at positive heights
tending to zero are hypotheses. The kernel is the published Haar mean.
-/
open RL Filter
open scoped Topology
namespace IntegerRoots
noncomputable section

/-- Arrays on an arbitrary parameter filter. Only the finite support at
each index enters, so its cardinality may increase without bound. -/
structure SourceArray {α ι : Type*} (l : Filter α) where
  support : α → Finset ι
  coeff : α → ι → ℝ
  ht : α → ι → ℝ
  pos : ∀ x, ∀ i ∈ support x, 0 < ht x i
  bound : ∃ B : ℝ, ∀ x, ∑ i ∈ support x, |coeff x i| ≤ B
  high : ∀ δ : ℝ, 0 < δ → Tendsto
    (fun x => ∑ i ∈ support x, if δ ≤ ht x i then |coeff x i| else 0) l (𝓝 0)

variable {α ι : Type*} {l : Filter α}

private theorem scalar_error_bound {y : ℝ} (hy : 0 < y) : |meanΦ y - cStar| ≤ 48 := by
  obtain ⟨hl,hu⟩ := cStar_bounds
  by_cases h : y ≤ 1
  · obtain ⟨ha,hb⟩ := meanΦ_bound y hy h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [meanΦ_zero (lt_of_not_ge h)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The signed mean error tends to zero, with no hypothesis on convergence
of the signed totals. -/
theorem source_error_limit (d : SourceArray (ι := ι) l) :
    Tendsto (fun x => ∑ i ∈ d.support x,
      d.coeff x i * (meanΦ (d.ht x i) - cStar)) l (𝓝 0) := by
  obtain ⟨B,hB⟩ := d.bound
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  let η := ε / (2 * (|B| + 1))
  have hη : 0 < η := by unfold η; positivity
  have hb : B * η < ε / 2 := by
    have hu : (|B| + 1) * η = ε / 2 := by
      unfold η
      have hb' : |B| + 1 ≠ 0 := by positivity
      field_simp
    rw [← hu]
    exact mul_lt_mul_of_pos_right (by linarith [le_abs_self B]) hη
  have hlim : Tendsto meanΦ (𝓝[>] (0:ℝ)) (𝓝 cStar) := mean_limit
  obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim η hη
  filter_upwards [(d.high δ hδ).eventually
    (gt_mem_nhds (show (0:ℝ) < ε / 96 by positivity))] with x hx
  rw [Real.dist_eq, sub_zero]
  let cut (i : ι) : ℝ := if δ ≤ d.ht x i then |d.coeff x i| else 0
  change (∑ i ∈ d.support x, cut i) < ε / 96 at hx
  calc
    _ ≤ ∑ i ∈ d.support x, |d.coeff x i * (meanΦ (d.ht x i) - cStar)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ d.support x, (|d.coeff x i| * η + cut i * 48) := by
      refine Finset.sum_le_sum ?_
      intro i hi
      have hp := d.pos x i hi
      rw [abs_mul]
      by_cases h : δ ≤ d.ht x i
      · have hb' := mul_le_mul_of_nonneg_left (scalar_error_bound hp) (abs_nonneg (d.coeff x i))
        simp only [cut, ite_eq_left h]
        exact hb'.trans (le_add_of_nonneg_left (mul_nonneg (abs_nonneg _) hη.le))
      · have hs : dist (d.ht x i) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hp]
          exact lt_of_not_ge h
        have hsmall := hd (show d.ht x i ∈ Set.Ioi (0:ℝ) from hp) hs
        rw [Real.dist_eq] at hsmall
        simp only [cut, ite_eq_right h, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left hsmall.le (abs_nonneg _)
    _ < ε := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right (hB x) hη.le]

/-- If the total signed source strength converges, its Haar-weighted
count converges to the same limit times the ratio-limit constant. -/
theorem source_count_limit (d : SourceArray (ι := ι) l) {a : ℝ}
    (h : Tendsto (fun x => ∑ i ∈ d.support x, d.coeff x i) l (𝓝 a)) :
    Tendsto (fun x => ∑ i ∈ d.support x,
      d.coeff x i * meanΦ (d.ht x i)) l (𝓝 (cStar * a)) := by
  have ht := (source_error_limit d).add (h.const_mul cStar)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with x
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

end
end IntegerRoots
