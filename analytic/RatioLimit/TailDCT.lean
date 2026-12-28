import RatioLimit.ScaleSup
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The supremum covers the whole continuum of scales up to y. A common
full-measure set for the envelope and pointwise limit is used before
the supremum is taken. Dominated convergence then applies to its integral.
-/
namespace RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

theorem leftSup_bound (F : ℝ → ℤ_[3] → ℝ) (g : ℤ_[3] → ℝ) {z : ℤ_[3]}
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ F t z ∧ F t z ≤ g z)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    0 ≤ leftSup F y z ∧ leftSup F y z ≤ g z := by
  let f := fun t : Set.Ioc (0:ℝ) y => F t z
  have ht (t : Set.Ioc (0:ℝ) y) : f t ≤ g z := (hb _ t.2.1 (t.2.2.trans hu)).2
  have hs : BddAbove (Set.range f) := ⟨g z,Set.forall_mem_range.mpr ht⟩
  let u : Set.Ioc (0:ℝ) y := ⟨y,hy,le_rfl⟩
  have : Nonempty (Set.Ioc (0:ℝ) y) := ⟨u⟩
  exact ⟨(hb y hy hu).1.trans (le_ciSup hs u), ciSup_le ht⟩

theorem leftSup_zero (F : ℝ → ℤ_[3] → ℝ) (g : ℤ_[3] → ℝ) {z : ℤ_[3]}
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ F t z ∧ F t z ≤ g z)
    (hl : Tendsto (fun t => F t z) (𝓝[>]0) (𝓝 0)) :
    Tendsto (fun y => leftSup F y z) (𝓝[>]0) (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with y hy using
      hl'.trans_le (leftSup_bound F g hb hy.1 hy.2).1
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ((tendsto_order.mp hl).2 _ (half_pos hε))
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ from hδ)] with y hy
  have : Nonempty (Set.Ioc (0:ℝ) y) := ⟨⟨y,hy.1,le_rfl⟩⟩
  refine lt_of_le_of_lt (ciSup_le ?_) (half_lt_self hε)
  intro t
  exact le_of_lt (hd (show (t:ℝ) ∈ Set.Ioo 0 δ from ⟨t.2.1,t.2.2.trans_lt hy.2⟩))

variable (F : ℝ → ℤ_[3] → ℝ)
  (hm : ∀ t : ℝ, 0 < t → t ≤ 1 → AEMeasurable (F t) m3)
  (hc : ∀ᵐ z ∂m3, ∀ t : ℝ, 0 < t → t ≤ 1 →
    ContinuousWithinAt (fun s => F s z) (Set.Iic t) t)
  (g : ℤ_[3] → ℝ) (hg : Integrable g m3)
  (hb : ∀ᵐ z ∂m3, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ F t z ∧ F t z ≤ g z)

include hb in
theorem leftSup_norm {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    ∀ᵐ z ∂m3, ‖leftSup F y z‖ ≤ g z := by
  filter_upwards [hb] with z hz
  obtain ⟨h0,h1⟩ := leftSup_bound F g hz hy hu
  rwa [Real.norm_eq_abs,abs_of_nonneg h0]

include hm hc hg hb in
theorem leftSup_integrable {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) : Integrable (leftSup F y) m3 := by
  have hh : ∀ᵐ z ∂m3, ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → F t z ≤ B :=
    hb.mono fun z hz => ⟨g z, fun t ht hut => (hz t ht hut).2⟩
  exact hg.mono' (leftSup_measurable F hm hc hh hy hu).aestronglyMeasurable
    (leftSup_norm F g hb hy hu)

include hm hc hg hb in
theorem leftSup_dct (hl : ∀ᵐ z ∂m3, Tendsto (fun t => F t z) (𝓝[>]0) (𝓝 0)) :
    Tendsto (fun y => ∫ z, leftSup F y z ∂m3) (𝓝[>]0) (𝓝 0) := by
  have hv : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ y ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
  have h := tendsto_integral_filter_of_dominated_convergence
    (F := leftSup F) (f := fun _ => 0) g (hv.mono fun _ hy =>
      (leftSup_integrable F hm hc g hg hb hy.1 hy.2).aestronglyMeasurable)
    (hv.mono fun _ hy => leftSup_norm F g hb hy.1 hy.2) hg
    ((hb.and hl).mono fun _ hz => leftSup_zero F g hz.1 hz.2)
  simpa only [integral_zero] using h

end
end RL
