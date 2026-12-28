import RatioLimit.Projection
import RatioLimit.Envelope
import RatioLimit.PairLimit

namespace RL
open MeasureTheory Finset Filter
open scoped Topology Classical
noncomputable section

/-- Count vertices by their last odd step, including the empty word.
As usual in Lean the real tsum is assigned zero off its convergence set. -/
def M (y : ℝ) (z : ℤ_[3]) : ℝ :=
  ∑' w : List ℕ, if res3 w.length z = offset w.length w ∧ survives y w then
    (runLength (height y w) : ℝ) else 0

def Φ (y : ℝ) (z : ℤ_[3]) := y * M y z

/-- Full first-rejection likelihood, including all overshoots. -/
def R (y : ℝ) := density (exit y)

theorem volume_density (y : ℝ) : Φ y = density (volume y) := by
  funext z
  unfold Φ M density
  rw [← tsum_mul_left]
  refine tsum_congr fun w => ?_
  unfold volume
  by_cases hz : res3 w.length z = offset w.length w
  · by_cases hs : survives y w
    · simp only [hz,hs,and_self,ite_true,weight,height,one_div,inv_pow]
      field_simp
    · simp [hs]
  · simp [hz]

theorem phi_integrable {y : ℝ} (hy : 0 < y) : Integrable (Φ y) m3 :=
  volume_density y ▸ density_integrable _ (volume_sum hy)

theorem front_integrable {y : ℝ} (hy : 0 < y) : Integrable (R y) m3 :=
  density_integrable _ (exit_sum hy).summable

theorem front_integral {y : ℝ} (hy : 0 < y) : ∫ z, R y z ∂m3 = 1 :=
  (density_integral _ (exit_sum hy).summable).trans (exit_sum hy).tsum_eq

/-- The scalar limit, proved in Scalar.lean. -/
def WrenMean (c : ℝ) : Prop :=
  Tendsto (fun y => ∫ z, Φ y z ∂m3) (𝓝[>] (0:ℝ)) (𝓝 c)

/-- Positive contraction estimate, before any pruning. -/
def TaoInput : Prop := ∃ C : ℝ, 0 ≤ C ∧ TaoMarks C

variable {F : ℝ → ℝ} {c A C : ℝ}

theorem wren_bound (hw : WrenMean c) : ∃ A : ℝ, Wren scalar c A := by
  have ht : Tendsto scalar (𝓝[>] 0) (𝓝 c) := by
    refine Tendsto.congr' ?_ hw
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<2/3)] with y hy
    rw [volume_density, density_integral _ (volume_sum hy.1),
      scalar, ite_eq_left ⟨hy.1,hy.2.le⟩]
  have h0 (t : ℝ) : 0 ≤ scalar t := by
    unfold scalar
    split
    · rename_i h
      exact tsum_nonneg (volume_nonneg h.1)
    · exact le_rfl
  have hc := ge_of_tendsto ht (Eventually.of_forall h0)
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((tendsto_order.mp ht).2 (c+1) (by linarith))
  obtain ⟨B,hB,hb⟩ := volume_uniform (show 0 < δ from hδ)
  refine ⟨B+c+1,hc,by positivity,?_,ht⟩
  intro t
  apply abs_le.mpr
  constructor
  · linarith [h0 t]
  by_cases h : 0 < t ∧ t ≤ 2/3
  · by_cases ht' : t < δ
    · have hlt : scalar t < c+1 := hd (show t ∈ Set.Ioo 0 δ from ⟨h.1,ht'⟩)
      linarith
    · rw [scalar,ite_eq_left h]
      linarith [hb t (le_of_not_gt ht')]
  · rw [scalar,ite_eq_right h]
    linarith

theorem wordMass_sum (hw : Wren F c A) (y : ℝ) (n : ℕ) (z : ZMod (3^n)) :
    Summable (fun w : List ℕ => if w.length = n then wordMass F c y n w z else 0) := by
  apply Summable.of_norm_bounded ((wordSum n).mul_right A)
  intro w
  simp only [Real.norm_eq_abs,wordProb,wordMass]
  split
  · split
    · rw [abs_mul, abs_of_nonneg (by unfold weight; positivity : 0 ≤ weight w)]
      exact mul_le_mul_of_nonneg_left (hw.bound _) (by unfold weight; positivity)
    · rw [abs_zero]
      exact mul_nonneg (by unfold weight; positivity) hw.nonneg
  · simp

theorem contrast_limit {n : ℕ} (f : ℕ → ZMod (3^n) → ℝ) (g : ZMod (3^n) → ℝ)
    (ht : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 (g x))) :
    Tendsto (fun k => contrast n (f k)) atTop (𝓝 (contrast n g)) := by
  refine tendsto_finsetSum _ fun x _ => ?_
  exact ((ht x).sub ((tendsto_finsetSum _ fun i _ => ht (x - (i.val : ZMod (3^n))*3^(n-1))).div_const _)).abs

theorem atoms_le (hw : Wren F c A) (hc : 0 ≤ C) (ht : TaoBound C)
    (y : ℝ) (n : ℕ) : contrast (n+1) (atoms F c y (n+1)) ≤ envelope F c y n := by
  let j := (n+1)/20
  let r := n+1-2*j
  have he : n+1 = r+2*j := by unfold r j; omega
  obtain ⟨seq, boxes, hlen, hl⟩ := wordMass_limit F c y (n+1) r j he (wordMass_sum hw y _)
  let f := fun k => block F c y (n+1) r (seq k) (boxes k) (pairMasks y (n+1) r j)
  refine le_of_tendsto (contrast_limit f _ hl) (Eventually.of_forall fun k => ?_)
  exact le_csSup (bounded_values hw hc ht y (n+1))
    (Or.inr ⟨j,r,seq k,boxes k,pairMasks y (n+1) r j,hlen k,he,rfl,rfl⟩)

def L1error (c y : ℝ) := ∫ z, |Φ y z - c * R y z| ∂m3

theorem l1_bound (hw : Wren scalar c A) (hc : 0 ≤ C) (ht : TaoBound C)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 2/3) : L1error c y ≤ budget scalar c y := by
  let f := density (signed c y)
  have he : f =ᵐ[m3] fun z => Φ y z - c * R y z := by
    rw [volume_density]
    exact density_sub _ _ (volume_sum hy) (exit_sum hy).summable c
  have h0 : ∫ z, f z ∂m3 = scalar y - c := by
    rw [integral_congr_ae he, integral_sub (phi_integrable hy) ((front_integrable hy).const_mul c),
      integral_const_mul, front_integral hy, mul_one, volume_density,
      density_integral _ (volume_sum hy), scalar, ite_eq_left ⟨hy,hu⟩]
  have hh (n : ℕ) : levelError (cylinderMass m3 res3 f) n ≤ envelope scalar c y n :=
    (projection_identity hy c n).le.trans (atoms_le hw hc ht y n)
  have hs := envelope_sum hw hc ht y
  have he' := Summable.of_nonneg_of_le (levelError_nonneg _) hh hs
  have h := integral_le_levels_of_generate m3 res3 f res3_generate res3_refine
    (density_integrable _ (signed_sum hy c)) he'
  rw [h0] at h
  have ha : (∫ z, |f z| ∂m3) = L1error c y := integral_congr_ae (he.mono fun _ hz => congrArg abs hz)
  rw [ha] at h
  exact h.trans (add_le_add le_rfl (he'.tsum_le_tsum hh hs))

/-- The unrestricted absolute ratio discrepancy tends to zero. -/
theorem ratio_limit_L1_of_inputs (ht : TaoInput) (hw : WrenMean c) :
    Tendsto (L1error c) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := ht
  obtain ⟨A,ha⟩ := wren_bound hw
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (uniform_pruning_limit ha hc h) (Eventually.of_forall fun y =>
      integral_nonneg (fun _ => abs_nonneg _)) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<2/3)] with y hy
  exact l1_bound ha hc (taoBound_of_marks h) hy.1 hy.2.le

end
end RL
