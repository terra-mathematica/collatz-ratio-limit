import RatioLimit.Probability

/-!
Multiplication by four preserves ternary Haar probability. The resulting
change of variables works on every cylinder. A signed L¹ density which
has nonnegative integral over every cylinder is nonnegative a.e.
-/
namespace RL
open MeasureTheory Finset
noncomputable section

def four (z : ℤ_[3]) := 4 * z

theorem four_unit (n : ℕ) : IsUnit (4 : ZMod (3^n)) := by
  exact_mod_cast (ZMod.isUnit_iff_coprime 4 (3^n)).mpr ((show Nat.Coprime 4 3 by decide).pow_right n)

theorem res3_four (n : ℕ) (z : ℤ_[3]) : res3 n (four z) = 4 * res3 n z := by
  simp only [res3, four, map_mul, map_ofNat]

theorem four_preimage (n : ℕ) (x : ZMod (3^n)) :
    four ⁻¹' {z | res3 n z = 4*x} = {z | res3 n z = x} := by
  ext z
  change res3 n (four z) = _ ↔ res3 n z = x
  rw [res3_four]
  exact ⟨(four_unit n).mul_left_cancel, fun h => congrArg _ h⟩

theorem four_preserving : MeasurePreserving four m3 m3 := by
  have hm : Measurable four := (continuous_const.mul continuous_id).measurable
  have hn (n : ℕ) (x : ZMod (3^n)) :
      m3.map four (res3 n ⁻¹' {x}) = m3 (res3 n ⁻¹' {x}) := by
    have hex : ∃ a : ZMod (3^n), 4*a = x := by
      have h := ZMod.coe_mul_inv_eq_one 4 ((show Nat.Coprime 4 3 by decide).pow_right n)
      push_cast at h
      exact ⟨4⁻¹*x, by rw [← mul_assoc, h, one_mul]⟩
    obtain ⟨a,rfl⟩ := hex
    change m3.map four {z | res3 n z = 4*a} = _
    rw [Measure.map_apply hm (measurable_cylinder res3_generate _ _), four_preimage]
    exact m3_cylinder_same n _ _
  have ha := cylinderSets_algebra res3_refine
  refine ⟨hm, Measure.ext_of_generateFrom_of_iUnion _ (fun _ => Set.univ) res3_generate
    (fun _ hs _ ht _ => ha.inter_mem hs ht) (Set.iUnion_const _)
    (fun _ => ha.univ_mem) (fun _ => measure_ne_top _ _) ?_⟩
  rintro _ ⟨n,S,rfl⟩
  rw [← Set.biUnion_preimage_singleton, measure_biUnion (Set.to_countable S)
    (Set.pairwiseDisjoint_fiber _ _) (fun x _ => measurable_cylinder res3_generate _ x),
    measure_biUnion (Set.to_countable S) (Set.pairwiseDisjoint_fiber _ _)
      (fun x _ => measurable_cylinder res3_generate _ x)]
  exact tsum_congr fun x => hn n x

theorem four_mass {f : ℤ_[3] → ℝ} (hf : Integrable f m3) (n : ℕ) (x : ZMod (3^n)) :
    cylinderMass m3 res3 (f ∘ four) n x = cylinderMass m3 res3 f n (4*x) := by
  have ha : AEStronglyMeasurable f (m3.map four) := by
    rw [four_preserving.map_eq]
    exact hf.1
  have h := setIntegral_map (measurable_cylinder res3_generate n (4*x)) ha
    four_preserving.measurable.aemeasurable
  rw [four_preserving.map_eq, four_preimage] at h
  exact h.symm

theorem integrable_res3 (n : ℕ) (g : ZMod (3^n) → ℝ) :
    Integrable (fun z => g (res3 n z)) m3 := by
  have v := integrable_finsetSum (μ := m3) (univ : Finset (ZMod (3^n)))
    (fun x _ => (integrable_const (g x)).indicator (measurable_cylinder res3_generate n x))
  simpa [Set.indicator_apply] using v

theorem nonneg_of_cylinderMass {f : ℤ_[3] → ℝ} (hf : Integrable f m3)
    (hs : ∀ n x, 0 ≤ cylinderMass m3 res3 f n x) : ∀ᵐ z ∂m3, 0 ≤ f z := by
  classical
  let v (z : ℤ_[3]) := max (-f z) 0
  have hv : Integrable v m3 := hf.neg_part
  have hv0 : 0 ≤ v := fun _ => le_max_right _ _
  have he : (∫ z, v z ∂m3) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hv0)
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨n,g,hg⟩ := approx_cylinders m3 res3 f res3_generate res3_refine hf ε hε
    let B := {x : ZMod (3^n) | g x < 0}
    let S := res3 n ⁻¹' B
    have hm : MeasurableSet S := by
      rw [show S = ⋃ x ∈ B, res3 n ⁻¹' {x} from
        (Set.biUnion_preimage_singleton _ _).symm]
      exact MeasurableSet.biUnion (Set.to_countable B)
        (fun x _ => measurable_cylinder res3_generate _ x)
    have hpos : 0 ≤ ∫ z, S.indicator f z ∂m3 := by
      have hu : S = ⋃ x ∈ B.toFinset, res3 n ⁻¹' {x} := by
        simp [S]
      rw [integral_indicator hm, hu, integral_biUnion_finset (s := fun x => res3 n ⁻¹' {x}) B.toFinset
        (fun x _ => measurable_cylinder res3_generate n x)
        (Set.pairwiseDisjoint_fiber _ _) (fun _ _ => hf.integrableOn)]
      exact sum_nonneg fun x _ => hs n x
    have hle : (∫ z, v z + S.indicator f z ∂m3) ≤ ∫ z, |f z - g (res3 n z)| ∂m3 := by
      refine integral_mono (hv.add (hf.indicator hm)) (hf.sub (integrable_res3 n g)).abs ?_
      intro z
      change max (-f z) 0 + S.indicator f z ≤ |f z - g (res3 n z)|
      rw [Set.indicator_apply, ← max_add_add_right]
      by_cases hz : g (res3 n z) < 0
      · rw [ite_eq_left (show z ∈ S from hz)]
        refine max_le ?_ ?_ <;> linarith [le_abs_self (f z - g (res3 n z)), abs_nonneg (f z - g (res3 n z))]
      · rw [ite_eq_right (show z ∉ S from hz)]
        refine max_le ?_ ?_ <;> linarith [neg_le_abs (f z - g (res3 n z)), abs_nonneg (f z - g (res3 n z))]
    rw [integral_add hv (hf.indicator hm)] at hle
    linarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg hv0 hv).mp he] with z hz
  exact neg_nonpos.mp (le_max_left (-f z) (0:ℝ) |>.trans_eq hz)

end
end RL
