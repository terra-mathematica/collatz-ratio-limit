import RatioLimit.ThreeAdic

/-!
For bounded left-continuous functions of the positive scale, the supremum
over a left-open interval agrees with the supremum over its rational scales.
-/
namespace RL
open MeasureTheory Filter
open scoped Classical Topology
noncomputable section

def leftSup (F : ℝ → ℤ_[3] → ℝ) (y : ℝ) (z : ℤ_[3]) :=
  ⨆ t : Set.Ioc (0:ℝ) y, F t z


private theorem ratScales (f : ℝ → ℝ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (hc : ∀ t : ℝ, 0 < t → t ≤ 1 → ContinuousWithinAt f (Set.Iic t) t)
    (hb : ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → f t ≤ B) :
    (⨆ q : {q : ℚ // (q:ℝ) ∈ Set.Ioc (0:ℝ) y}, f q) =
      ⨆ t : Set.Ioc (0:ℝ) y, f t := by
  obtain ⟨B,hB⟩ := hb
  let Q := {q : ℚ // (q:ℝ) ∈ Set.Ioc (0:ℝ) y}
  have : Nonempty Q := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hy
    exact ⟨⟨q,hq,hq'.le⟩⟩
  have : Nonempty (Set.Ioc (0:ℝ) y) := ⟨⟨y,hy,le_rfl⟩⟩
  have b1 : BddAbove (Set.range (fun q : Q => f q)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hB q q.2.1 (q.2.2.trans hu)
  have b2 : BddAbove (Set.range (fun t : Set.Ioc (0:ℝ) y => f t)) := by
    refine ⟨B,?_⟩
    rintro _ ⟨t,rfl⟩
    exact hB t t.2.1 (t.2.2.trans hu)
  refine le_antisymm (ciSup_le fun q => le_ciSup b2 ⟨q,q.2⟩) ?_
  refine ciSup_le fun t => ?_
  by_contra! h
  have ht := (hc t t.2.1 (t.2.2.trans hu)).tendsto.eventually_const_lt h
  obtain ⟨u,hu',he⟩ := mem_nhdsLE_iff_exists_Ioc_subset.mp ht
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (max_lt hu' t.2.1)
  have hl : (⨆ r : Q, f r) < f q := he ⟨lt_of_le_of_lt (le_max_left _ _) hq,hq'.le⟩
  exact (not_le.mpr hl) (le_ciSup b1 ⟨q,lt_of_le_of_lt (le_max_right _ _) hq,
    hq'.le.trans t.2.2⟩)

theorem leftSup_measurable (F : ℝ → ℤ_[3] → ℝ)
    (hm : ∀ t : ℝ, 0 < t → t ≤ 1 → AEMeasurable (F t) m3)
    (hc : ∀ᵐ z ∂m3, ∀ t : ℝ, 0 < t → t ≤ 1 →
      ContinuousWithinAt (fun s => F s z) (Set.Iic t) t)
    (hb : ∀ᵐ z ∂m3, ∃ B : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 → F t z ≤ B)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) : AEMeasurable (leftSup F y) m3 := by
  let Q := {q : ℚ // (q:ℝ) ∈ Set.Ioc (0:ℝ) y}
  have hh (q : Q) : AEMeasurable (F q) m3 := hm q q.2.1 (q.2.2.trans hu)
  refine (AEMeasurable.iSup hh).congr ?_
  filter_upwards [hc,hb] with z h1 h2
  exact ratScales (fun t => F t z) hy hu h1 h2

end
end RL
