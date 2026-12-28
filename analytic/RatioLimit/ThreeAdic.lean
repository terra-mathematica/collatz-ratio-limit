import RatioLimit.Cylinder
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-!
The concrete probability space. The cylinders generate the Borel σ-algebra
because the fibres of reduction modulo 3^n are balls of radius 3^(-n).
Normalized additive Haar measure gives each such fibre mass 1/3^n.
-/

open MeasureTheory MeasurableSpace
namespace RL
noncomputable section

scoped instance : MeasurableSpace ℤ_[3] := borel ℤ_[3]
scoped instance : BorelSpace ℤ_[3] := ⟨rfl⟩

def res3 (n : ℕ) : ℤ_[3] → ZMod (3^n) := PadicInt.toZModPow n

theorem res3_refine (n : ℕ) (z : ℤ_[3]) : (res3 (n+1) z).cast = res3 n z := by
  have he := PadicInt.zmod_cast_comp_toZModPow (p := 3) n (n+1) (Nat.le_succ n)
  exact DFunLike.congr_fun he z

theorem res3_eq_iff (n : ℕ) (z w : ℤ_[3]) :
    res3 n z = res3 n w ↔ dist z w ≤ ((3 : ℕ) : ℝ)^(-(n : ℤ)) := by
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
    RingHom.mem_ker, map_sub, sub_eq_zero]
  rfl

theorem res3_generate :
    (inferInstance : MeasurableSpace ℤ_[3]) = generateFrom (cylinderSets res3) := by
  apply le_antisymm
  · apply generateFrom_le
    intro U hU
    change IsOpen U at hU
    let A (n : ℕ) := {x : ZMod (3^n) | ∀ w, res3 n w = x → w ∈ U}
    have hu : U = ⋃ n : ℕ, res3 n ⁻¹' A n := by
      ext z
      rw [Set.mem_iUnion]
      constructor
      · intro hz
        obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp hU z hz
        obtain ⟨n,hn⟩ := PadicInt.exists_pow_neg_lt 3 hr
        refine ⟨n, ?_⟩
        intro w hw
        exact hb (Metric.mem_ball.mpr (((res3_eq_iff n w z).mp hw).trans_lt hn))
      · rintro ⟨n,hn⟩
        exact hn z rfl
    rw [hu]
    exact MeasurableSet.iUnion (fun n => measurableSet_generateFrom
      (show _ ∈ cylinderSets res3 from ⟨n,A n,rfl⟩))
  · apply generateFrom_le
    rintro _ ⟨n,A,rfl⟩
    apply IsOpen.measurableSet
    apply Metric.isOpen_iff.mpr
    intro z hz
    refine ⟨((3 : ℕ) : ℝ)^(-(n : ℤ)), by positivity, ?_⟩
    intro w hw
    have e := (res3_eq_iff n w z).mpr (Metric.mem_ball.mp hw).le
    exact Set.mem_preimage.mpr (e.symm ▸ (Set.mem_preimage.mp hz))

/-- Additive Haar measure normalized on the whole compact group. -/
def m3 : Measure ℤ_[3] := Measure.addHaarMeasure ⊤

instance : m3.IsAddHaarMeasure := by unfold m3; infer_instance

instance : IsProbabilityMeasure m3 where
  measure_univ := Measure.addHaarMeasure_self (K₀ := ⊤)

theorem m3_cylinder_same (n : ℕ) (x y : ZMod (3^n)) :
    m3 {z | res3 n z = x} = m3 {z | res3 n z = y} := by
  rw [← measure_preimage_add m3 (↑(y-x).val) {z | res3 n z = y}]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, res3, map_add, map_natCast,
    ZMod.natCast_zmod_val]
  constructor
  · intro hz
    rw [hz, sub_add_cancel]
  · intro hz
    exact add_left_cancel ((hz.trans (sub_add_cancel y x).symm))

theorem m3_cylinder (n : ℕ) (x : ZMod (3^n)) :
    m3.real {z | res3 n z = x} = 1 / (3 : ℝ)^n := by
  let c (y : ZMod (3^n)) := {z | res3 n z = y}
  have hp : Pairwise (Function.onFun Disjoint c) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij ((Set.mem_ofPred.mp hi).symm.trans hj)
  have he : (⋃ y, c y) = Set.univ :=
    Set.eq_univ_of_forall (fun z => Set.mem_iUnion.mpr ⟨res3 n z, rfl⟩)
  have h := measureReal_iUnion_fintype (μ := m3) hp (measurable_cylinder res3_generate n)
  rw [he] at h
  have hc : ∀ y, m3.real (c y) = m3.real (c x) := fun y =>
    congrArg ENNReal.toReal (m3_cylinder_same n y x)
  simp only [hc, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h
  apply (eq_div_iff (by positivity : (3 : ℝ)^n ≠ 0)).mpr
  rw [mul_comm, ← h]
  simp

end
end RL
