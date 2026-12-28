import RatioLimit.Haar
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
Cylinder functions are L¹-dense when the residue classes generate the
measurable space. This removes any independent approximation hypothesis
from the passage from level bounds to an integral.
-/

open MeasureTheory
namespace RL
noncomputable section

variable {Ω : Type*} {res : ∀ n : ℕ, Ω → ZMod (3^n)}

/-- All sets determined by one finite residue. -/
def cylinderSets (res : ∀ n : ℕ, Ω → ZMod (3^n)) : Set (Set Ω) :=
  {s | ∃ n, ∃ t : Set (ZMod (3^n)), s = res n ⁻¹' t}

private theorem res_refines (hr : ∀ n z, (res (n+1) z).cast = res n z)
    {a b : ℕ} (hab : a ≤ b) :
    ∃ r : ZMod (3^b) → ZMod (3^a), ∀ z, r (res b z) = res a z := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨id, fun _ => rfl⟩
  | succ n _ ih =>
    obtain ⟨r, hr'⟩ := ih
    exact ⟨fun x => r x.cast, fun z => (congrArg r (hr n z)).trans (hr' z)⟩

theorem cylinderSets_algebra (hr : ∀ n z, (res (n+1) z).cast = res n z) :
    IsSetAlgebra (cylinderSets res) where
  empty_mem := ⟨0, ∅, rfl⟩
  compl_mem := by
    rintro _ ⟨n,t,rfl⟩
    exact ⟨n,tᶜ,rfl⟩
  union_mem := by
    rintro _ _ ⟨a,s,rfl⟩ ⟨b,t,rfl⟩
    obtain ⟨p,hp⟩ := res_refines hr (le_max_left a b)
    obtain ⟨q,hq⟩ := res_refines hr (le_max_right a b)
    refine ⟨max a b, (p ⁻¹' s) ∪ (q ⁻¹' t), ?_⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_union, hp, hq]

variable [mΩ : MeasurableSpace Ω]

theorem measurable_cylinder (hgen : mΩ = MeasurableSpace.generateFrom (cylinderSets res))
    (n : ℕ) (x : ZMod (3^n)) : MeasurableSet {z | res n z = x} := by
  rw [hgen]
  exact MeasurableSpace.measurableSet_generateFrom (show _ ∈ cylinderSets res from ⟨n,{x},rfl⟩)

private def stepL1 (m : Measure Ω) (res : ∀ n : ℕ, Ω → ZMod (3^n)) : Set (Lp ℝ 1 m) :=
  {u | ∃ n, ∃ g : ZMod (3^n) → ℝ, u =ᵐ[m] (fun z => g (res n z))}

private theorem stepL1_add {m : Measure Ω} (hr : ∀ n z, (res (n+1) z).cast = res n z)
    {u v : Lp ℝ 1 m} (hu : u ∈ stepL1 m res) (hv : v ∈ stepL1 m res) : u + v ∈ stepL1 m res := by
  obtain ⟨a,f,hf⟩ := hu
  obtain ⟨b,g,hg⟩ := hv
  obtain ⟨p,hp⟩ := res_refines hr (le_max_left a b)
  obtain ⟨q,hq⟩ := res_refines hr (le_max_right a b)
  refine ⟨max a b, fun x => f (p x) + g (q x), (Lp.coeFn_add u v).trans ?_⟩
  filter_upwards [hf,hg] with z hz hz'
  rw [Pi.add_apply, hz, hz', hp, hq]

private theorem stepL1_closure_add {m : Measure Ω} (hr : ∀ n z, (res (n+1) z).cast = res n z)
    {u v : Lp ℝ 1 m} (hu : u ∈ closure (stepL1 m res)) (hv : v ∈ closure (stepL1 m res)) :
    u + v ∈ closure (stepL1 m res) := by
  refine closure_minimal (s := stepL1 m res)
    (t := (fun x => x + v) ⁻¹' closure (stepL1 m res)) ?_
    (isClosed_closure.preimage (continuous_id.add continuous_const)) hu
  intro x hx
  exact closure_minimal (s := stepL1 m res)
    (t := (fun y => x + y) ⁻¹' closure (stepL1 m res))
    (fun _ hy => subset_closure (stepL1_add hr hx hy))
    (isClosed_closure.preimage (continuous_const.add continuous_id)) hv

private theorem stepL1_dense (m : Measure Ω) [IsFiniteMeasure m]
    (hgen : mΩ = MeasurableSpace.generateFrom (cylinderSets res))
    (hr : ∀ n z, (res (n+1) z).cast = res n z) : Dense (stepL1 m res) := by
  have hd := Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite m
    (cylinderSets_algebra hr) hgen
  refine Lp.induction (by simp : (1 : ENNReal) ≠ ⊤)
    (motive := fun u => u ∈ closure (stepL1 m res)) ?_
    (fun _ _ _ _ _ hu hv => stepL1_closure_add hr hu hv) isClosed_closure
  intro c s hs hms
  let : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have h := hd.indicatorConstLp_subset_closure 1 c
    (show indicatorConstLp 1 hs hms.ne c ∈ _ from ⟨s,hs,hms.ne,rfl⟩)
  refine closure_mono ?_ h
  rintro _ ⟨t,ht,_,rfl⟩
  obtain ⟨n,w,rfl⟩ := ht
  refine ⟨n, w.indicator (fun _ => c), indicatorConstLp_coeFn.trans ?_⟩
  exact Filter.Eventually.of_forall (fun z =>
    Set.indicator_comp_right (s := w) (g := fun _ => c) (x := z) (res n))

theorem approx_cylinders (m : Measure Ω) [IsFiniteMeasure m]
    (res : ∀ n : ℕ, Ω → ZMod (3^n)) (f : Ω → ℝ)
    (hgen : mΩ = MeasurableSpace.generateFrom (cylinderSets res))
    (hr : ∀ n z, (res (n+1) z).cast = res n z) (hf : Integrable f m) :
    ∀ ε : ℝ, 0 < ε → ∃ n, ∃ g : ZMod (3^n) → ℝ, (∫ z, |f z - g (res n z)| ∂m) < ε := by
  intro ε hε
  obtain ⟨v, ⟨n,g,hg⟩, h⟩ := Metric.mem_closure_iff.mp
    (stepL1_dense m hgen hr (hf.toL1 f)) ε hε
  refine ⟨n,g,lt_of_eq_of_lt ?_ h⟩
  rw [dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toL1,hg,Lp.coeFn_sub (hf.toL1 f) v] with z hz hz' hsub
  rw [hsub, Pi.sub_apply, hz, hz', Real.norm_eq_abs]

theorem integral_le_levels_of_generate (m : Measure Ω) [IsFiniteMeasure m]
    (res : ∀ n : ℕ, Ω → ZMod (3^n)) (f : Ω → ℝ)
    (hgen : mΩ = MeasurableSpace.generateFrom (cylinderSets res))
    (hr : ∀ n z, (res (n+1) z).cast = res n z) (hf : Integrable f m)
    (hs : Summable (levelError (cylinderMass m res f))) :
    (∫ z, |f z| ∂m) ≤ |∫ z, f z ∂m| + ∑' n, levelError (cylinderMass m res f) n :=
  integral_le_levels m res f (measurable_cylinder hgen) hr hf
    (approx_cylinders m res f hgen hr hf) hs

end
end RL
