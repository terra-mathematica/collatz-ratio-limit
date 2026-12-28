import RatioLimit.Spectral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Passage between residue-class masses and the integral of the absolute error.
A class at modulus D splits into B classes at modulus N = B*D. This file
checks that the averaging operation in the Fourier estimate is precisely
redistribution of each coarse mass among its B children.
-/

open Finset MeasureTheory
namespace RL
noncomputable section

section Finite
variable {N B D : ℕ} [NeZero N] [NeZero D]

theorem sum_on_fibre (h : B * D = N) (f : ZMod N → ℝ) (x : ZMod N) :
    (∑ i : Fin B, f (x - (i.val : ZMod N) * D)) =
      ∑ y : ZMod N with (y.cast : ZMod D) = x.cast, f y := by
  have hD : 0 < D := NeZero.pos D
  have hd : D ∣ N := h ▸ dvd_mul_left _ _
  have ltN (i : Fin B) : i.val * D < N :=
    (Nat.mul_lt_mul_of_pos_right i.isLt hD).trans_eq h
  apply sum_bij (fun i _ => x - (i.val : ZMod N) * D)
  · intro i _
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rw [ZMod.cast_sub hd, ZMod.cast_mul hd, ZMod.cast_natCast hd D,
      ZMod.natCast_self, mul_zero, sub_zero]
  · intro i _ j _ he
    have e : (↑(i.val * D) : ZMod N) = ↑(j.val * D) := by
      rw [Nat.cast_mul, Nat.cast_mul]
      exact sub_right_inj.mp he
    have ht := congrArg ZMod.val e
    rw [ZMod.val_natCast_of_lt (ltN i), ZMod.val_natCast_of_lt (ltN j)] at ht
    exact Fin.ext (Nat.mul_right_cancel hD ht)
  · intro y hy
    have eq := (mem_filter.mp hy).2
    have hp : D ∣ (x-y).val := by
      rw [← ZMod.natCast_eq_zero_iff, ← ZMod.cast_eq_val, ZMod.cast_sub hd, eq, sub_self]
    have hi : (x-y).val / D < B := by
      rw [Nat.div_lt_iff_lt_mul hD, h]
      exact ZMod.val_lt _
    refine ⟨⟨_,hi⟩, mem_univ _, ?_⟩
    change x - ((↑((x-y).val / D) : ZMod N) * D) = y
    rw [← Nat.cast_mul, Nat.div_mul_cancel hp, ZMod.natCast_zmod_val, sub_sub_cancel]
  · intros; rfl

theorem sum_cast_fibre (h : B * D = N) (g : ZMod D → ℝ) :
    (∑ x : ZMod N, g x.cast) = (B : ℝ) * ∑ y, g y := by
  calc
    _ = ∑ x : ZMod N, ∑ y : ZMod D, if x.cast = y then g y else 0 := by
      simp only [sum_ite_eq, mem_univ, ite_true]
    _ = _ := by
      rw [sum_comm, mul_sum]
      apply sum_congr rfl
      intro y _
      obtain ⟨x, hx⟩ := ZMod.castHom_surjective (n := N) (m := D)
        (show D ∣ N from h ▸ dvd_mul_left _ _) y
      rw [ZMod.castHom_apply] at hx
      rw [← sum_filter, ← hx, ← sum_on_fibre h (fun _ => g (x.cast : ZMod D)) x,
        sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem coarse_norm_eq (h : B * D = N) (f : ZMod N → ℝ) (g : ZMod D → ℝ)
    (hg : ∀ y : ZMod D, (∑ x : ZMod N with x.cast = y, f x) = g y) :
    (∑ x, |trAverage B D f x|) = ∑ y, |g y| := by
  have hb : (0 : ℝ) < B := by
    have : 0 < B := Nat.pos_of_ne_zero (fun he => by
      apply NeZero.ne N; rw [← h, he, zero_mul])
    exact_mod_cast this
  simp only [trAverage, sum_on_fibre h, hg, abs_div, abs_of_pos hb, ← sum_div]
  rw [sum_cast_fibre h (fun y => |g y|), mul_div_cancel_left₀ _ (ne_of_gt hb)]

theorem refine_norm_le (h : B * D = N) (f : ZMod N → ℝ) (g : ZMod D → ℝ)
    (hg : ∀ y : ZMod D, (∑ x : ZMod N with x.cast = y, f x) = g y) :
    (∑ x, |f x|) ≤ (∑ y, |g y|) + ∑ x, |f x - trAverage B D f x| := by
  rw [← coarse_norm_eq h f g hg, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  simpa only [add_sub_cancel] using abs_add_le (trAverage B D f x) (f x - trAverage B D f x)

end Finite

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Signed masses, with no normalization by the volume of a cylinder. -/
def cylinderMass (m : Measure Ω) (res : ∀ n : ℕ, Ω → ZMod (3^n))
    (f : Ω → ℝ) (n : ℕ) (x : ZMod (3^n)) : ℝ :=
  ∫ z in {z | res n z = x}, f z ∂m

/-- Deviation of the children from an even split of the parent mass. -/
def levelError (μ : ∀ n : ℕ, ZMod (3^n) → ℝ) (n : ℕ) : ℝ :=
  ∑ x, |μ (n+1) x - trAverage 3 (3^n) (μ (n+1)) x|

theorem levelError_nonneg (μ : ∀ n : ℕ, ZMod (3^n) → ℝ) (n : ℕ) : 0 ≤ levelError μ n :=
  sum_nonneg (fun _ _ => abs_nonneg _)

section Partition
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Measure Ω}
    {f : Ω → ℝ} {p : Ω → ι}

omit [Fintype ι] in
private theorem partition_sum (S : Finset ι) (hm : ∀ x, MeasurableSet {z | p z = x})
    (hf : Integrable f m) :
    (∑ x ∈ S, ∫ z in {z | p z = x}, f z ∂m) =
      ∫ z, if p z ∈ S then f z else 0 ∂m := by
  calc
    _ = ∑ x ∈ S, ∫ z, {z | p z = x}.indicator f z ∂m :=
      sum_congr rfl fun x _ => (integral_indicator (hm x)).symm
    _ = _ := by
      rw [← integral_finsetSum S (fun x _ => hf.indicator (hm x))]
      simp [Set.indicator_apply]

private theorem partition_sum_univ (hm : ∀ x, MeasurableSet {z | p z = x})
    (hf : Integrable f m) :
    (∑ x, ∫ z in {z | p z = x}, f z ∂m) = ∫ z, f z ∂m := by
  simpa using partition_sum univ hm hf

include m in
private theorem integrable_partition [IsFiniteMeasure m]
    (hm : ∀ x, MeasurableSet {z | p z = x}) (g : ι → ℝ) :
    Integrable (fun z => g (p z)) m := by
  have v := integrable_finsetSum (μ := m) (univ : Finset ι)
    (fun x _ => (integrable_const (g x)).indicator (hm x))
  simpa [Set.indicator_apply] using v

private theorem abs_le_partition [IsFiniteMeasure m]
    (hm : ∀ x, MeasurableSet {z | p z = x}) (hf : Integrable f m) (g : ι → ℝ) :
    (∫ z, |f z| ∂m) ≤ (∑ x, |∫ z in {z | p z = x}, f z ∂m|) +
      2 * ∫ z, |f z - g (p z)| ∂m := by
  have hg := integrable_partition (m := m) hm g
  have he : Integrable (fun z => |f z - g (p z)|) m := (hf.sub hg).abs
  rw [← partition_sum_univ hm hf.abs, ← partition_sum_univ hm he, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have hcell (u : ι → ℝ) :
      (∫ z in {z | p z = x}, u (p z) ∂m) = m.real {z | p z = x} * u x := by
    calc
      _ = ∫ _ in {z | p z = x}, u x ∂m := by
        apply setIntegral_congr_fun (hm x)
        intro z hz
        exact congrArg u hz
      _ = _ := by rw [setIntegral_const, smul_eq_mul]
  have h1 := integral_mono (μ := m.restrict {z | p z = x})
    (g := fun z => |g (p z)| + |f z - g (p z)|) hf.abs.integrableOn
    (hg.abs.integrableOn.add he.integrableOn) (fun z => by
      simpa only [add_sub_cancel] using abs_add_le (g (p z)) (f z - g (p z)))
  rw [integral_add hg.abs.integrableOn he.integrableOn, hcell (fun y => |g y|)] at h1
  have h2 := abs_integral_le_integral_abs (μ := m.restrict {z | p z = x})
    (f := fun z => f z - g (p z))
  rw [integral_sub hf.integrableOn hg.integrableOn, hcell g] at h2
  have h3 := abs_sub_abs_le_abs_sub (m.real {z | p z = x} * g x)
    (∫ z in {z | p z = x}, f z ∂m)
  rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_sub_comm] at h3
  linarith

end Partition

theorem cylinderMass_refine (m : Measure Ω) (res : ∀ n : ℕ, Ω → ZMod (3^n)) (f : Ω → ℝ)
    (hm : ∀ n x, MeasurableSet {z | res n z = x})
    (hr : ∀ n z, (res (n+1) z).cast = res n z) (hf : Integrable f m)
    (n : ℕ) (y : ZMod (3^n)) :
    (∑ x : ZMod (3^(n+1)) with x.cast = y, cylinderMass m res f (n+1) x) =
      cylinderMass m res f n y := by
  unfold cylinderMass
  rw [partition_sum _ (hm (n+1)) hf, ← integral_indicator (hm n y)]
  simp [Set.indicator_apply, hr]

theorem cylinderMass_bound (m : Measure Ω) (res : ∀ n : ℕ, Ω → ZMod (3^n)) (f : Ω → ℝ)
    (hm : ∀ n x, MeasurableSet {z | res n z = x})
    (hr : ∀ n z, (res (n+1) z).cast = res n z) (hf : Integrable f m)
    (n : ℕ) :
    (∑ x, |cylinderMass m res f n x|) ≤
      |∫ z, f z ∂m| + ∑ k ∈ range n, levelError (cylinderMass m res f) k := by
  induction n with
  | zero =>
    have hu : Unique (ZMod (3^0)) := inferInstanceAs (Unique (ZMod 1))
    rw [← partition_sum_univ (hm 0) hf, Fintype.sum_unique, Fintype.sum_unique,
      range_zero, sum_empty, add_zero, cylinderMass]
  | succ n ih =>
    rw [sum_range_succ, ← add_assoc]
    have ht := refine_norm_le (pow_succ' 3 n).symm _ _ (cylinderMass_refine m res f hm hr hf n)
    simp only [Nat.cast_pow, Nat.cast_ofNat] at ht
    exact ht.trans (add_le_add_left ih _)

/-- It suffices to approximate the signed error in L¹ by functions of a single
residue. This statement needs no regularity or moment bound on a pointwise
representative of the error. -/
theorem integral_le_levels (m : Measure Ω) [IsFiniteMeasure m]
    (res : ∀ n : ℕ, Ω → ZMod (3^n)) (f : Ω → ℝ)
    (hm : ∀ n x, MeasurableSet {z | res n z = x})
    (hr : ∀ n z, (res (n+1) z).cast = res n z) (hf : Integrable f m)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ n, ∃ g : ZMod (3^n) → ℝ,
      (∫ z, |f z - g (res n z)| ∂m) < ε)
    (hs : Summable (levelError (cylinderMass m res f))) :
    (∫ z, |f z| ∂m) ≤ |∫ z, f z ∂m| + ∑' n, levelError (cylinderMass m res f) n := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n,g,hg⟩ := ha (ε/2) (half_pos hε)
  apply (abs_le_partition (hm n) hf g).trans
  apply add_le_add
  · exact (cylinderMass_bound m res f hm hr hf n).trans
      (add_le_add_right (hs.sum_le_tsum (range n) (fun k _ => levelError_nonneg _ k)) _)
  · linarith

/-- Dominating the square divided by R uses an upper bound on Φ/R only. -/
theorem weighted_pointwise_le {a b c : ℝ} (hc : 0 ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ 40 * b) :
    (a - c * b)^2 / b ≤ (40+c) * |a - c*b| := by
  rcases hb.eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact mul_nonneg (by positivity) (abs_nonneg _)
  have ht : |a - c*b| ≤ (40+c)*b := by
    have hu := abs_sub a (c*b)
    rw [abs_of_nonneg ha, abs_of_nonneg (mul_nonneg hc hb)] at hu
    rw [add_mul]
    exact hu.trans (add_le_add_left hab _)
  rw [div_le_iff₀ hp, ← sq_abs, pow_two]
  exact (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans_eq (by ring)

theorem weighted_integrable (m : Measure Ω) (Φ R : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hΦ : Integrable Φ m) (hR : Integrable R m)
    (hp : ∀ᵐ z ∂m, 0 ≤ Φ z ∧ 0 ≤ R z ∧ Φ z ≤ 40 * R z) :
    Integrable (fun z => (Φ z - c * R z)^2 / R z) m := by
  have he : Integrable (fun z => Φ z - c * R z) m := hΦ.sub (hR.const_mul c)
  apply (he.abs.const_mul (40+c)).mono'
  · exact ((he.aemeasurable.pow_const 2).div hR.aemeasurable).aestronglyMeasurable
  · filter_upwards [hp] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hz.2.1)]
    exact weighted_pointwise_le hc hz.1 hz.2.1 hz.2.2

theorem weighted_integral_le (m : Measure Ω) (Φ R : Ω → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hΦ : Integrable Φ m) (hR : Integrable R m)
    (hp : ∀ᵐ z ∂m, 0 ≤ Φ z ∧ 0 ≤ R z ∧ Φ z ≤ 40 * R z) :
    (∫ z, (Φ z - c * R z)^2 / R z ∂m) ≤ (40+c) * ∫ z, |Φ z - c * R z| ∂m := by
  rw [← integral_const_mul]
  apply integral_mono_ae (weighted_integrable m Φ R hc hΦ hR hp)
    ((hΦ.sub (hR.const_mul c)).abs.const_mul (40+c))
  filter_upwards [hp] with z hz
  exact weighted_pointwise_le hc hz.1 hz.2.1 hz.2.2

end
end RL
