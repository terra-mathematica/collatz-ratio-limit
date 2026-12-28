import RatioLimit.Mass
import RatioLimit.PrefixSurvival

namespace RL
open Cuts
open scoped Classical
noncomputable section

theorem runLength_zero {y : ℝ} (hy : 1 < y) : runLength y = 0 := by
  have h : 1 < 2^0*y := by simpa
  rw [runLength, dite_eq_left (show ∃ k : ℕ, 1 < 2^k*y from ⟨0,h⟩)]
  exact Nat.eq_zero_of_le_zero (Nat.find_min' _ h)

private theorem twice_le_pow (k : ℕ) : 2*k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k => rw [pow_succ 2 (k+1)]; omega

theorem volume_run_bound {y : ℝ} (hy : 0 < y) : y*(runLength y:ℝ) ≤ 1 := by
  rcases le_or_gt y 1 with hu|hu
  · have h := (runLength_band hy hu).2.2
    have hh : 2*(runLength y:ℝ) ≤ 2^runLength y := by exact_mod_cast twice_le_pow _
    linarith [mul_le_mul_of_nonneg_right hh hy.le]
  · simp [runLength_zero hu]

theorem volume_term_bound {y : ℝ} (hy : 0 < y) (n : ℕ)
    (i : {w : List ℕ // w.length = n}) :
    volume y i.val ≤ survivalTerm (survives y) n i := by
  unfold volume weight survivalTerm
  split
  · exact mul_le_of_le_one_right (by positivity) (volume_run_bound (height_pos hy _))
  · exact le_rfl

theorem volume_sum_bound {y : ℝ} (hy : 0 < y) {h : ℕ} (hh : 1 ≤ 2^h*min y 1) :
    Summable (volume y) ∧ ∑' w, volume y w ≤ 55*(10/9:ℝ)^h := by
  let e := Equiv.sigmaFiberEquiv (@List.length ℕ)
  let f := volume y ∘ e
  have step (n : ℕ) : Summable (fun i : {w : List ℕ // w.length = n} => f ⟨n,i⟩) ∧
      (∑' i : {w : List ℕ // w.length = n}, f ⟨n,i⟩) ≤ (10/9:ℝ)^h*(54/55)^n := by
    have hs : ∀ l : List ℕ, l.length = n → survives y l → 2^total l*min y 1 ≤ 3^n := by
      rintro l rfl hl
      by_cases hw : l = []
      · subst l; simp [total]
      · have hb := ((survives_before hw).mp hl).2
        unfold height at hb
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hb
        calc
          _ ≤ 2^total l*y := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
          _ ≤ _ := by linarith [show (0:ℝ) ≤ 3^l.length by positivity]
    obtain ⟨hp,hb⟩ := prefix_survival_tsum hh (survives y) hs
    have hv := Summable.of_nonneg_of_le (fun i => volume_nonneg hy i.val)
      (volume_term_bound hy n) hp
    exact ⟨hv,(hv.tsum_le_tsum (volume_term_bound hy n) hp).trans hb⟩
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 54/55 by norm_num)
    (by norm_num)).mul_left ((10/9:ℝ)^h)
  have he : (10/9:ℝ)^h*(1-54/55)⁻¹ = 55*(10/9:ℝ)^h := by ring
  rw [he] at hg
  have hv := Summable.of_nonneg_of_le
    (fun n => tsum_nonneg fun i : {w : List ℕ // w.length = n} => volume_nonneg hy i.val)
    (fun n => (step n).2) hg.summable
  have fs : Summable f := by
    exact (summable_sigma_of_nonneg (f := f) (fun i => volume_nonneg hy (e i))).mpr
      ⟨fun n => (step n).1,hv⟩
  refine ⟨e.summable_iff.mp fs,?_⟩
  rw [← e.tsum_eq (volume y)]
  change ∑' i, f i ≤ _
  rw [fs.tsum_sigma, ← hg.tsum_eq]
  exact hv.tsum_le_tsum (fun n => (step n).2) hg.summable

theorem volume_sum {y : ℝ} (hy : 0 < y) : Summable (volume y) := by
  obtain ⟨h,hh⟩ := dyadic_lower (lt_min hy zero_lt_one)
  exact (volume_sum_bound hy hh).1

theorem volume_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, δ ≤ y → ∑' w, volume y w ≤ B := by
  obtain ⟨h,hh⟩ := dyadic_lower (lt_min hδ zero_lt_one)
  refine ⟨55*(10/9:ℝ)^h,by positivity,?_⟩
  intro y hy
  exact (volume_sum_bound (hδ.trans_le hy) (hh.trans
    (mul_le_mul_of_nonneg_left (min_le_min_right _ hy) (by positivity)))).2

end
end RL
