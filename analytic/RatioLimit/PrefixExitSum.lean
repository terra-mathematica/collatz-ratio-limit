import RatioLimit.PrefixExit

/- Total probability of first exit. Re-index by length, prove a
   one-step conservation law by prepending the newest letter to the
   reversed word, and telescope. No infinite path space is needed. -/
namespace RL
open Cuts Filter
open scoped Classical Topology
noncomputable section

private abbrev Layer (n : ℕ) := {w : List ℕ // w.length = n}

private def addLetter (n : ℕ) (p : ℕ × Layer n) : Layer (n+1) :=
  ⟨p.1 :: p.2.val,by simp [p.2.property]⟩

private def letterEquiv (n : ℕ) : ℕ × Layer n ≃ Layer (n+1) :=
  Equiv.ofBijective (addLetter n) (by
    constructor
    · rintro ⟨e,u⟩ ⟨f,v⟩ h
      have hh := List.cons.inj (congrArg Subtype.val h)
      exact Prod.ext hh.1 (Subtype.ext hh.2)
    · rintro ⟨w,hw⟩
      cases w with
      | nil => simp at hw
      | cons e v =>
        exact ⟨(e,⟨v,Nat.succ.inj hw⟩),rfl⟩)

private theorem surviving_height {y : ℝ} (l : List ℕ) (hl : survives y l) :
    2^(total l)*min y 1 ≤ 3^l.length := by
  cases l with
  | nil => simp [total]
  | cons e v =>
    have h := ((survives_cons y e v).mp hl).2
    unfold height at h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    calc
      _ ≤ 2^total (e::v)*y := mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ ≤ _ := by linarith [show (0:ℝ) ≤ 3^(e::v).length by positivity]

private theorem survival_summable {y : ℝ} (hy : 0 < y) (n : ℕ) :
    Summable (survivalTerm (survives y) n) := by
  obtain ⟨h,hh⟩ := dyadic_lower (show 0 < min y 1 from lt_min hy zero_lt_one)
  exact (prefix_survival_tsum (n := n) hh (survives y)
    (by rintro l rfl hl; exact surviving_height l hl)).1

def survivalMass (y : ℝ) (n : ℕ) : ℝ := ∑' i, survivalTerm (survives y) n i

theorem survivalMass_limit {y : ℝ} (hy : 0 < y) :
    Tendsto (survivalMass y) atTop (𝓝 0) :=
  prefix_survival_limit (lt_min hy zero_lt_one) (survives y) surviving_height

private theorem layer_zero (i : Layer 0) : i = ⟨[],rfl⟩ :=
  Subtype.ext (List.length_eq_zero_iff.mp i.property)

theorem survivalMass_zero (y : ℝ) : survivalMass y 0 = 1 := by
  have h := hasSum_single (f := survivalTerm (survives y) 0)
    (⟨[],rfl⟩ : Layer 0) (fun i hi => (hi (layer_zero i)).elim)
  simpa [survivalMass,survivalTerm,survives,passing,total] using h.tsum_eq

private theorem gap_law : HasSum (fun e : ℕ => (1/2:ℝ)^(e+1)) 1 := by
  have h := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_right (1/2)
  norm_num at h
  simpa only [pow_succ] using h

private theorem exit_plus_survival (y : ℝ) (n : ℕ) (p : ℕ × Layer n) :
    exit y (letterEquiv n p).val + survivalTerm (survives y) (n+1) (letterEquiv n p) =
      (1/2:ℝ)^(p.1+1) * survivalTerm (survives y) n p.2 := by
  obtain ⟨e,⟨w,hw⟩⟩ := p
  change exit y (e::w) + survivalTerm (survives y) (n+1) ⟨e::w,by simp [hw]⟩ =
    (1/2:ℝ)^(e+1) * survivalTerm (survives y) n ⟨w,hw⟩
  rw [exit_cons]
  by_cases h : survives y w
  · rcases le_or_gt (height y (e::w)) (2/3) with ha|ha
    · simp [survivalTerm,survives_cons,h,ha,not_lt.mpr ha,total,pow_add,mul_comm]
    · simp [survivalTerm,survives_cons,h,ha,not_le.mpr ha,weight,total,pow_add,mul_comm]
  · simp [survivalTerm,survives_cons,h]

theorem exit_layer {y : ℝ} (hy : 0 < y) (n : ℕ) :
    HasSum (fun i : {w : List ℕ // w.length = n+1} => exit y i.val)
      (survivalMass y n - survivalMass y (n+1)) := by
  have hs : HasSum (survivalTerm (survives y) n) (survivalMass y n) :=
    (survival_summable hy n).hasSum
  have hprod := gap_law.mul hs (gap_law.summable.mul_of_nonneg hs.summable
    (by intro i; change 0 ≤ (1/2:ℝ)^(i+1); positivity)
    (by
      intro i
      change 0 ≤ survivalTerm (survives y) n i
      unfold survivalTerm
      split <;> positivity))
  rw [one_mul] at hprod
  have h : HasSum (fun i : Layer (n+1) => exit y i.val + survivalTerm (survives y) (n+1) i)
      (survivalMass y n) := by
    apply (letterEquiv n).hasSum_iff.mp
    exact hprod.congr_fun (exit_plus_survival y n)
  have ht : HasSum (survivalTerm (survives y) (n+1)) (survivalMass y (n+1)) :=
    (survival_summable hy (n+1)).hasSum
  exact (h.sub ht).congr_fun (by intro i; simp)

private theorem exit_layer_zero (y : ℝ) :
    HasSum (fun i : Layer 0 => exit y i.val) 0 := by
  apply (hasSum_zero (β := Layer 0)).congr_fun
  intro i
  rw [layer_zero i]
  simp [exit]

theorem exit_sum {y : ℝ} (hy : 0 < y) : HasSum (exit y) 1 := by
  let e := Equiv.sigmaFiberEquiv (@List.length ℕ)
  let f := exit y ∘ e
  let g : ℕ → ℝ := fun n => ∑' i : Layer n, exit y i.val
  have gstep (n : ℕ) : g (n+1) = survivalMass y n - survivalMass y (n+1) :=
    (exit_layer hy n).tsum_eq
  have gzero : g 0 = 0 := (exit_layer_zero y).tsum_eq
  have gh : HasSum g 1 := by
    apply (hasSum_nat_add_iff' 1).mp
    rw [Finset.sum_range_one,gzero,sub_zero]
    apply (hasSum_iff_tendsto_nat_of_nonneg (f := fun i => g (i+1))
      (fun i => tsum_nonneg fun j : Layer (i+1) => exit_nonneg y j.val) _).mpr
    simp only [gstep,Finset.sum_range_sub',survivalMass_zero]
    simpa using (survivalMass_limit hy).const_sub 1
  have fs : Summable f := by
    apply (summable_sigma_of_nonneg (f := f) (fun i => exit_nonneg y (e i))).mpr
    refine ⟨?_,gh.summable⟩
    intro n
    cases n with
    | zero => exact (exit_layer_zero y).summable
    | succ n => exact (exit_layer hy n).summable
  apply e.hasSum_iff.mp
  rw [fs.hasSum_iff, fs.tsum_sigma]
  exact gh.tsum_eq

end
end RL
