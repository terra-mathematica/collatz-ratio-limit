import RatioLimit.TreeBranch

namespace RL
open Front
open scoped Classical
noncomputable section

private theorem slot_sum (q : ℕ → ℝ) (K : ℕ) :
    HasSum (fun e : ℕ => if e+1 ≤ K then q (e+1) else 0) (qsum q K) := by
  let f := fun e : ℕ => if e+1 ≤ K then q (e+1) else 0
  have hh : HasSum f (∑ e ∈ Finset.range K, f e) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range K) (f := f)
      (by intro i hi; exact ite_eq_right (by simp at hi; omega))
  have hs : ∑ e ∈ Finset.range K, q (e+1) = qsum q K := by
    clear hh f
    induction K with
    | zero => simp [qsum]
    | succ k ih => rw [Finset.sum_range_succ, ih, qsum]
  rw [← hs]
  have he : ∑ e ∈ Finset.range K, q (e+1) = ∑ e ∈ Finset.range K, f e := by
    apply Finset.sum_congr rfl
    intro i hi
    exact (ite_eq_left (show i+1 ≤ K from Finset.mem_range.mp hi)).symm
  rw [he]
  exact hh

private theorem rejected_shift {Y : ℝ} {z K : ℕ} (r : TreeNode Y z K) :
    HasSum (fun e : ℕ =>
      if K < e+1 ∧ (2^(e+1)*z)%3 = 1 then 3/(2^(e+1)*Y) else 0)
      (4 / (2^r.cut*Y)) := by
  simpa using (hasSum_nat_add_iff' 1).mpr (rejected_hasSum r)

variable {legal : List ℕ → Prop} {label : List ℕ → ℕ} {y : ℝ} {u : List ℕ}

theorem branch_volume_combine (hy : 0 < y)
    (hs : Summable (treeObs legal (volume y))) (hu : legal u) (ha : survives y u)
    (hb : RealBand (height y u) (runLength (height y u))) (m : ℕ → ℕ)
    (hm : ∀ e : ℕ, e+1 ≤ runLength (height y u) →
      branch (treeObs legal (volume y)) (e::u) = y * (m (e+1):ℝ)) :
    branch (treeObs legal (volume y)) u =
      y * ((runLength (height y u) + slots m (runLength (height y u)) : ℕ) : ℝ) := by
  have h : ∀ k, qsum (fun i => (m i:ℝ)) k = (slots m k:ℝ) := by
    intro k
    induction k with
    | zero => simp [qsum,slots]
    | succ k ih => rw [slots, qsum, ih, Nat.cast_add]
  have hs' : HasSum (fun e => branch (treeObs legal (volume y)) (e::u))
      (y * (slots m (runLength (height y u)):ℝ)) := by
    rw [← h]
    apply ((slot_sum _ _).mul_left y).congr_fun
    intro e
    split
    · exact hm e ‹_›
    · rw [failed_volume (mt (survives_step hy ha hb e).mp ‹_›),mul_zero]
  rw [branch_split hs u, accepted_volume hu ha, hs'.tsum_eq, Nat.cast_add, mul_add]

theorem branch_exit_combine (hy : 0 < y) (hl : LegalLabels legal label)
    (hr : Summable (treeObs legal (exit y))) (hu : legal u) (ha : survives y u)
    {K : ℕ} (r : TreeNode (height y u) (label u) K)
    (hq : ∀ e : ℕ, e+1 ≤ K → branch (treeObs legal (exit y)) (e::u) = y * r.q (e+1)) :
    branch (treeObs legal (exit y)) u = y * (4/(2^r.cut*height y u) + qsum r.q K) := by
  rw [branch_split hr u, accepted_exit ha, zero_add]
  apply HasSum.tsum_eq
  apply (((rejected_shift r).add (slot_sum r.q K)).mul_left y).congr_fun
  intro e
  by_cases he : e+1 ≤ K
  · simp [he,not_lt.mpr he,hq e he]
  · have hk := lt_of_not_ge he
    have hn := mt (survives_step hy ha r.band e).mp he
    by_cases hz : (2^(e+1)*label u)%3 = 1
    · have h := overshoot_value hy ((hl.step e u hu).mpr hz) ha hn
      simp only [h,ite_eq_left (And.intro hk hz),ite_eq_right he,add_zero]
    · have h := illegal_branch hl (exit y) (mt (hl.step e u hu).mp hz)
      simp [h,hz,he]

theorem dead_branch (hl : LegalLabels legal label)
    (hu : legal u) (hd : label u % 3 = 0)
    {f : List ℕ → ℝ} (hs : Summable (treeObs legal f)) :
    branch (treeObs legal f) u = treeObs legal f u := by
  have empty (e : ℕ) : ¬legal (e::u) := by
    intro hc
    have ha := (hl.step e u hu).mp hc
    have h := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right
      (Nat.dvd_of_mod_eq_zero hd) (2^(e+1)))
    unfold admissible at ha
    omega
  rw [branch_split hs u]
  simp [fun e => illegal_branch hl f (empty e)]

end
end RL
