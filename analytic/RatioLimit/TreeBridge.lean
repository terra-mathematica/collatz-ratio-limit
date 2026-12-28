import RatioLimit.TreeSlots

/- Bridge from the two word series to an actual finite compressed tree.
   No finite-tree assumption: the depth bound follows from summability of
   the pointwise volume series. The exit series is not truncated. -/
namespace RL
open Front
open scoped Classical
noncomputable section

private structure Report (legal : List ℕ → Prop) (label : List ℕ → ℕ)
    (y : ℝ) (u : List ℕ) (m : ℕ) (Q : ℝ) : Prop where
  mass : branch (treeObs legal (volume y)) u = y * (m:ℝ)
  front : branch (treeObs legal (exit y)) u = y * Q
  terminal : label u % 3 = 0 → m = runLength (height y u) ∧ Q = 0
  tree : label u % 3 ≠ 0 → LiveTree (height y u) (label u) (runLength (height y u)) m Q

variable {legal : List ℕ → Prop} {label : List ℕ → ℕ} {y : ℝ} {u : List ℕ}

private theorem assemble (hy : 0 < y) (hL : LegalLabels legal label)
    (hs : Summable (treeObs legal (volume y))) (hr : Summable (treeObs legal (exit y)))
    (hl : legal u) (ha : survives y u) (hh : height y u ≤ 1)
    (children : ∀ e, legal (e::u) → survives y (e::u) →
      ∃ m Q, Report legal label y (e::u) m Q) :
    ∃ m Q, Report legal label y u m Q := by
  by_cases hd : label u % 3 = 0
  · refine ⟨runLength (height y u),0,?_,?_,fun _ => ⟨rfl,rfl⟩,fun h => (h hd).elim⟩
    · rw [dead_branch hL hl hd hs, accepted_volume hl ha]
    · rw [dead_branch hL hl hd hr, accepted_exit ha, mul_zero]
  let K := runLength (height y u)
  let w := fun i : ℕ => (i-1)::u
  obtain ⟨hk,hb⟩ := runLength_band (height_pos hy _) hh
  have he (i : ℕ) (hi : 1 ≤ i) : legal (w i) ↔ admissible (label u) i := by
    simpa only [w,Nat.sub_add_cancel hi] using hL.step (i-1) u hl
  have hv (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ K) : survives y (w i) :=
    (survives_step hy ha hb (i-1)).mpr (by rw [Nat.sub_add_cancel hi]; exact hi')
  have ax (i : ℕ) : ∃ m Q,
      (1 ≤ i → i ≤ K → admissible (label u) i → Report legal label y (w i) m Q) ∧
      (¬admissible (label u) i → m = 0 ∧ Q = 0) := by
    by_cases ok : 1 ≤ i ∧ i ≤ K ∧ admissible (label u) i
    · obtain ⟨m,Q,h⟩ := children (i-1) ((he i ok.1).mpr ok.2.2) (hv i ok.1 ok.2.1)
      exact ⟨m,Q,fun _ _ _ => h,fun no => (no ok.2.2).elim⟩
    · exact ⟨0,0,fun h₁ h₂ h₃ => (ok ⟨h₁,h₂,h₃⟩).elim,fun _ => ⟨rfl,rfl⟩⟩
  let m := fun i => (ax i).choose
  let q := fun i => (ax i).choose_spec.choose
  have hrp (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ K) (a : admissible (label u) i) :
      Report legal label y (w i) (m i) (q i) :=
    (ax i).choose_spec.choose_spec.1 hi hi' a
  have hz (i : ℕ) (a : ¬admissible (label u) i) : m i = 0 ∧ q i = 0 :=
    (ax i).choose_spec.choose_spec.2 a
  have hlabel (i : ℕ) (hi : 1 ≤ i) (a : admissible (label u) i) :
      label (w i) % 3 = child (label u) i % 3 := by
    simpa only [w,Nat.sub_add_cancel hi] using hL.child (i-1) u ((he i hi).mpr a)
  have hc (i : ℕ) (hi : 1 ≤ i) : height y (w i) = 2^i*height y u/3 := by
    rw [show w i = (i-1)::u from rfl,height_cons,Nat.sub_add_cancel hi]
  obtain ⟨cut,lo,_,valid,first⟩ := firstRejected (label u) K hd
  let r : TreeNode (height y u) (label u) K := {
    unit := hd
    pos := height_pos hy _
    length_pos := hk
    band := hb
    cut := cut
    lo := lo
    valid := valid
    first := first
    f := fun i => runLength (height y (w i))
    bands := by
      intro i hi hi' _
      rw [← hc i hi]
      have h := (survives_cons y (i-1) u).mp (hv i hi hi')
      exact (runLength_band (height_pos hy _) (h.2.trans (by norm_num))).2
    childZ := fun i => label (w i)
    childLabel := fun i hi _ a => hlabel i hi a
    m := m
    q := q
    terminal := by
      intro i hi hi' d
      have a : admissible (label u) i := by unfold dead at d; unfold admissible; omega
      exact (hrp i hi hi' a).terminal ((hlabel i hi a).trans ((deadTest a).mp d))
    absent := fun i _ _ a => hz i a
  }
  have tr : LiveTree (height y u) (label u) K (K+slots m K)
      (4 / (2^cut * height y u) + qsum q K) := by
    refine LiveTree.node r ?_
    intro i hi hi' a d
    have hu : label (w i) % 3 ≠ 0 :=
      fun h => d ((deadTest a).mpr ((hlabel i hi a).symm.trans h))
    rw [← hc i hi]
    exact (hrp i hi hi' a).tree hu
  refine ⟨_,_,?_,?_,fun h => (hd h).elim,fun _ => tr⟩
  · apply branch_volume_combine hy hs hl ha hb m
    intro e eh
    by_cases a : admissible (label u) (e+1)
    · exact (hrp (e+1) (by omega) eh a).mass
    · rw [illegal_branch hL _ (mt (hL.step e u hl).mp a), (hz _ a).1]
      simp
  · apply branch_exit_combine hy hL hr hl ha r
    intro e eh
    by_cases a : admissible (label u) (e+1)
    · exact (hrp (e+1) (by omega) eh a).front
    · rw [illegal_branch hL _ (mt (hL.step e u hl).mp a)]
      change 0 = y * q (e+1)
      rw [(hz _ a).2,mul_zero]

theorem tree_of_summable (hy : 0 < y) (hu : y ≤ 1)
    (hL : LegalLabels legal label) (hU : label []%3 ≠ 0)
    (hs : Summable (treeObs legal (volume y))) (hr : Summable (treeObs legal (exit y))) :
    UnitTree y (∑' w, treeObs legal (volume y) w) (∑' w, treeObs legal (exit y) w) := by
  obtain ⟨B,hB⟩ := surviving_depth hy hu hs
  have aux (k : ℕ) (u : List ℕ) (hk : B < u.length + k)
      (hl : legal u) (ha : survives y u) (hh : height y u ≤ 1) :
      ∃ m Q, Report legal label y u m Q := by
    induction k generalizing u with
    | zero => have := hB u hl ha; omega
    | succ k ih =>
      apply assemble hy hL hs hr hl ha hh
      intro e hc hv
      apply ih (e::u) (by rw [List.length_cons]; omega) hc hv
      exact ((survives_cons y e u).mp hv).2.trans (by norm_num)
  have ny : height y [] = y := by simp [height,Cuts.total]
  obtain ⟨m,Q,r⟩ := aux (B+1) [] (by simp) hL.root (by simp [survives,passing])
    (by rw [ny]; exact hu)
  have tr := r.tree hU
  rw [ny] at tr
  exact ⟨_,_,_,_,tr,by simpa [branch] using r.mass,by simpa [branch] using r.front⟩

end
end RL
