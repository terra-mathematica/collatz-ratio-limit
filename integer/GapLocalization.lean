import GapOrbit

/-!
Large odd counts and large labels are different restrictions.
This file eliminates the former in favor of the latter. In particular
the contribution of *all* legal words at bounded labels and late counts
is negligible uniformly in the initial height, without assuming escape.
-/

namespace IntegerRoots.Gap
open RL Cuts Filter
open scoped Topology Classical
noncomputable section

theorem length_le_total (w : List ℕ) : w.length ≤ total w := by
  induction w with
  | nil => simp
  | cons e v ih => simp only [List.length_cons,total]; omega

/-- All legal words at one source and beyond one date are controlled
by a single forward orbit with no duplication of times. -/
theorem one_label_bound {n : ℕ} (hn : 0 < n) (x k : ℕ) (S : Finset (List ℕ))
    (hs : ∀ w ∈ S, legal3 n w ∧ k ≤ w.length ∧ value n w = x) :
    ∑ w ∈ S, gain w ≤ (n:ℝ) * ∑' t, earned n x (t+k) := by
  let f := fun w => total w - k
  have hh (w) (hw : w ∈ S) : f w + k = total w :=
    Nat.sub_add_cancel ((hs w hw).2.1.trans (length_le_total w))
  have hi : Set.InjOn f (↑S : Set (List ℕ)) := by
    intro u hu v hv h
    apply word_unique (hs u hu).1 (hs v hv).1 ((hs u hu).2.2.trans (hs v hv).2.2.symm)
    rw [← hh u hu, ← hh v hv, h]
  have hg (w) (hw : w ∈ S) : gain w ≤ (n:ℝ) * earned n x (f w+k) := by
    obtain ⟨hl,_,hx⟩ := hs w hw
    obtain ⟨ha,hb⟩ := reaches hl
    rw [hh w hw,← hx, earned, ite_eq_left ha, ← hb]
    apply le_mul_of_one_le_left (gain_nonneg _)
    exact_mod_cast value_pos hn hl
  have he : Summable (fun t => earned n x (t+k)) :=
    (summable_nat_add_iff k).mpr (visit_summable hn x)
  refine (Finset.sum_le_sum hg).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he' := he.sum_le_tsum (S.image f) (fun _ _ => earned_nonneg _ _ _)
  rw [Finset.sum_image hi] at he'
  exact he'

def remainder (n H k : ℕ) : ℝ :=
  ∑ x ∈ Finset.range (H+1), (n:ℝ) * ∑' t, earned n x (t+k)

theorem remainder_zero (n H : ℕ) : Tendsto (remainder n H) atTop (𝓝 0) := by
  have hi := tendsto_finsetSum (f:=fun x k => (n:ℝ) * ∑' t, earned n x (t+k))
    (a:=fun _ => (n:ℝ) * 0) (Finset.range (H+1))
    (fun x _ => (tendsto_sum_nat_add (earned n x)).const_mul (n:ℝ))
  unfold remainder
  simpa using hi

theorem low_bound {n : ℕ} (hn : 0 < n) (H k : ℕ) (S : Finset (List ℕ))
    (hs : ∀ w ∈ S, legal3 n w ∧ k ≤ w.length ∧ value n w ≤ H) :
    ∑ w ∈ S, gain w ≤ remainder n H k := by
  have hm : ∀ w ∈ S, value n w ∈ Finset.range (H+1) :=
    fun w hw => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hs w hw).2.2)
  rw [← Finset.sum_fiberwise_of_maps_to hm gain]
  apply Finset.sum_le_sum
  intro x _
  apply one_label_bound hn
  intro w hw
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hw
  exact ⟨(hs w ha).1,(hs w ha).2.1,hb⟩

theorem variation_majorant (n : ℕ) (S : Finset (List ℕ)) :
    variation n S ≤ 2 * ∑ w ∈ S, gain w := by
  have hm : ∀ w ∈ S, clock w ∈ S.image clock := fun _ h => Finset.mem_image_of_mem clock h
  have hh (b : ℕ → ℝ) (hb : ∀ z, |b z| ≤ 1) (p : ℕ × ℕ) :
      |mass n S b p| ≤ ∑ w ∈ S with clock w = p, gain w := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro w _
    rw [abs_mul,abs_of_nonneg (gain_nonneg _)]
    exact mul_le_of_le_one_right (gain_nonneg _) (hb _)
  rw [← Finset.sum_fiberwise_of_maps_to hm gain,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  rw [two_mul]
  exact add_le_add (hh τ τ_abs p) (hh δ δ_abs p)

theorem variation_ambient (n : ℕ) {S T : Finset (List ℕ)} (hs : S ⊆ T) :
    variation n S =
      ∑ p ∈ T.image clock, (|mass n S τ p| + |mass n S δ p|) := by
  apply Finset.sum_subset (Finset.image_mono clock hs)
  intro p _ hp
  have hz : (S.filter fun w => clock w = p) = ∅ := by
    ext w
    simp only [Finset.mem_filter,Finset.notMem_empty,iff_false]
    exact fun h => hp (Finset.mem_image.mpr ⟨w,h.1,h.2⟩)
  simp only [mass,hz,Finset.sum_empty,abs_zero,add_zero]

theorem variation_split (n : ℕ) (S : Finset (List ℕ)) (P : List ℕ → Prop) [DecidablePred P] :
    variation n S ≤ variation n (S.filter P) + variation n (S.filter fun w => ¬ P w) := by
  have hm (p : ℕ × ℕ) (b : ℕ → ℝ) :
      mass n S b p = mass n (S.filter P) b p + mass n (S.filter (fun w => ¬ P w)) b p := by
    simp only [mass,Finset.sum_filter]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    by_cases h : P w <;> simp [h]
  rw [variation_ambient n (Finset.filter_subset P S),
    variation_ambient n (Finset.filter_subset (fun w => ¬P w) S),← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  rw [hm p τ, hm p δ, add_add_add_comm (|mass n (S.filter P) τ p|)]
  exact add_le_add (abs_add_le _ _) (abs_add_le _ _)

theorem variation_filter_clock (n : ℕ) (S : Finset (List ℕ)) (k : ℕ) :
    variation n (S.filter fun w => ¬ w.length < k) ≤ variation n S := by
  rw [variation_ambient n (Finset.filter_subset (fun w => ¬ w.length < k) S)]
  apply Finset.sum_le_sum
  intro p _
  have hm (b : ℕ → ℝ) : mass n (S.filter fun w => ¬ w.length < k) b p =
      if ¬ p.2 < k then mass n S b p else 0 := by
    unfold mass
    split
    · rename_i h
      congr 1
      ext w
      simp only [Finset.mem_filter]
      have hv : clock w = p → ¬ w.length < k := by
        intro he
        rw [← he] at h; exact h
      tauto
    rename_i h
    apply Finset.sum_eq_zero
    intro w hw
    obtain ⟨hu,he⟩ := Finset.mem_filter.mp hw
    rw [← he] at h
    exact False.elim (h (Finset.mem_filter.mp hu).2)
  rw [hm τ,hm δ]
  split
  · exact le_rfl
  simp only [abs_zero,add_zero]
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)


/-- Accepted words starting (in the forward direction) strictly above H. -/
def high (n H : ℕ) (y : ℝ) :=
  (words n y).filter (fun w => ¬ value n w ≤ H)

/-- The high-label grouped cancellation estimate. The cutoff may depend
on the root and tolerance but may not depend on the initial height. -/
def Localized (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H, ∀ᶠ y : ℝ in 𝓝[>] 0, variation n (high n H y) ≤ ε

theorem split_labels {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) (H k : ℕ) :
    variation n (late n y k) ≤ 2 * remainder n H k + variation n (high n H y) := by
  refine (variation_split n (late n y k) (fun w => value n w ≤ H)).trans (add_le_add ?_ ?_)
  · refine (variation_majorant n _).trans (mul_le_mul_of_nonneg_left (low_bound hn H k _ ?_)
      (by norm_num))
    intro w hw
    obtain ⟨hl,hv⟩ := Finset.mem_filter.mp hw
    obtain ⟨ha,hk⟩ := Finset.mem_filter.mp hl
    exact ⟨((mem_words hy hu).mp ha).1, le_of_not_gt hk, hv⟩
  · have he : ((late n y k).filter (fun w => ¬ value n w ≤ H)) =
        ((high n H y).filter fun w => ¬ w.length < k) := by
      ext w
      simp only [late,high,Finset.mem_filter]
      tauto
    rw [he]
    exact variation_filter_clock n (high n H y) k

theorem tight_of_localized {n : ℕ} (hn : 0 < n) (ht : Localized n) : Tight n := by
  intro ε he
  obtain ⟨H,hh⟩ := ht (ε/2) (by positivity)
  filter_upwards [(remainder_zero n H).eventually
    (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity))] with k hk
  filter_upwards [hh,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with y hh' hy hu
  linarith [split_labels hn (show 0 < y from hy) hu.le H k]

theorem limits_of_localized {n : ℕ} (hn : 0 < n) (ht : Localized n) :
    ∃ B, Tendsto (digit n) atTop (𝓝 B) ∧
      Tendsto (fun y => R y n) (𝓝[>] (0:ℝ)) (𝓝 B) ∧
      Tendsto (fun y => y*M y n) (𝓝[>] (0:ℝ)) (𝓝 (cStar * B)) :=
  joint_limits (tight_of_localized hn ht)

theorem ratio_of_localized {n : ℕ} (hn : 0 < n) (ht : Localized n)
    {b : ℝ} (hb : 0 < b) (hl : ∀ᶠ k in atTop, b ≤ digit n k) :
    Tendsto (fun y => y*M y n / R y n) (𝓝[>] (0:ℝ)) (𝓝 cStar) :=
  ratio_of_tight (tight_of_localized hn ht) hb hl

end
end IntegerRoots.Gap
