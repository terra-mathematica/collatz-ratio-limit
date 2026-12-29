import IntegerRoots

/-!
Compressed gap balance at positive real scales for the original RL observables.
All accepted words are kept, with multiplicity. There is no non-return
assumption, no exceptional set, and no truncation of the rejected gaps.
-/

namespace IntegerRoots.Gap
open RL Cuts Filter
open scoped Topology Classical
noncomputable section

def gain (w : List ℕ) : ℝ := 3^w.length * weight w

def prob (e : ℕ) : ℝ := (1/2:ℝ)^(e+1)

def childHeight (h : ℝ) (e : ℕ) : ℝ := 2^(e+1)*h/3

def gate (z e : ℕ) : ℝ := if Front.admissible z (e+1) then 3 else 0

def score (f : ℝ → ℝ) (z : ℕ) (h : ℝ) : ℝ :=
  ∑' e, gate z e * (prob e * f (childHeight h e))

def base (f : ℝ → ℝ) (h : ℝ) : ℝ :=
  ∑' e, prob e * f (childHeight h e)

def bias (f : ℝ → ℝ) (z : ℕ) (h : ℝ) : ℝ :=
  score f z h - base f h

def one (_ : ℝ) : ℝ := 1

/-- Two centered coordinates on trits. -/
def δ (z : ℕ) : ℝ := if z%3=0 then -1 else if z%3=2 then 1 else 0
def τ (z : ℕ) : ℝ := if z%3=0 then -1 else if z%3=1 then 1 else 0

theorem gain_cons (e : ℕ) (w : List ℕ) :
    gain (e::w) = gain w * (3 * prob e) := by
  simp only [gain, prob, weight, total, List.length_cons, pow_add, pow_one]
  ring

theorem prob_sum : HasSum prob 1 := by
  have hh := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_right (1/2)
  rw [show ((1:ℝ)-1/2)⁻¹*(1/2)=1 by norm_num] at hh
  exact hh.congr_fun fun i => (pow_succ (1/2:ℝ) i).symm

theorem gate_abs (z e : ℕ) : |gate z e| ≤ 3 := by
  unfold gate
  split <;> norm_num

theorem gate_period (z e : ℕ) : gate z (e+2) = gate z e := by
  simp only [gate, show e+2+1=e+1+2 by omega, admissible_two]

theorem score_summable {f : ℝ → ℝ} {B : ℝ} (hb : ∀ t, |f t| ≤ B)
    (z : ℕ) (h : ℝ) :
    Summable (fun e => gate z e * (prob e * f (childHeight h e))) := by
  apply Summable.of_norm_bounded ((prob_sum.summable.mul_right B).mul_left 3)
  intro e
  have hp : 0 ≤ prob e := by unfold prob; positivity
  have hu : 0 ≤ B := (abs_nonneg _).trans (hb h)
  rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul (gate_abs z e) (mul_le_mul_of_nonneg_left (hb _) hp)
    (by positivity) (by norm_num)

theorem score_one (z : ℕ) (h : ℝ) : score one z h = 1 + δ z := by
  have hs := (score_summable (f:=one) (B:=1) (by simp [one]) z h).sum_add_tsum_nat_add 2
  have hh : ∀ e : ℕ, gate z (e+2) * (prob (e+2) * one (childHeight h (e+2))) =
      (1/4:ℝ)*(gate z e * (prob e * one (childHeight h e))) := by
    intro e
    simp only [gate_period, prob, one, show e+2+1=e+1+2 by omega, pow_add]
    ring
  simp only [hh, tsum_mul_left, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs
  change _ + 1/4 * score one z h = score one z h at hs
  have h0 : gate z 0 * (prob 0 * one (childHeight h 0)) +
      gate z 1 * (prob 1 * one (childHeight h 1)) = (3/4:ℝ)*(1+δ z) := by
    simp only [prob, gate, one, Front.admissible, δ]
    norm_num
    split_ifs <;> norm_num
    all_goals omega
  linarith

theorem base_one (h : ℝ) : base one h = 1 := by
  simpa [base, one] using prob_sum.tsum_eq

theorem finite_words (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    {w : List ℕ | legal3 n w ∧ survives y w}.Finite := by
  apply (eventually_cofinite.mp
    ((volume_at_nat n hy).tendsto_cofinite_zero.eventually (gt_mem_nhds hy))).subset
  intro w hw
  obtain ⟨hl,ha⟩ := hw
  change ¬treeObs (legal3 n) (volume y) w < y
  have hh : height y w ≤ 1 := by
    by_cases hm : w = []
    · subst w; simpa [height,total] using hu
    linarith [((survives_before hm).mp ha).2]
  have hk : (1:ℝ) ≤ runLength (height y w) := by
    exact_mod_cast (runLength_band (height_pos hy _) hh).1
  rw [accepted_volume hl ha]
  exact not_lt.mpr (le_mul_of_one_le_right hy.le hk)

def words (n : ℕ) (y : ℝ) : Finset (List ℕ) :=
  if p : 0 < y ∧ y ≤ 1 then (finite_words n p.1 p.2).toFinset else ∅

theorem mem_words {n : ℕ} {y : ℝ} {w : List ℕ} (hy : 0 < y) (hu : y ≤ 1) :
    w ∈ words n y ↔ legal3 n w ∧ survives y w := by
  rw [words, dite_eq_left ⟨hy,hu⟩, Set.Finite.mem_toFinset]
  rfl

theorem root_mem (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    [] ∈ words n y := (mem_words hy hu).mpr ⟨(labels3 _).root,by trivial⟩

theorem split_sum {g : List ℕ → ℝ} (hs : Summable g) :
    ∑' w, g w = g [] + ∑' w : List ℕ, ∑' e : ℕ, g (e::w) := by
  let a := fun p : List ℕ × ℕ => p.2::p.1
  have hi : Function.Injective a := by
    rintro ⟨v,e⟩ ⟨w,d⟩ h
    obtain ⟨h₁,h₂⟩ := List.cons.inj (show e::v = d::w from h)
    exact Prod.ext h₂ h₁
  let b := fun v => if v = [] then 0 else g v
  have hp : Function.support b ⊆ Set.range a := by
    rintro (_|⟨e,w⟩) h
    · exact False.elim (h (by simp [b]))
    exact ⟨(w,e),rfl⟩
  have he : ∀ p : List ℕ × ℕ, b (a p) = (g ∘ a) p := fun p => by simp [b,a]
  rw [hs.tsum_eq_add_tsum_ite [], ← hi.tsum_eq hp]
  change g [] + (∑' p, b (a p)) = _
  simp_rw [he]
  rw [(hs.comp_injective hi).tsum_prod]
  rfl


private def attach (n : ℕ) (y : ℝ) (f : ℝ → ℝ) (w : List ℕ) : ℝ :=
  if w ∈ words n y then gain w * f (height y w) else 0

private theorem attach_summable (n : ℕ) (y : ℝ) (f : ℝ → ℝ) :
    Summable (attach n y f) :=
  summable_of_ne_finset_zero (s:=words n y) fun _ hm => ite_eq_right hm

private theorem attach_sum (n : ℕ) (y : ℝ) (f : ℝ → ℝ) :
    ∑' w, attach n y f w = ∑ w ∈ words n y, gain w * f (height y w) := by
  unfold attach
  rw [tsum_eq_sum (s:=words n y) (fun _ hm => ite_eq_right hm)]
  exact Finset.sum_congr rfl fun _ hm => ite_eq_left hm

private theorem attach_empty (n : ℕ) {y : ℝ} (f : ℝ → ℝ) (hy : 0 < y) (hu : y ≤ 1) :
    attach n y f [] = f y := by
  rw [attach,ite_eq_left (root_mem n hy hu)]
  simp [gain,weight,height,total]

private theorem split_attached {g : List ℕ → ℝ} {n : ℕ} {y : ℝ} {f : ℝ → ℝ}
    (hs : Summable g)
    (step : ∀ w e, g (e::w) =
      if w ∈ words n y then
        gain w * (gate (label3 n w) e * (prob e * f (childHeight (height y w) e)))
      else 0) :
    ∑' w, g w = g [] + ∑ w ∈ words n y, gain w * score f (label3 n w) (height y w) := by
  rw [split_sum hs,tsum_eq_sum (s:=words n y)]
  · congr 1
    apply Finset.sum_congr rfl
    intro w hw
    simp_rw [step, ite_eq_left hw, tsum_mul_left]
    rfl
  · intro w hw
    simp [step,hw]

private theorem exit_child (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (w : List ℕ) (e : ℕ) :
    (attach n y one + treeObs (legal3 n) (exit y)) (e::w) =
      if w ∈ words n y then
        gain w * (gate (label3 n w) e * (prob e * one (childHeight (height y w) e)))
      else 0 := by
  simp only [Pi.add_apply, attach, treeObs, mem_words hy hu,
    survives_cons, exit_cons]
  by_cases hl : legal3 n w
  · simp only [(labels3 _).step e w hl]
    by_cases hz : Front.admissible (label3 n w) (e+1)
    · by_cases hs : survives y w
      · rcases le_or_gt (height y (e::w)) (2/3) with hp|hp
        · simp only [one, gain_cons, gate, hl, hz, hs, hp, not_lt.mpr hp, and_true,
            and_false, ite_true, ite_false, mul_zero, add_zero]
          ring
        · simp only [one, gate, hl, hz, hs, hp, not_le.mpr hp, and_true, and_false,
            ite_true, ite_false, zero_add]
          change gain (e::w) = _
          rw [gain_cons]
          ring
      · simp [hs]
    · simp [hz,gate]
  · have hm := mt ((labels3 (n:ℤ_[3])).tail e w) hl
    simp [hl,hm]

/-- At every positive scale at most one, the full first-exit likelihood
is the initial mass plus a finite sum of signed local trit charges. -/
theorem exit_balance (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    R y n = 1 + ∑ w ∈ words n y, gain w * δ (label3 n w) := by
  have hh := split_attached ((attach_summable n y one).add (exit_at_nat n hy))
    (exit_child n hy hu)
  have he : treeObs (legal3 n) (exit y) [] = 0 := by simp [treeObs, exit]
  rw [he, add_zero, attach_empty _ _ hy hu,
    (attach_summable n y one).tsum_add (exit_at_nat n hy), attach_sum,
    ← density_treeObs3] at hh
  simp only [score_one, one, mul_add, mul_one, Finset.sum_add_distrib] at hh
  unfold R
  linarith


private theorem mean_sum {h : ℝ} (hh : 0 < h) : meanΦ h = ∑' w, volume h w := by
  rw [meanΦ, volume_density, density_integral _ (volume_sum hh)]

private theorem scalar_cut {h : ℝ} (hh : 0 < h) :
    scalar h = if h ≤ 2/3 then meanΦ h else 0 := by
  simp only [scalar,hh,true_and,mean_sum hh]

/-- The fair geometric gap law for the published scalar response. -/
theorem mean_run {h : ℝ} (hh : 0 < h) :
    meanΦ h = h*(runLength h:ℝ) + base scalar h := by
  have he : branch (volume h) [] = meanΦ h := by simp [branch, mean_sum hh]
  have hv : volume h [] = h * (runLength h : ℝ) := by
    simp [volume, survives, passing, weight, height, total]
  rw [← he, branch_split (volume_sum hh), hv]
  congr 1
  apply tsum_congr
  intro e
  have ht : height h [e] = childHeight h e := by
    rw [height_cons]; simp [childHeight, height, total]
  have ha : survives h [e] ↔ childHeight h e ≤ 2/3 := by
    rw [survives_cons, ht, and_iff_right (by trivial)]
  have hw : weight [e] = prob e := by simp [weight, total, prob]
  have hp : 0 < childHeight h e := ht ▸ height_pos hh [e]
  by_cases hs : childHeight h e ≤ 2/3
  · simp only [branch, volume_cat, ite_eq_left (ha.mpr hs), ht, hw, tsum_mul_left,
      scalar_cut hp, ite_eq_left hs, mean_sum hp]
  · simp [branch,volume_cat,ha,hs,scalar_cut hp]

private theorem mean_child (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (w : List ℕ) (e : ℕ) :
    attach n y meanΦ (e::w) =
      if w ∈ words n y then
        gain w * (gate (label3 n w) e * (prob e * scalar (childHeight (height y w) e)))
      else 0 := by
  have he : height y (e::w) = childHeight (height y w) e := height_cons y e w
  have hp := height_pos hy (e::w)
  simp only [attach, mem_words hy hu, survives_cons, ← he, scalar_cut hp]
  by_cases hl : legal3 n w
  · simp only [(labels3 _).step e w hl, gate, gain_cons, hl, true_and]
    split_ifs <;> first | ring1 | tauto
  · have hm := mt ((labels3 (n:ℤ_[3])).tail e w) hl
    simp [hl,hm]

theorem volume_words (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    y * M y n = ∑ w ∈ words n y, gain w * (height y w * (runLength (height y w):ℝ)) := by
  change Φ y n = _
  rw [volume_density, density_treeObs3, tsum_eq_sum (s:=words n y)]
  · apply Finset.sum_congr rfl
    intro w hw
    obtain ⟨hl,ha⟩ := (mem_words hy hu).mp hw
    rw [accepted_volume hl ha, ← mul_assoc, gain, normalized_weight]
  · intro w hw
    rw [mem_words hy hu] at hw
    by_cases hl : legal3 n w
    · have ha : ¬ survives y w := fun hs => hw ⟨hl,hs⟩
      simp [treeObs,volume,ha]
    simp [treeObs,hl]

/-- Exact signed source for the full multiplicity count. The child
response includes the cut at height 2/3. -/
theorem count_balance (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    y * M y n = meanΦ y +
      ∑ w ∈ words n y, gain w * bias scalar (label3 n w) (height y w) := by
  have h := split_attached (attach_summable n y meanΦ) (mean_child n hy hu)
  rw [attach_empty _ _ hy hu, attach_sum] at h
  have h' : (∑ w ∈ words n y, gain w * meanΦ (height y w)) =
      y * M y n + ∑ w ∈ words n y, gain w * base scalar (height y w) := by
    rw [volume_words n hy hu, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [mean_run (height_pos hy w),mul_add]
  rw [h'] at h
  simp only [bias,mul_sub,Finset.sum_sub_distrib]
  linarith


end
end IntegerRoots.Gap
