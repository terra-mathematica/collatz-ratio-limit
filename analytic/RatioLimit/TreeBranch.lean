import RatioLimit.TreeLabel
import RatioLimit.TreeFront

namespace RL
open Front Cuts
open scoped Classical
noncomputable section

def branch (f : List ℕ → ℝ) (u : List ℕ) : ℝ := ∑' v, f (v++u)

/-- Partition the nonempty continuations by their oldest remaining letter. -/
theorem branch_split {f : List ℕ → ℝ} (hf : Summable f) (u : List ℕ) :
    branch f u = f u + ∑' e, branch f (e::u) := by
  let g := fun v : List ℕ => f (v++u)
  let a := fun p : ℕ × List ℕ => p.2++[p.1]
  have hi : Function.Injective a := by
    rintro ⟨e,v⟩ ⟨d,w⟩ h
    obtain ⟨h₁,h₂⟩ := List.append_inj' (show v++[e] = w++[d] from h) rfl
    exact Prod.ext (List.cons.inj h₂).1 h₁
  have hg : Summable g := hf.comp_injective
    (i := fun v => v++u) (fun _ _ h => List.append_cancel_right h)
  let h := fun v => if v = [] then 0 else g v
  have hp : Function.support h ⊆ Set.range a := by
    intro v hv
    induction v using List.reverseRecOn with
    | nil => exact False.elim (hv (by simp [h]))
    | append_singleton w e _ => exact ⟨(e,w),rfl⟩
  have he : ∀ p : ℕ × List ℕ, h (a p) = (g ∘ a) p := fun p => by simp [h,a]
  change ∑' v, g v = _
  rw [hg.tsum_eq_add_tsum_ite [], ← hi.tsum_eq hp]
  change g [] + (∑' p, h (a p)) = _
  simp_rw [he]
  rw [(hg.comp_injective hi).tsum_prod]
  simp [branch,g,a]

variable {legal : List ℕ → Prop} {label : List ℕ → ℕ} {y : ℝ}

theorem illegal_branch (hl : LegalLabels legal label) (f : List ℕ → ℝ)
    {u : List ℕ} (h : ¬legal u) : branch (treeObs legal f) u = 0 := by
  have hs : ∀ v, ¬legal (v++u) := by
    intro v
    induction v with
    | nil => exact h
    | cons e v ih => exact fun hm => ih (hl.tail e (v++u) hm)
  simp [branch,treeObs,hs]

theorem failed_volume {u : List ℕ} (hn : ¬survives y u) :
    branch (treeObs legal (volume y)) u = 0 := by
  simp [branch,treeObs,volume_cat,hn]

theorem failed_exit {u : List ℕ} (hn : ¬survives y u) :
    branch (treeObs legal (exit y)) u = treeObs legal (exit y) u := by
  unfold branch
  rw [tsum_eq_single [] (fun v hv => by simp [treeObs,exit_cat y v u hv,hn])]
  rfl

theorem height_cons (y : ℝ) (e : ℕ) (u : List ℕ) :
    height y (e::u) = 2^(e+1)*height y u/3 := by
  simp only [height,total,List.length_cons,pow_add,pow_one]
  ring

theorem admissible_height {Y : ℝ} {K : ℕ} (hy : 0 < Y) (hb : RealBand Y K) (i : ℕ) :
    2^i*Y/3 ≤ 2/3 ↔ i ≤ K := by
  constructor
  · intro h
    by_contra ht
    have hu := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show K+1 ≤ i by omega)) hy.le
    rw [pow_succ] at hu
    linarith [hb.1]
  · intro h
    have hu := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h) hy.le
    linarith [hb.2]

theorem survives_step {u : List ℕ} {K : ℕ} (hy : 0 < y)
    (hu : survives y u) (hb : RealBand (height y u) K) (e : ℕ) :
    survives y (e::u) ↔ e+1 ≤ K := by
  rw [survives_cons, and_iff_right hu, height_cons, admissible_height (height_pos hy _) hb]

theorem normalized_weight (y : ℝ) (u : List ℕ) :
    3^u.length * weight u * height y u = y := by
  unfold weight height
  rw [div_pow,one_pow]
  field_simp

theorem accepted_volume {u : List ℕ} (hl : legal u) (hs : survives y u) :
    treeObs legal (volume y) u = y * (runLength (height y u):ℝ) := by
  rw [treeObs,ite_eq_left hl,volume,ite_eq_left hs, ← mul_assoc, ← mul_assoc, normalized_weight]

theorem accepted_exit {u : List ℕ} (hs : survives y u) :
    treeObs legal (exit y) u = 0 := by
  simp [treeObs,exit_survives hs]

theorem overshoot_value (hy : 0 < y) {u : List ℕ} {e : ℕ}
    (hl : legal (e::u)) (hu : survives y u) (hs : ¬survives y (e::u)) :
    branch (treeObs legal (exit y)) (e::u) = y * (3/(2^(e+1)*height y u)) := by
  have ht : 2/3 < height y (e::u) := by
    rw [survives_cons] at hs
    exact lt_of_not_ge (fun h => hs ⟨hu,h⟩)
  rw [failed_exit hs, treeObs, ite_eq_left hl, exit_cons, ite_eq_left ⟨hu,ht⟩]
  have h := normalized_weight y (e::u)
  rw [height_cons] at h
  have hp := height_pos hy u
  field_simp
  linarith

theorem surviving_depth {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (hs : Summable (treeObs legal (volume y))) :
    ∃ B : ℕ, ∀ u, legal u → survives y u → u.length ≤ B := by
  have h := Filter.eventually_cofinite.mp (hs.tendsto_cofinite_zero.eventually
    (gt_mem_nhds hy))
  obtain ⟨B,hB⟩ := (h.image List.length).bddAbove
  refine ⟨B,?_⟩
  intro u hl ha
  have hh : height y u ≤ 1 := by
    by_cases hm : u = []
    · subst u; simpa [height,total] using hu
    · linarith [((survives_before hm).mp ha).2]
  have hk : (1:ℝ) ≤ runLength (height y u) := by
    exact_mod_cast (runLength_band (height_pos hy _) hh).1
  apply hB
  refine ⟨u,?_,rfl⟩
  change ¬ treeObs legal (volume y) u < y
  rw [accepted_volume hl ha]
  exact not_lt.mpr (le_mul_of_one_le_right hy.le hk)

end
end RL
