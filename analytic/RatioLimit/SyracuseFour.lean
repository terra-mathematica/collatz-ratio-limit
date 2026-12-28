import RatioLimit.Fixed

/-!
Adding 2 to the oldest exponent preserves the numerator of a word,
increases its total by 2, and divides its weight by 4. In particular,
on every finite quotient the Syracuse mass of 4x is at most four times
that of x. Both nonzero classes at the first level have positive mass.
-/

namespace RL
open Cuts
noncomputable section

private def bump : List ℕ → List ℕ
  | [] => []
  | [e] => [e+2]
  | e::d::w => e::bump (d::w)

private def unbump : List ℕ → List ℕ
  | [] => []
  | [e] => [e-2]
  | e::d::w => e::unbump (d::w)

private theorem bump_props (e : ℕ) (w : List ℕ) :
    (bump (e::w)).length = (e::w).length ∧
    total (bump (e::w)) = total (e::w) + 2 ∧
    numerator (bump (e::w)) = numerator (e::w) ∧
    unbump (bump (e::w)) = e::w := by
  induction w generalizing e with
  | nil => simp [bump,unbump,total,numerator]
  | cons d w ih =>
    obtain ⟨hl,ht,hn,hu⟩ := ih d
    have hh : unbump (e::bump (d::w)) = e::unbump (bump (d::w)) := by
      cases w <;> rfl
    rw [bump,hh,hu,List.length_cons,List.length_cons,hl,total,ht,total,numerator,hn,hl,numerator]
    simp only [and_true, true_and, total, numerator]
    omega

private theorem bump_inj : Function.Injective bump := by
  have h : Function.LeftInverse unbump bump := by
    intro w
    cases w with
    | nil => rfl
    | cons e v => exact (bump_props e v).2.2.2
  exact h.injective

private theorem syracuse_sum (n : ℕ) (x : ZMod (3^n)) :
    Summable (fun w : List ℕ => if w.length = n ∧ offset n w = x then weight w else 0) := by
  apply (wordSum n).of_nonneg_of_le
  · intro w
    unfold weight
    split <;> positivity
  intro w
  split
  · rename_i h
    simp [wordProb,h.1]
  · exact wordPos _ _

private theorem offset_bump (n e : ℕ) (w : List ℕ) :
    4 * offset n (bump (e::w)) = offset n (e::w) := by
  obtain ⟨_,ht,hn,_⟩ := bump_props e w
  have h := ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right n)
  push_cast at h
  unfold offset
  rw [ht,hn,pow_add]
  calc
    _ = (numerator (e::w) : ZMod (3^n)) * 2⁻¹ ^ total (e::w) * (2 * 2⁻¹)^2 := by ring
    _ = _ := by rw [h,one_pow,mul_one]

theorem syracuse_four (n : ℕ) (x : ZMod (3^n)) :
    syracuse n (4*x) ≤ 4 * syracuse n x := by
  unfold syracuse
  rw [← tsum_mul_left]
  refine (syracuse_sum n (4*x)).tsum_le_tsum_of_inj bump bump_inj ?_ ?_
    ((syracuse_sum n x).mul_left 4)
  · intro w _
    unfold weight
    split <;> positivity
  intro w
  split
  · rename_i h
    cases w with
    | nil =>
      have hn : n = 0 := h.1.symm
      subst n
      have : Subsingleton (ZMod (3^0)) := inferInstanceAs (Subsingleton (ZMod 1))
      rw [ite_eq_left ⟨rfl,Subsingleton.elim _ _⟩]
      norm_num [weight,bump,total]
    | cons e w =>
      have hu : IsUnit (4 : ZMod (3^n)) := by
        exact_mod_cast (ZMod.isUnit_iff_coprime 4 (3^n)).mpr ((show Nat.Coprime 4 3 by decide).pow_right n)
      have hx := hu.mul_left_cancel ((offset_bump n e w).trans h.2)
      obtain ⟨hl,ht,_⟩ := bump_props e w
      rw [ite_eq_left ⟨hl.trans h.1,hx⟩, weight, weight, ht, pow_add]
      exact le_of_eq (by ring)
  · unfold weight
    split <;> positivity

theorem syracuse_unit_pos (x : ZMod (3^1)) (h : x ≠ 0) : 0 < syracuse 1 x := by
  have hne : ∃ e : ℕ, offset 1 [e] = x := by
    have hx : x = 1 ∨ x = 2 := by
      have hv := ZMod.val_lt x
      have hn : x.val ≠ 0 := fun he => h (ZMod.val_injective _ (he.trans (show 0 = (0 : ZMod (3^1)).val by decide)))
      have hh : x.val = 1 ∨ x.val = 2 := by omega
      exact hh.imp (fun a => ZMod.val_injective _ (a.trans (by decide)))
        (fun a => ZMod.val_injective _ (a.trans (by decide)))
    rcases hx with rfl | rfl
    · exact ⟨1,by unfold offset; decide +kernel⟩
    · exact ⟨0,by unfold offset; decide +kernel⟩
  obtain ⟨e,he⟩ := hne
  refine lt_of_lt_of_le ?_ ((syracuse_sum 1 x).le_tsum [e] ?_)
  · rw [ite_eq_left ⟨rfl,he⟩, weight]
    positivity
  · intro w _
    unfold weight
    split <;> positivity

end
end RL
