import RatioLimit.Mass

namespace RL
open Cuts
open scoped Classical
noncomputable section

/-- Aggregate all extensions of a fixed nonempty prefix. On a first
rejection only the empty extension contributes, with payoff -c. -/
theorem signed_tail (hExit : ∀ t : ℝ, 0 < t → HasSum (exit t) 1)
    {y : ℝ} (hy : 0 < y) (c : ℝ) (u : List ℕ) (hu : u ≠ [])
    (hv : Summable (volume y)) :
    ∑' v : List ℕ, signed c y (v++u) =
      if passing y u.length u then weight u * (scalar (height y u) - c) else 0 := by
  have ht := height_pos hy u
  by_cases hp : survives y u
  · have hh := (survives_before hu).mp hp
    rw [ite_eq_left hh.1,scalar,ite_eq_left ⟨ht,hh.2⟩]
    have hs : Summable (fun v => volume y (v++u)) :=
      hv.comp_injective (fun _ _ h => List.append_cancel_right h)
    have hq : HasSum (fun v => c * exit y (v++u)) (c * (weight u * 1)) := by
      refine (((hExit _ ht).mul_left (weight u)).mul_left c).congr_fun ?_
      intro v
      by_cases he : v = []
      · subst v
        simp [exit_survives hp, show exit (height y u) [] = 0 by simp [exit]]
      rw [exit_cat y v u he, ite_eq_left hp]
    simp only [signed]
    rw [hs.tsum_sub hq.summable, hq.tsum_eq]
    simp only [volume_cat, ite_eq_left hp, tsum_mul_left]
    ring
  · rw [tsum_eq_single []]
    · rw [List.nil_append,signed,volume,ite_eq_right hp,exit]
      rw [survives_before hu] at hp
      by_cases hh : passing y u.length u
      · have hb := lt_of_not_ge (fun h => hp ⟨hh,h⟩)
        rw [ite_eq_left ⟨hu,hh,hb⟩, ite_eq_left hh, scalar,
          ite_eq_right (fun h => (not_le.mpr hb) h.2)]
        ring
      · simp [hh]
    intro v hne
    rw [signed, volume_cat, exit_cat y v u hne, ite_eq_right hp, ite_eq_right hp]
    ring

theorem offset_cat {n : ℕ} (u : List ℕ) (hu : u.length = n) (v : List ℕ) :
    offset n (v++u) = offset n u := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    rw [← ih, List.cons_append]
    have h : (3:ZMod (3^n))^(v++u).length = 0 := by
      rw [List.length_append, hu, pow_add]
      have hN := ZMod.natCast_self (3^n)
      push_cast at hN
      rw [hN,mul_zero]
    have hi := ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right n)
    push_cast at hi
    simp only [offset, numerator, total, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, h, add_zero]
    rw [pow_add _ (total (v++u)), mul_comm _ (_ ^ (e+1)), mul_mul_mul_comm, ← mul_pow, hi, one_pow, one_mul]

def glue (n : ℕ) (p : {u : List ℕ // u.length = n} × List ℕ) := p.2 ++ p.1.val

theorem glue_inj (n : ℕ) : Function.Injective (glue n) := by
  rintro ⟨⟨u,hu⟩,v⟩ ⟨⟨a,ha⟩,b⟩ h
  change v++u = b++a at h
  have hl := congrArg List.length h
  simp only [List.length_append,hu,ha] at hl
  have eq := List.append_inj_right h (Nat.add_right_cancel hl)
  subst a
  have hv := List.append_cancel_right h
  subst b
  rfl

theorem split_long (n : ℕ) (p : List ℕ → ℝ) (hp : Summable p)
    (hz : ∀ w : List ℕ, w.length < n → p w = 0) :
    ∑' w : List ℕ, p w =
      ∑' u : List ℕ, if u.length = n then ∑' v : List ℕ, p (v ++ u) else 0 := by
  have hs : Function.support p ⊆ Set.range (glue n) := by
    intro w hw
    have hl : n ≤ w.length := le_of_not_gt (fun h => hw (hz w h))
    exact ⟨(⟨w.drop (w.length-n),by rw [List.length_drop]; omega⟩, w.take (w.length-n)),
      List.take_append_drop _ _⟩
  rw [← (glue_inj n).tsum_eq hs]
  refine (hp.comp_injective (glue_inj n)).tsum_prod.trans ?_
  simpa only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, glue] using!
    (tsum_subtype {u : List ℕ | u.length = n} (fun u => ∑' v : List ℕ, p (v++u)))

def long (p : List ℕ → ℝ) (n : ℕ) (x : ZMod (3^n)) (w : List ℕ) :=
  if n ≤ w.length then (if offset n w = x then p w else 0) else 0

theorem long_sum {p : List ℕ → ℝ} (hp : Summable p) (n : ℕ) (x : ZMod (3^n)) :
    Summable (long p n x) := by
  refine ((hp.indicator {w | offset n w = x}).indicator {w | n ≤ w.length}).congr ?_
  intro w
  simp [long,Set.indicator]
  split_ifs <;> rfl

def atoms (F : ℝ → ℝ) (c y : ℝ) (n : ℕ) (x : ZMod (3^n)) :=
  ∑' w : List ℕ, if w.length = n then wordMass F c y n w x else 0

theorem long_atoms (hExit : ∀ t : ℝ, 0 < t → HasSum (exit t) 1)
    {y : ℝ} (hy : 0 < y) (c : ℝ) (hv : Summable (volume y)) (n : ℕ) (hn : 0 < n)
    (x : ZMod (3^n)) :
    ∑' w, long (signed c y) n x w = atoms scalar c y n x := by
  have hs : Summable (signed c y) := hv.sub ((hExit y hy).summable.mul_left c)
  rw [split_long n _ (long_sum hs n x) (fun w h => by simp [long,not_le.mpr h])]
  apply tsum_congr
  intro u
  by_cases hl : u.length = n
  · have hu : u ≠ [] := by intro h; simp [h] at hl; omega
    have he (v : List ℕ) : n ≤ (v ++ u).length := by simp [hl]
    simp only [ite_eq_left hl,long,ite_eq_left (he _),offset_cat u hl]
    by_cases hz : offset n u = x
    · simp only [ite_eq_left hz]
      rw [signed_tail hExit hy c u hu hv]
      simp only [wordMass,hz,and_true,height,hl]
    · simp [hz,wordMass]
  · simp [hl]

end
end RL
