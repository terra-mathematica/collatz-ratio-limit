import RatioLimit.HaarWords
import RatioLimit.TreeLabel

/-!
The actual 3-adic coordinate at a legal word is characterized by
3^n z' = 2^D z - numerator. Reducing this coordinate modulo nine gives
both the admission test and the correct ternary label of the child.
-/

open Cuts
namespace RL
noncomputable section

def legal3 (z : ℤ_[3]) (w : List ℕ) : Prop := res3 w.length z = offset w.length w

private def diff3 (z : ℤ_[3]) (w : List ℕ) := 2^total w * z - numerator w

private theorem diff3_cons (z : ℤ_[3]) (e : ℕ) (w : List ℕ) :
    diff3 z (e::w) = 2^(e+1)*diff3 z w - 3^w.length := by
  simp only [diff3, total, numerator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  ring

private theorem two_unit3 (n : ℕ) : IsUnit (2 : ZMod (3^n)) := by
  exact_mod_cast (ZMod.isUnit_iff_coprime 2 (3^n)).mpr ((show Nat.Coprime 2 3 by decide).pow_right n)

theorem res3_zero (z : ℤ_[3]) (n : ℕ) : (3:ℤ_[3])^n ∣ z ↔ res3 n z = 0 := by
  rw [res3, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton, Nat.cast_ofNat]

private theorem legal3_iff (z : ℤ_[3]) (w : List ℕ) : legal3 z w ↔
    (3:ℤ_[3])^w.length ∣ diff3 z w := by
  rw [res3_zero, legal3, diff3, res3, map_sub, map_mul, map_pow, map_ofNat,
    map_natCast, sub_eq_zero, clear_offset]
  exact ⟨fun h => congrArg _ h, (two_unit3 w.length |>.pow _).mul_left_cancel⟩

private theorem legal3_nil (z : ℤ_[3]) : legal3 z [] := by simp [legal3_iff]

private theorem legal3_tail (z : ℤ_[3]) (e : ℕ) (w : List ℕ)
    (h : legal3 z (e::w)) : legal3 z w := by
  rw [legal3_iff, List.length_cons, pow_succ, diff3_cons] at h
  have ht := (dvd_sub_left (dvd_refl _)).mp (dvd_of_mul_right_dvd h)
  rw [res3_zero, res3, map_mul, map_pow, map_ofNat] at ht
  rw [legal3_iff, res3_zero, res3]
  apply ((two_unit3 w.length).pow (e+1)).mul_left_cancel
  rw [mul_zero]
  exact ht

/-- Only legal words use this coordinate. The arbitrary zero value
elsewhere has no part in the recursion. -/
def coord3 (z : ℤ_[3]) (w : List ℕ) : ℤ_[3] := by
  classical
  exact if h : legal3 z w then ((legal3_iff z w).mp h).choose else 0

def label3 (z : ℤ_[3]) (w : List ℕ) : ℕ := (res3 2 (coord3 z w)).val

private theorem coord3_spec (z : ℤ_[3]) (w : List ℕ) (h : legal3 z w) :
    diff3 z w = 3^w.length * coord3 z w := by
  rw [coord3, dite_eq_left h]
  exact ((legal3_iff z w).mp h).choose_spec

theorem coord3_root (z : ℤ_[3]) : coord3 z [] = z := by
  simpa [diff3, total, numerator] using (coord3_spec z [] (legal3_nil z)).symm

theorem coord3_step (z : ℤ_[3]) (e : ℕ) (w : List ℕ) (h : legal3 z (e::w)) :
    3 * coord3 z (e::w) + 1 = 2^(e+1) * coord3 z w := by
  have hc := coord3_spec z _ h
  rw [diff3_cons, coord3_spec z _ (legal3_tail z e w h), List.length_cons, pow_succ] at hc
  apply mul_left_cancel₀ (pow_ne_zero w.length (by norm_num : (3 : ℤ_[3]) ≠ 0))
  linear_combination -hc

theorem label3_cast (z : ℤ_[3]) (w : List ℕ) {n : ℕ} (h : n ≤ 2) :
    (label3 z w : ZMod (3^n)) = res3 n (coord3 z w) := by
  rw [label3, ← ZMod.cast_eq_val, res3_cast h]

private theorem ad3 (a e : ℕ) :
    Front.admissible a e ↔ (2:ZMod (3^1))^e*a = 1 := by
  have h := ZMod.natCast_eq_natCast_iff (2^e*a) 1 (3^1)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h
  exact h.symm

private theorem legal3_step (z : ℤ_[3]) (e : ℕ) (w : List ℕ) (h : legal3 z w) :
    legal3 z (e::w) ↔ Front.admissible (label3 z w) (e+1) := by
  rw [legal3_iff, List.length_cons, pow_succ, diff3_cons, coord3_spec z _ h]
  rw [show 2^(e+1) * ((3:ℤ_[3])^w.length * coord3 z w) - 3^w.length =
      3^w.length * (2^(e+1) * coord3 z w - 1) by ring]
  rw [mul_dvd_mul_iff_left (pow_ne_zero w.length (by norm_num : (3:ℤ_[3]) ≠ 0)),
    ad3, label3_cast z w (by decide : 1 ≤ 2)]
  have he (v : ℤ_[3]) : (3:ℤ_[3]) ∣ v ↔ res3 1 v = 0 := by
    simpa only [pow_one] using res3_zero v 1
  rw [he, res3, map_sub, map_mul, map_pow, map_ofNat, map_one, sub_eq_zero]

theorem labels3 (z : ℤ_[3]) : LegalLabels (legal3 z) (label3 z) where
  root := legal3_nil z
  tail := legal3_tail z
  step := legal3_step z
  child := by
    intro e w h
    have hc := congrArg (PadicInt.toZModPow (p := 3) 2) (coord3_step z e w h)
    have hm : 3 * label3 z (e::w) + 1 ≡ 2^(e+1) * label3 z w [MOD 3^2] := by
      rw [← ZMod.natCast_eq_natCast_iff _ _ (3^2), Nat.cast_add, Nat.cast_mul, Nat.cast_one,
        Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
        label3_cast z _ (le_refl 2), label3_cast z w (le_refl 2)]
      simpa only [res3, map_add, map_one, map_mul, map_pow, map_ofNat] using hc
    unfold Front.child
    unfold Nat.ModEq at hm
    omega

theorem unit3 (z : ℤ_[3]) (h : res3 1 z ≠ 0) : label3 z [] % 3 ≠ 0 := by
  intro hz
  apply h
  rw [← coord3_root z, ← label3_cast z [] (by decide : 1 ≤ 2), ZMod.natCast_eq_zero_iff]
  exact Nat.dvd_of_mod_eq_zero hz

theorem treeObs3 (z : ℤ_[3]) (p : List ℕ → ℝ) :
    treeObs (legal3 z) p = fun w : List ℕ =>
      if res3 w.length z = offset w.length w then p w * (3 : ℝ)^w.length else 0 := by
  funext w
  simp [treeObs, legal3, mul_comm]

theorem summable_treeObs3 (p : List ℕ → ℝ) (hp : Summable p) :
    ∀ᵐ z ∂m3, Summable (treeObs (legal3 z) p) := by
  simp_rw [treeObs3]
  exact density_summable p hp

theorem density_treeObs3 (p : List ℕ → ℝ) (z : ℤ_[3]) :
    density p z = ∑' w, treeObs (legal3 z) p w := by
  rw [treeObs3]
  rfl

end
end RL
