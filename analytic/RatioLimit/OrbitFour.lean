import RatioLimit.Haar

/-!
The power 4^(3^k) translates each unit by one of the two nonzero
multiples of 3^(k+1) modulo 3^(k+2). Thus invariance under multiplication
by four forces equal masses on the three children of each unit cylinder.
-/

namespace RL
open Finset
noncomputable section

theorem four_pow_three (k : ℕ) :
    ∃ q : ℕ, 4^(3^k) = 1 + 3^(k+1)*(1+3*q) := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨q + 3^k*(1+3*q)^2 + (3^k)^2*(1+3*q)^3, ?_⟩
    rw [pow_succ 3 k, pow_mul, hq, pow_succ 3 (k+1), pow_succ 3 k]
    ring

private theorem four_iter {N : ℕ} (g : ZMod N → ℝ) (hg : ∀ x, g (4*x) = g x)
    (n : ℕ) (x : ZMod N) : g (4^n*x) = g x := by
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih => rw [pow_succ', mul_assoc, hg, ih]

theorem four_orbit (k : ℕ) (g : ZMod (3^(k+2)) → ℝ) (hg : ∀ x, g (4*x) = g x)
    (h0 : ∀ x, (x.cast : ZMod (3^1)) = 0 → g x = 0) (x : ZMod (3^(k+2))) :
    g (x - (↑(3^(k+1) : ℕ) : ZMod (3^(k+2)))) = g x := by
  let d : ZMod (3^(k+2)) := ↑(3^(k+1) : ℕ)
  have hz : d * 3 = 0 := by
    change d * ((↑(3:ℕ)) : ZMod (3^(k+2))) = 0
    unfold d
    rw [← Nat.cast_mul, ← pow_succ, ZMod.natCast_self]
  have hsq : d*d = 0 := by
    have e : d = (3:ZMod (3^(k+2))) * 3^k := by
      unfold d
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ' (3 : ZMod (3^(k+2))) k]
    calc
      _ = d * (3 * 3^k) := congrArg (d * ·) e
      _ = _ := by rw [← mul_assoc, hz, zero_mul]
  have hshift (y : ZMod (3^(k+2))) : g (y+d*y) = g y := by
    obtain ⟨q,hq⟩ := four_pow_three k
    have ht := congrArg (Nat.cast : ℕ → ZMod (3^(k+2))) hq
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at ht
    have he : (4 : ZMod (3^(k+2)))^(3^k) = 1 + d := by
      rw [ht]
      change 1 + d * (1 + 3 * (q:ZMod (3^(k+2)))) = _
      rw [mul_add,mul_one,← mul_assoc,hz,zero_mul,add_zero]
    simpa only [he, add_mul, one_mul] using four_iter g hg (3^k) y
  have hx : d*x = d*(↑(x.val%3) : ZMod (3^(k+2))) := by
    have hu := congrArg (Nat.cast : ℕ → ZMod (3^(k+2))) (Nat.mod_add_div x.val 3)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val] at hu
    calc
      _ = d * (↑(x.val%3) + 3*(↑(x.val/3) : ZMod (3^(k+2)))) := congrArg (d * ·) hu.symm
      _ = _ := by rw [mul_add, ← mul_assoc, hz, zero_mul, add_zero]
  have hr : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
  change g (x-d) = g x
  rcases hr with h | h | h
  · have hx0 : (x.cast : ZMod (3^1)) = 0 := by
      rw [ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero h
    have hd : (d.cast : ZMod (3^1)) = 0 := by
      unfold d
      rw [ZMod.cast_natCast (pow_dvd_pow 3 (by omega : 1 ≤ k+2)), ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow 3 (by omega)
    rw [h0 x hx0, h0 (x-d)]
    rw [ZMod.cast_sub (pow_dvd_pow 3 (by omega : 1 ≤ k+2)), hx0, hd, sub_self]
  · rw [h, Nat.cast_one,mul_one] at hx
    have ha := hshift (x-d)
    rw [mul_sub,hx,hsq,sub_zero,sub_add_cancel] at ha
    exact ha.symm
  · rw [h, Nat.cast_ofNat] at hx
    have ha := hshift x
    have he : x + d*x = x-d := by
      rw [hx]
      linear_combination hz
    rwa [he] at ha

theorem four_flat (k : ℕ) (g : ZMod (3^(k+2)) → ℝ) (h : ZMod (3^(k+1)) → ℝ)
    (hg : ∀ x, g (4*x) = g x)
    (h0 : ∀ x, (x.cast : ZMod (3^1)) = 0 → g x = 0)
    (hr : ∀ y, (∑ x with x.cast = y, g x) = h y) (x : ZMod (3^(k+2))) :
    3 * g x = h x.cast := by
  let d : ZMod (3^(k+2)) := ↑(3^(k+1) : ℕ)
  have hi (i : ℕ) : g (x-i*d) = g x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← sub_sub]
      exact (four_orbit k g hg h0 _).trans ih
  rw [← hr, ← sum_on_fibre (pow_succ' 3 (k+1)).symm]
  change _ = ∑ i : Fin 3, g (x - i.val*d)
  simp only [hi,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]

end
end RL
