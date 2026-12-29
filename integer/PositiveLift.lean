import IntegerRoots

/-!
Terra Mathematica. Lifting a positive power of two one ternary digit
at a time using the power-of-four identity of the ratio-limit project.
-/
namespace PositiveBlock

private theorem shift_once (k u : ℕ) (hu : u ≡ 1 [MOD 3]) :
    4^(3^k)*u ≡ u + 3^(k+1) [MOD 3^(k+1)*3] := by
  obtain ⟨q,hq⟩ := RL.four_pow_three k
  have hh : (1+3*q)*u ≡ 1 [MOD 3] := by
    have hc : 1 + 3*q ≡ 1 [MOD 3] := by unfold Nat.ModEq; omega
    simpa using hc.mul hu
  rw [hq, add_mul, one_mul, mul_assoc]
  simpa only [mul_one] using (hh.mul_left' (3^(k+1))).add_left u

private theorem shift (k x e : ℕ) (hx : 2^(e+1)*x ≡ 1 [MOD 3]) (i : ℕ) :
    ∃ a : ℕ, 2^(a+1)*x ≡ 2^(e+1)*x + 3^(k+1)*i [MOD 3^(k+1)*3] := by
  induction i with
  | zero => exact ⟨e,by simp [Nat.ModEq]⟩
  | succ i ih =>
    obtain ⟨a,ha⟩ := ih
    have hd : 3 ∣ 3^(k+1) := by
      exact pow_dvd_pow 3 (by omega : 1 ≤ k+1)
    have hm : 2^(a+1)*x ≡ 1 [MOD 3] := by
      have h := Nat.ModEq.of_dvd (dvd_mul_of_dvd_left hd 3) ha
      have h0 : 3^(k+1)*i ≡ 0 [MOD 3] := by
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd i)
      simpa using h.trans (hx.add h0)
    refine ⟨2*3^k+a,?_⟩
    rw [add_assoc, pow_add 2 (2*3^k), pow_mul 2 2, show 2^2 = (4:ℕ) by decide, mul_assoc (4^(3^k)),
      Nat.mul_succ (3^(k+1)) i, ← add_assoc]
    exact (shift_once k _ hm).trans (ha.add_right _)

private theorem next_digit {u v d : ℕ} (h : u ≡ v [MOD d]) :
    ∃ i : ℕ, u + d*i ≡ v [MOD d*3] := by
  let i := v/d + 2*(u/d)
  have he : u/d + i ≡ v/d [MOD 3] := by
    unfold Nat.ModEq i
    omega
  have hh := (he.mul_left' d).add_left (u%d)
  refine ⟨i,?_⟩
  unfold Nat.ModEq at h
  rw [mul_add, ← add_assoc, Nat.mod_add_div, h, Nat.mod_add_div] at hh
  exact hh

theorem reach (x y m : ℕ) (hx : x % 3 ≠ 0) :
    ∃ e : ℕ, 2^(e+1)*x ≡ 3*y+1 [MOD 3^(m+1)] := by
  induction m with
  | zero =>
    by_cases h : x%3 = 1
    · exact ⟨1,by norm_num [Nat.ModEq]; omega⟩
    · exact ⟨0,by norm_num [Nat.ModEq]; omega⟩
  | succ m ih =>
    obtain ⟨e,he⟩ := ih
    have hd : 3 ∣ 3^(m+1) := pow_dvd_pow 3 (by omega : 1 ≤ m+1)
    have hu : 2^(e+1)*x ≡ 1 [MOD 3] :=
      (Nat.ModEq.of_dvd hd he).trans (by unfold Nat.ModEq; omega)
    obtain ⟨i,hi⟩ := next_digit he
    obtain ⟨a,ha⟩ := shift m x e hu i
    refine ⟨a,?_⟩
    rw [pow_succ 3 (m+1)]
    exact ha.trans hi

end PositiveBlock
