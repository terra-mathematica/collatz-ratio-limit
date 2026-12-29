import GapIntervals

/-!
Prescribing the first s parity bits costs a progression of step 3^p
after those bits. The character is extended by zero to the other classes.
The output test can depend on the complete residue modulo 2^s.
-/

namespace IntegerRoots.Gap.Mix
open Finset
open scoped Classical
noncomputable section

theorem lift_inj (p d : ℕ) : Function.Injective (lift p d) := by
  intro a b h
  have he : (((3^p * a.val:ℕ) : Trit (p+d))) = ((3^p * b.val:ℕ):Trit (p+d)) := by
    push_cast
    exact h
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp he
  rw [pow_add] at hh
  have hu := Nat.ModEq.mul_left_cancel' (by positivity) hh
  exact ZMod.val_injective _ (hu.eq_of_lt_of_lt (ZMod.val_lt _) (ZMod.val_lt _))

def extend (p s x y : ℕ) (b : Trit 1 → ℝ) (z : Trit (p+1)) :=
  ∑ a : Trit 1, if z = y + lift p 1 a then b (x+2^s*a) else 0

theorem extend_hit (p s x y : ℕ) (b : Trit 1 → ℝ) (a : Trit 1) :
    extend p s x y b (y+lift p 1 a) = b (x+2^s*a) := by
  simp only [extend,add_right_inj,(lift_inj p 1).eq_iff,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem extend_bound (p s x y : ℕ) {b : Trit 1 → ℝ} (hb : ∀ a, |b a| ≤ 1)
    (z : Trit (p+1)) : |extend p s x y b z| ≤ 1 := by
  by_cases h : ∃ a : Trit 1, z = y+lift p 1 a
  · obtain ⟨a,rfl⟩ := h
    rw [extend_hit]
    exact hb _
  push Not at h
  simp [extend,h]

theorem extend_centered (p s x y : ℕ) {b : Trit 1 → ℝ} (hb : ∑ a, b a = 0) :
    ∑ z, extend p s x y b z = 0 := by
  unfold extend
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hu : (2:ZMod 3)^s ≠ 0 := pow_ne_zero s (by decide)
  refine Eq.trans ?_ hb
  exact Equiv.sum_comp ((Equiv.mulLeft₀ _ hu).trans (Equiv.addLeft (x:ZMod 3))) b

theorem extend_stride (p s x y j : ℕ) (b : Trit 1 → ℝ) :
    extend p s x y b (y+3^p*j:ℕ) = b (x+2^s*j:ℕ) := by
  push_cast
  rw [← lift_cast,extend_hit]

theorem extend_miss (p s x y j : ℕ) (b : Trit 1 → ℝ) {i : ℕ}
    (hi : i < 3^p) (hne : i ≠ 0) :
    extend p s x y b (y+(i+3^p*j):ℕ) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  apply ite_eq_right
  intro he
  have hu :
      ((y+(i+3^p*j):ℕ) : Trit (p+1)) = ((y+3^p*a.val:ℕ):Trit (p+1)) := by
    rw [he]
    push_cast
    rfl
  have hv := (ZMod.natCast_eq_natCast_iff _ _ _).mp hu
  have ht := Nat.ModEq.of_dvd (show 3^p ∣ 3^(p+1) by rw [pow_succ]; exact dvd_mul_right _ _)
    (Nat.ModEq.add_left_cancel (Nat.ModEq.refl y) hv)
  unfold Nat.ModEq at ht
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,Nat.mul_mod_right] at ht
  contradiction

theorem sum_grid (F : ℕ → ℝ) (L N : ℕ) :
    (∑ i ∈ range (L*N), F i) = ∑ x ∈ range L, ∑ j ∈ range N, F (x+L*j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    apply congrArg (_+·)
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_comm]

theorem progression (p s r x y N : ℕ) {b : Trit 1 → ℝ}
    (hb : ∑ a, b a = 0) (hu : ∀ a, |b a| ≤ 1)
    {f : ℕ → ℕ → ℝ} (hf : ∀ i z, |f i z| ≤ 1) :
    |∑ j ∈ range N, b (x+2^s*j:ℕ) *
      f (oddCount (y+3^p*j) r) (T^[r] (y+3^p*j))| ≤
      ((3^p*N:ℕ):ℝ)*totalBudget r (p+1) + 5*period r (p+1) := by
  have hh := interval_budget r (p+1) y (3^p*N) (extend_centered p s x y hb)
    (extend_bound p s x y hu) hf
  rw [sum_grid,Finset.sum_eq_single_of_mem 0 (mem_range.mpr (by positivity))] at hh
  · simp only [Nat.zero_add,marked,extend_stride] at hh
    exact hh
  intro i hi hne
  apply Finset.sum_eq_zero
  intro j _
  rw [marked,extend_miss p s x y j b (mem_range.mp hi) hne,zero_mul]

/-- Conditioning on the full parity prefix before erasing a centered
mark. The test can be chosen independently for every prefix. -/
theorem prefix_erasure (s r X N : ℕ) {b : Trit 1 → ℝ}
    (hb : ∑ a, b a = 0) (hu : ∀ a, |b a| ≤ 1)
    {f : List ℕ → ℕ → ℕ → ℝ} (hf : ∀ w i z, |f w i z| ≤ 1)
    {E : ℝ} (he : ∀ p : ℕ, p ≤ s → 3^p * totalBudget r (p+1) ≤ E) :
    |∑ i ∈ range (2^s*N), b (X+i:ℕ) *
      f (decode (X+i) s) (oddCount (T^[s] (X+i)) r) (T^[s+r] (X+i))| ≤
      (2:ℝ)^s * (N*E + 5*period r (s+1)) := by
  let F (v : ℕ) := b v * f (decode v s) (oddCount (T^[s] v) r) (T^[s+r] v)
  have hh (x : ℕ) :
      |∑ j ∈ range N, F (x+2^s*j)| ≤ N*E + 5*period r (s+1) := by
    let p := oddCount x s
    let y := T^[s] x
    have hu' (j : ℕ) : F (x+2^s*j) =
        b (x+2^s*j:ℕ) * f (decode x s) (oddCount (y+3^p*j) r) (T^[r] (y+3^p*j)) := by
      have ht := period_progression x s 0 j
      simp only [period,pow_zero,mul_one,Nat.add_zero] at ht
      unfold F
      rw [show s+r=r+s by omega,Function.iterate_add_apply,ht.1,ht.2]
    simp_rw [hu']
    refine (progression p s r x y N hb hu (hf _)).trans (add_le_add ?_ ?_)
    · push_cast
      rw [mul_comm ((3:ℝ)^p),mul_assoc]
      exact mul_le_mul_of_nonneg_left (he p (oddCount_le x s)) (Nat.cast_nonneg _)
    · have hp : period r (p+1) ≤ period r (s+1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_right (oddCount_le x s) _))
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hp) (by norm_num)
  change |∑ i ∈ range (2^s*N), F (X+i)| ≤ _
  rw [sum_grid]
  simp_rw [← Nat.add_assoc]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun x _ =>
    hh (X+x))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

end
end IntegerRoots.Gap.Mix
