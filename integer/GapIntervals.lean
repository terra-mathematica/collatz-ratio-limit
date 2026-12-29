import GapPeriod

/-!
Interval estimate for the actual shortcut map. The discrepancy at fixed
r and d is bounded by the joint histogram errors at p+d gaps for
3p ≥ r, a binomial lower tail, and a boundary term at most 5·2^r·3^d.
-/

namespace IntegerRoots.Gap.Mix
open Finset
open scoped Classical
noncomputable section

theorem totalBudget_le_one (r d : ℕ) : totalBudget r d ≤ 1 := by
  have he := binom_moment r 1
  norm_num at he
  rw [← he]
  exact Finset.sum_le_sum fun _ _ => min_le_left _ _

private theorem grid (F : ℕ → ℝ) (L A B : ℕ) :
    (∑ i ∈ range (L*B), F (L*A+i)) =
    ∑ x ∈ range L, ∑ j ∈ range B, F (x+L*(A+j)) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    apply congrArg (_+·)
    apply Finset.sum_congr rfl
    intro x _
    ring_nf

private theorem shift_amount {x r d : ℕ} (hx : x < period r d) (A B : ℕ)
    (f : ℕ → ℕ → ℝ) (hf : ∀ p y, |f p y| ≤ 1) :
    |(∑ j ∈ range B, f (oddCount x r) (T^[r] (x+period r d*(A+j)))) -
      (∑ j ∈ range B, f (oddCount x r) (imageTest r d (A+j) x))| ≤ 2 := by
  let L := 3^(oddCount x r+d)
  let y := T^[r] x
  have hh (j : ℕ) : T^[r] (x+period r d*(A+j)) = y + L*(A+j) :=
    (period_progression x r d (A+j)).2
  by_cases h : y < L
  · have he (j : ℕ) : y + L*(A+j) = imageTest r d (A+j) x := by
      change y + L*(A+j) = y%L+L*(A+j)
      rw [Nat.mod_eq_of_lt h]
    simp_rw [hh,he,sub_self,abs_zero]
    norm_num
  have hu : y < 2*L := image_lt_twice hx
  have hm : y%L = y-L := by
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt (by omega)]
  have he (j : ℕ) : y + L*(A+j) = imageTest r d (A+(j+1)) x := by
    change y+L*(A+j) = y%L+L*(A+(j+1))
    rw [hm,← Nat.add_assoc A j 1,Nat.mul_succ]
    omega
  simp_rw [hh,he]
  rw [← Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun j => f (oddCount x r) (imageTest r d (A+j) x))]
  exact (abs_sub _ _).trans ((add_le_add (hf _ _) (hf _ _)).trans (by norm_num))

def marked (r d : ℕ) (b : Trit d → ℝ) (f : ℕ → ℕ → ℝ) (x : ℕ) :=
  b x * f (oddCount x r) (T^[r] x)

theorem marked_bound {r d : ℕ} {b : Trit d → ℝ}
    (hu : ∀ a, |b a| ≤ 1) {f : ℕ → ℕ → ℝ}
    (hf : ∀ p y, |f p y| ≤ 1) (x : ℕ) : |marked r d b f x| ≤ 1 := by
  rw [marked,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hu _)).trans (hf _ _)

theorem marked_step (x r d j : ℕ) (b : Trit d → ℝ) (f : ℕ → ℕ → ℝ) :
    marked r d b f (x+period r d*j) =
      b x * f (oddCount x r) (T^[r] (x+period r d*j)) := by
  have he : ((x+period r d*j:ℕ) : Trit d) = x := by
    have hu : ((period r d:ℕ) : Trit d) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_mul_left _ _)
    rw [Nat.cast_add,Nat.cast_mul,hu,zero_mul,add_zero]
  rw [marked,he,← decode_length,(period_progression x r d j).1,decode_length]

theorem aligned (r d A B : ℕ) {b : Trit d → ℝ} (hb : ∑ a, b a = 0)
    (hu : ∀ a, |b a| ≤ 1) {f : ℕ → ℕ → ℝ} (hf : ∀ p y, |f p y| ≤ 1) :
    |∑ i ∈ range (period r d * B), marked r d b f (period r d * A+i)| ≤
      ((period r d * B:ℕ) : ℝ) * totalBudget r d + 2 * period r d := by
  let F (x j : ℕ) := b x * f (oddCount x r) (imageTest r d (A+j) x)
  let U := ∑ x ∈ range (period r d), ∑ j ∈ range B, F x j
  have hv : |U| ≤ ((period r d * B:ℕ) : ℝ) * totalBudget r d := by
    unfold U
    rw [Finset.sum_comm]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun j _ => full_period r d (A+j) hb hu hf)).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_mul]
    exact le_of_eq (by ring)
  rw [grid]
  have hw : |(∑ x ∈ range (period r d), ∑ j ∈ range B,
      marked r d b f (x+period r d*(A+j))) - U| ≤ 2 * period r d := by
    unfold U
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have he (x) (hx : x ∈ range (period r d)) :
        |(∑ j ∈ range B, marked r d b f (x+period r d*(A+j))) -
          ∑ j ∈ range B, F x j| ≤ 2 := by
      unfold F
      simp_rw [marked_step]
      rw [← Finset.mul_sum,← Finset.mul_sum,← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hu _)).trans
        (shift_amount (mem_range.mp hx) A B f hf)
    refine (Finset.sum_le_sum he).trans ?_
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_comm]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hw).1,(abs_le.mp hv).1],
    by linarith [(abs_le.mp hw).2,(abs_le.mp hv).2]⟩

private def segment (F : ℕ → ℝ) (X N : ℕ) := ∑ i ∈ range N, F (X+i)

private theorem segment_add (F : ℕ → ℝ) (X N M : ℕ) :
    segment F X (N+M) = segment F X N + segment F (X+N) M := by
  simp only [segment,Finset.sum_range_add,Nat.add_assoc]

private theorem segment_le {F : ℕ → ℝ} (hf : ∀ x, |F x| ≤ 1) (X N : ℕ) :
    |segment F X N| ≤ N := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => hf (X+i))).trans ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]

theorem interval_budget (r d X N : ℕ) {b : Trit d → ℝ} (hb : ∑ a, b a = 0)
    (hu : ∀ a, |b a| ≤ 1) {f : ℕ → ℕ → ℝ} (hf : ∀ p y, |f p y| ≤ 1) :
    |∑ i ∈ range N, marked r d b f (X+i)| ≤
      (N:ℝ) * totalBudget r d + 5 * period r d := by
  let L := period r d
  let A := X/L
  let u := X%L
  let B := (u+N)/L
  let v := (u+N)%L
  let F := marked r d b f
  have ha : L*A + u = X := Nat.div_add_mod X L
  have hc : L*B + v = u+N := Nat.div_add_mod (u+N) L
  have hp := period_pos r d
  have hu' : u ≤ L := (Nat.mod_lt X hp).le
  have hv : v ≤ L := (Nat.mod_lt (u+N) hp).le
  have hw : segment F (L*A) u + segment F X N =
      segment F (L*A) (L*B) + segment F (L*A+L*B) v := by
    have hh := congrArg (segment F (L*A)) hc
    rw [segment_add,segment_add,ha] at hh
    exact hh.symm
  have h₁ : |segment F (L*A) u| ≤ (L:ℝ) :=
    (segment_le (marked_bound hu hf) _ _).trans (by exact_mod_cast hu')
  have h₂ : |segment F (L*A+L*B) v| ≤ (L:ℝ) :=
    (segment_le (marked_bound hu hf) _ _).trans (by exact_mod_cast hv)
  have h₃ : |segment F (L*A) (L*B)| ≤ (N:ℝ) * totalBudget r d + 3*(L:ℝ) := by
    refine (aligned r d A B hb hu hf).trans ?_
    have hl : ((L*B:ℕ) : ℝ) ≤ (L:ℝ)+N := by
      exact_mod_cast (show L*B ≤ L+N by omega)
    have ht := mul_le_mul_of_nonneg_right hl (totalBudget_nonneg r d)
    have hh := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) L) (totalBudget_le_one r d)
    change ((L*B:ℕ) : ℝ) * totalBudget r d + 2*(L:ℝ) ≤ _
    linarith
  change |segment F X N| ≤ (N:ℝ) * totalBudget r d + 5*(L:ℝ)
  obtain ⟨hl,hr⟩ := abs_le.mp h₁
  obtain ⟨hl',hr'⟩ := abs_le.mp h₂
  obtain ⟨hl'',hr''⟩ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform interval transfer for the marked integer dynamics.
The only remaining cost terms are explicit joint histogram errors. -/
theorem interval_transfer (r d X N : ℕ) {b : Trit d → ℝ} (hb : ∑ a, b a = 0)
    (hu : ∀ a, |b a| ≤ 1) {f : ℕ → ℕ → ℝ} (hf : ∀ p y, |f p y| ≤ 1) :
    |∑ i ∈ range N, b (X+i:ℕ) * f (oddCount (X+i) r) (T^[r] (X+i))| ≤
      (N:ℝ) * ((39/40:ℝ)^r +
        ∑ p ∈ range (r+1) with r ≤ 3*p, 3^d *
        cost (increment (p+d)) (lift p d) (p+d) (r+1+d)) +
      5 * (2:ℝ)^r * 3^d := by
  refine (interval_budget r d X N hb hu hf).trans (add_le_add
    (mul_le_mul_of_nonneg_left (totalBudget_bound r d) (Nat.cast_nonneg _)) ?_)
  unfold period
  push_cast
  exact le_of_eq (by ring)

end
end IntegerRoots.Gap.Mix
