import FloorMeasure

/-! A weighted residue bound for a finite set of selected inverse prefixes.
Adapted from the fixed-total argument of El Jaouhari, see fourier_wren,
rStation Collatz paper 10 v3, Appendix A, Lemmas A.2 and A.3. -/
namespace IntegerRoots.Gap.Floor
open RL Cuts Finset
open scoped Classical
noncomputable section

private theorem residue_count {S : Finset (List ℕ)} {A d N B : ℕ}
    (hs : ∀ w ∈ S, w.length = d ∧ total w = A)
    (hb : ∀ w ∈ S, numerator w ≤ B)
    (hz : ∀ u ∈ S, ∀ w ∈ S, numerator u ≡ numerator w [MOD N]) :
    S.card*N ≤ B + N := by
  have hc : S.card ≤ (Finset.range (B/N+1)).card := by
    apply Finset.card_le_card_of_injOn (fun i => numerator i/N)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hb i hi)))
    · intro i hi k hk he
      apply Cuts.spacing ((hs i hi).1.trans (hs k hk).1.symm)
        ((hs i hi).2.trans (hs k hk).2.symm)
      have eq : numerator i % N = numerator k % N := hz i hi k hk
      change numerator i/N = numerator k/N at he
      rw [← Nat.div_add_mod (numerator i) N,he,eq,Nat.div_add_mod]
  rw [card_range] at hc
  refine le_trans (Nat.mul_le_mul_right N hc) ?_
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

def admiss (q x A y : ℕ) (w : List ℕ) : Prop :=
  total w = A ∧ legal3 x w ∧ value x w % 3^q = y

theorem fiber_bound {d q : ℕ} {S : Finset (List ℕ)} {C : ℝ} (hc : 0 ≤ C)
    (hs : ∀ w ∈ S, w.length = d)
    (hb : ∀ w ∈ S, (numerator w:ℝ) ≤ C * 2^total w ∧
       (3:ℝ)^(d+q) ≤ 2^total w)
    (x A y : ℕ) :
    (∑ w ∈ S with admiss q x A y w, gain w) * (3:ℝ)^q ≤ C+1 := by
  let R := S.filter (admiss q x A y)
  let N := 3^(d+q)
  have he (w) (h : w ∈ R) : w ∈ S ∧ total w = A ∧ legal3 x w ∧ value x w % 3^q = y :=
    mem_filter.mp h
  have hz (w) (h : w ∈ R) :
      2^A * x ≡ numerator w + 3^d*y [MOD N] := by
    obtain ⟨hw,ha,hl,hy⟩ := he w h
    rw [← ha, ← hy]
    exact (legal_mul (hs w hw) hl).mp (Nat.mod_modEq _ _).symm
  have hzz : ∀ u ∈ R, ∀ w ∈ R, numerator u ≡ numerator w [MOD N] := by
    intro u hu w hw
    exact Nat.ModEq.add_right_cancel' _ ((hz u hu).symm.trans (hz w hw))
  change (∑ w ∈ R, gain w) * _ ≤ _
  rcases R.eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h,sum_empty,zero_mul]; positivity
  obtain ⟨v,hv,hmax⟩ := R.exists_max_image numerator ⟨w,hw⟩
  have hs' (z) (hh : z ∈ R) : z.length = d ∧ total z = A :=
    ⟨hs z (he z hh).1,(he z hh).2.1⟩
  have hcard := residue_count hs' hmax hzz
  have hreal : (R.card:ℝ) * 3^(d+q) ≤ (numerator v:ℝ) + 3^(d+q) := by
    unfold N at hcard
    exact_mod_cast hcard
  obtain ⟨hl,hr⟩ := hb v (he v hv).1
  rw [(hs' v hv).2] at hl hr
  have hg (z) (hh : z ∈ R) : gain z = (3:ℝ)^d * (1/2)^A := by
    rw [gain,weight,(hs' z hh).1,(hs' z hh).2]
  rw [Finset.sum_congr rfl hg,Finset.sum_const,nsmul_eq_mul,one_div,inv_pow]
  calc
    _ = (R.card:ℝ) * 3^(d+q) / 2^A := by rw [pow_add]; ring
    _ ≤ _ := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^A)).mpr
      (hreal.trans (by linarith))

theorem act_bound {d q L : ℕ} {S : Finset (List ℕ)} {C : ℝ}
    (hc : 0 ≤ C) (hs : ∀ w ∈ S, w.length = d)
    (hl : ∀ w ∈ S, total w ≤ L)
    (hb : ∀ w ∈ S, (numerator w:ℝ) ≤ C * 2^total w ∧
       (3:ℝ)^(d+q) ≤ 2^total w)
    {f g : ℕ → ℝ} (hf : Period q f) (hg : Period q g)
    {E : ℝ} (he : ∑ y ∈ range (3^q), |f y-g y| ≤ (3:ℝ)^q*E)
    (x : ℕ) : |act S f x - act S g x| ≤ ((L:ℝ)+1)*(C+1)*E := by
  let H := fun y => |f y-g y|
  have hp (w : List ℕ) : 0 ≤ gain w := gain_nonneg _
  have hx : |act S f x - act S g x| ≤ act S H x := by
    unfold act
    rw [← sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro w _
    by_cases h : legal3 x w
    · simp [h,← mul_sub,abs_mul,abs_of_nonneg (hp w),H]
    simp [h]
  let R := fun A y => S.filter (admiss q x A y)
  have hv : act S H x =
      ∑ A ∈ range (L+1), ∑ y ∈ range (3^q), (∑ w ∈ R A y, gain w) * H y := by
    simp only [R,sum_filter,Finset.sum_mul]
    conv_rhs =>
      arg 2
      ext A
      rw [Finset.sum_comm]
    rw [Finset.sum_comm (s:=range (L+1))]
    apply Finset.sum_congr rfl
    intro w hw
    have hu := mem_range.mpr (Nat.lt_succ_of_le (hl w hw))
    have hz : value x w % 3^q ∈ range (3^q) := mem_range.mpr (Nat.mod_lt _ (by positivity))
    have hper : H (value x w % 3^q) = H (value x w) := by
      unfold H
      rw [hf _ _ (Nat.mod_modEq _ _),hg _ _ (Nat.mod_modEq _ _)]
    by_cases h : legal3 x w
    · simp only [admiss,h,true_and,ite_mul,zero_mul,ite_and]
      rw [Finset.sum_eq_single_of_mem (total w) hu]
      · simp [Finset.sum_ite_eq,hz,hper]
      · intro A _ ha
        simp [Ne.symm ha]
    simp [admiss,h]
  rw [hv] at hx
  refine hx.trans ?_
  rw [mul_assoc, ← Nat.cast_one (R:=ℝ), ← Nat.cast_add,← Finset.card_range (L+1),
     ← nsmul_eq_mul,← Finset.sum_const,Finset.card_range,Nat.cast_one]
  apply Finset.sum_le_sum
  intro A _
  have hY (y : ℕ) : (∑ w ∈ R A y, gain w) ≤ (C+1)/(3:ℝ)^q :=
    (le_div_iff₀ (by positivity)).mpr (fiber_bound hc hs hb x A y)
  calc
    _ ≤ ∑ y ∈ range (3^q), ((C+1)/(3:ℝ)^q)*H y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hY y) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact le_trans (mul_le_mul_of_nonneg_left he (by positivity)) (by
        rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)])

end
end IntegerRoots.Gap.Floor
