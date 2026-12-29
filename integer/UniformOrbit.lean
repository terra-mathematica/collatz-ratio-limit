import GapConclusion

/-!
For a cap at height one, no return fits. More generally the same
estimate applies whenever each source label appears at most once.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Mix
open scoped Classical
noncomputable section

def Single (n : ℕ) (y : ℝ) : Prop :=
  ∀ x : ℕ, ∀ u ∈ bag n y x, ∀ w ∈ bag n y x, u = w

theorem return_lt {n t : ℕ} (ht : 0 < t) (h : T^[t] n = n) :
    G n t < 1 := by
  have he := decode_affine n t
  rw [h] at he
  have hh : 3^(decode n t).length < (2:ℕ)^t := by
    cases hw : decode n t with
    | nil =>
      simp only [List.length_nil,pow_zero]
      exact one_lt_pow₀ (by decide) ht.ne'
    | cons e v =>
      rw [hw] at he
      apply Nat.lt_of_mul_lt_mul_right (a:=n)
      rw [he]
      apply Nat.lt_add_of_pos_right
      rw [numerator]
      positivity
  rw [G,← decode_length,div_lt_iff₀ (by positivity),one_mul]
  exact_mod_cast hh

theorem once {n x i j : ℕ} (hi : T^[i] x = n) (hj : T^[j] x = n)
    (hc : within x j 1) : j ≤ i := by
  by_contra! h
  have he : T^[j-i] n = n := by
    rw [← hi,← Function.iterate_add_apply,Nat.sub_add_cancel h.le,hj,hi]
  have hg := mul_lt_of_lt_one_right (G_pos x i) (return_lt (by omega) he)
  have he' : G x j = G x i*G n (j-i) := by
    rw [← hi,← G_add,Nat.add_sub_of_le h.le]
  have hu := hc i h.le
  rw [one_mul,he'] at hu
  exact (not_lt_of_ge hu) hg

theorem single_one {n : ℕ} : Single n 1 := by
  intro x u hu w hw
  have ht (w) (h : w ∈ bag n 1 x) : legal3 n w ∧ value n w = x ∧
      T^[total w] x = n ∧ within x (total w) 1 := by
    obtain ⟨hb,hx⟩ := mem_filter.mp h
    have hl := ((mem_words zero_lt_one le_rfl).mp hb).1
    refine ⟨hl,hx,?_⟩
    rw [← hx]
    exact ⟨(reaches hl).1,word_within zero_lt_one le_rfl hb⟩
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht u hu
  obtain ⟨h₅,h₆,h₇,h₈⟩ := ht w hw
  exact word_unique h₁ h₅ (h₂.trans h₆.symm)
    (le_antisymm (once h₇ h₃ h₄) (once h₃ h₇ h₈))

theorem single_off_cycle {n : ℕ} (h : ∀ t : ℕ, 0 < t → T^[t] n ≠ n)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) : Single n y := by
  intro x u h₁ w h₂
  have ht (w) (hw : w ∈ bag n y x) : legal3 n w ∧ value n w = x ∧ T^[total w] x = n := by
    obtain ⟨hb,hx⟩ := mem_filter.mp hw
    have hl := ((mem_words hy hu).mp hb).1
    exact ⟨hl,hx,by rw [← hx]; exact (reaches hl).1⟩
  have hh {i j : ℕ} (hi : T^[i] x = n) (hj : T^[j] x = n) : j ≤ i := by
    by_contra! hf
    apply h (j-i) (by omega)
    rw [← hi,← Function.iterate_add_apply,Nat.sub_add_cancel hf.le,hj,hi]
  obtain ⟨ha,hb,hc⟩ := ht u h₁
  obtain ⟨hd,he,hf⟩ := ht w h₂
  exact word_unique ha hd (hb.trans he.symm) (le_antisymm (hh hf hc) (hh hc hf))

theorem factor_le (x t : ℕ) : factor x t ≤ 1 := by
  induction t generalizing x with
  | zero => rw [factor]
  | succ t ih =>
    rw [factor]
    refine (mul_le_of_le_one_right (discount_nonneg _) (ih _)).trans ?_
    unfold discount
    split
    · rw [div_le_iff₀ (by positivity),one_mul]
      linarith
    exact le_rfl

theorem charge_single {n : ℕ} {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hs : Single n y)
    {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1) (x : ℕ) :
    (x:ℝ) * |charge n y e x| ≤ n := by
  unfold charge
  by_cases h : (bag n y x).Nonempty
  · obtain ⟨w,hw⟩ := h
    rw [Finset.sum_eq_single_of_mem w hw
      (fun v hv hne => False.elim (hne (hs x v hv w hw)))]
    obtain ⟨ha,hb⟩ := mem_filter.mp hw
    have hl := ((mem_words hy hu).mp ha).1
    rw [abs_mul,abs_of_nonneg (gain_nonneg _),← mul_assoc,← hb,(reaches hl).2]
    exact (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) (factor_nonneg _ _))
      (he _)).trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (factor_le _ _))
  rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,abs_zero,mul_zero]
  exact Nat.cast_nonneg _

end
end IntegerRoots.Gap.Uniform
