import GapTight

/-!
Ordinary labels, deterministic forward reconstruction, and a potential
for the discounted number of visits to a prescribed integer target.
The estimates also hold when the target is on a cycle.
-/

namespace IntegerRoots.Gap
open RL Cuts Filter
open scoped Topology Classical
noncomputable section

def value (n : ℕ) : List ℕ → ℕ
  | [] => n
  | e::w => (2^(e+1)*value n w)/3

theorem coord_value {n : ℕ} {w : List ℕ} (hl : legal3 n w) :
    coord3 n w = value n w := by
  induction w with
  | nil => exact coord3_root _
  | cons e w ih =>
    obtain ⟨b,hb,hr⟩ := next_nat (ih ((labels3 _).tail _ _ hl)) hl
    have hu : b = (2^(e+1)*value n w)/3 := by omega
    rw [hb,hu,value]

theorem value_step {n : ℕ} {w : List ℕ} {e : ℕ} (hl : legal3 n (e::w)) :
    3*value n (e::w)+1 = 2^(e+1)*value n w := by
  obtain ⟨b,_,hr⟩ := next_nat (coord_value ((labels3 _).tail _ _ hl)) hl
  rw [value]; omega

theorem value_odd {n : ℕ} {w : List ℕ} {e : ℕ} (hl : legal3 n (e::w)) :
    value n (e::w) % 2 = 1 := by
  have he := value_step hl
  rw [pow_succ', mul_assoc] at he
  omega

theorem value_pos {n : ℕ} (hn : 0 < n) {w : List ℕ} (hl : legal3 n w) :
    0 < value n w := by
  cases w with
  | nil => exact hn
  | cons e w => have h := value_odd hl; omega

theorem label_value {n : ℕ} {w : List ℕ} (hl : legal3 n w) :
    label3 n w = value n w % 9 := digits (coord_value hl)

private theorem compare_head {n e f : ℕ} {u w : List ℕ} (ht : total (e::u) = total (f::w))
    (h : 2^(e+1) * value n u = 2^(f+1) * value n w) (hl : legal3 n w) : e ≤ f := by
  by_contra hn
  have hu : w ≠ [] := by
    intro he
    subst w
    simp only [total] at ht
    omega
  have ho : value n w % 2 = 1 := by
    cases w with
    | nil => contradiction
    | cons j v => exact value_odd hl
  have hx : value n w = 2 * (2^(e-f-1)*value n u) := by
    apply Nat.mul_left_cancel (show 0 < (2:ℕ)^(f+1) by positivity)
    rw [← h, ← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add,
      show f+1+1+(e-f-1)=e+1 by omega]
  omega

/-- At fixed source and total time there is at most one legal gap word. -/
theorem word_unique {n : ℕ} {u w : List ℕ} (hu : legal3 n u) (hw : legal3 n w)
    (hv : value n u = value n w) (ht : total u = total w) : u = w := by
  induction u generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons f w => simp only [total] at ht; omega
  | cons e u ih =>
    cases w with
    | nil => simp only [total] at ht; omega
    | cons f w =>
      have h : 2^(e+1)*value n u = 2^(f+1)*value n w := by
        rw [← value_step hu,← value_step hw,hv]
      have hp := (labels3 _).tail _ _ hu
      have hq := (labels3 _).tail _ _ hw
      have hef := le_antisymm (compare_head ht h hq) (compare_head ht.symm h.symm hp)
      subst f
      have hb := Nat.mul_left_cancel (show 0 < (2:ℕ)^(e+1) by positivity) h
      simp only [total] at ht
      rw [ih hp hq hb (by omega)]

def T (x : ℕ) := if x % 2 = 1 then (3*x+1)/2 else x/2

def discount (x : ℕ) : ℝ :=
  if x % 2 = 1 then 3*(x:ℝ)/(3*(x:ℝ)+1) else 1

def factor (x : ℕ) : ℕ → ℝ
  | 0 => 1
  | t+1 => discount x * factor (T x) t

theorem discount_nonneg (x : ℕ) : 0 ≤ discount x := by
  unfold discount; split <;> positivity

theorem factor_nonneg (x t : ℕ) : 0 ≤ factor x t := by
  induction t generalizing x with
  | zero => simp [factor]
  | succ t ih => rw [factor]; exact mul_nonneg (discount_nonneg _) (ih _)

theorem even_run (e a t : ℕ) :
    T^[e+t] (2^e*a) = T^[t] a ∧ factor (2^e*a) (e+t) = factor a t := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',mul_assoc, Nat.succ_add, Function.iterate_succ_apply, factor]
    rw [show T (2*(2^e*a)) = 2^e*a by simp [T],
      show discount (2*(2^e*a)) = 1 by simp [discount],one_mul]
    exact ih

theorem reaches {n : ℕ} {w : List ℕ} (hl : legal3 n w) :
    T^[total w] (value n w) = n ∧
    (value n w:ℝ) * gain w = n * factor (value n w) (total w) := by
  induction w with
  | nil => simp [total,value,gain,weight,factor]
  | cons e w ih =>
    obtain ⟨hp,hq⟩ := ih ((labels3 _).tail _ _ hl)
    have ho := value_odd hl
    have hr := value_step hl
    have hh : T (value n (e::w)) = 2^e * value n w := by
      rw [T,ite_eq_left ho,hr,pow_succ',mul_assoc,Nat.mul_div_cancel_left _ (by decide)]
    obtain ⟨ha,hb⟩ := even_run e (value n w) (total w)
    rw [total,show total w+(e+1)=e+total w+1 by omega,Function.iterate_succ_apply,
      factor,hh,ha,hb]
    refine ⟨hp,?_⟩
    rw [discount,ite_eq_left ho,gain_cons, ← mul_assoc (n:ℝ), mul_right_comm (n:ℝ), ← hq]
    have ht : 3*(value n (e::w):ℝ)+1 = 2^(e+1)*(value n w:ℝ) := by exact_mod_cast hr
    have hu : 0 < (value n w:ℝ) := by
      by_contra! h
      have hz := le_antisymm h (Nat.cast_nonneg _)
      rw [hz,mul_zero] at ht; linarith [Nat.cast_nonneg (α:=ℝ) (value n (e::w))]
    rw [ht,prob,div_pow,one_pow]
    field_simp


/-- Discounted potential for visits to n. It pays one unit on each
hit, including the initial date. -/
def potential (n x : ℕ) : ℝ := 3*(n:ℝ) + if n ≤ x then 1 else 0

def earned (n x t : ℕ) : ℝ := if T^[t] x = n then factor x t else 0

theorem potential_step {n : ℕ} (hn : 0 < n) (x : ℕ) :
    (if x = n then (1:ℝ) else 0) + discount x * potential n (T x) ≤ potential n x := by
  by_cases ho : x%2=1
  · have hh : potential n (T x) ≤ 3*(n:ℝ)+1 := by
      unfold potential; split <;> linarith
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hh (discount_nonneg x))) ?_
    rw [discount,ite_eq_left ho,potential]
    by_cases he : x = n
    · subst x
      rw [ite_eq_left rfl,ite_eq_left le_rfl,div_mul_cancel₀ _ (by positivity)]
      linarith
    rw [ite_eq_right he]
    split
    · field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) n]
    rename_i hl
    have hu : (x:ℝ) < n := by exact_mod_cast lt_of_not_ge hl
    field_simp; linarith
  rw [discount,ite_eq_right ho,one_mul,potential,potential,T,ite_eq_right ho]
  split_ifs <;> first | linarith | omega

theorem earned_nonneg (n x t : ℕ) : 0 ≤ earned n x t := by
  unfold earned; split
  · exact factor_nonneg _ _
  exact le_rfl

theorem visit_bound {n : ℕ} (hn : 0 < n) (x N : ℕ) :
    ∑ t ∈ Finset.range N, earned n x t ≤ potential n x := by
  induction N generalizing x with
  | zero => simp [potential]; split <;> positivity
  | succ N ih =>
    have he (t : ℕ) : earned n x (t+1) = discount x * earned n (T x) t := by
      rw [earned,earned,Function.iterate_succ_apply,factor]
      split <;> simp
    rw [Finset.sum_range_succ']
    simp_rw [he]
    rw [← Finset.mul_sum,add_comm]
    have h0 : earned n x 0 = if x = n then (1:ℝ) else 0 := by simp [earned,factor]; rfl
    rw [h0]
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih _) (discount_nonneg _))).trans
      (potential_step hn x)

theorem visit_summable {n : ℕ} (hn : 0 < n) (x : ℕ) : Summable (earned n x) :=
  summable_of_sum_range_le (earned_nonneg _ _) (visit_bound hn x)

theorem visit_total {n : ℕ} (hn : 0 < n) (x : ℕ) :
    ∑' t, earned n x t ≤ 3*(n:ℝ)+1 := by
  refine le_trans (le_of_tendsto (visit_summable hn x).hasSum.tendsto_sum_nat
    (Eventually.of_forall (visit_bound hn x))) ?_
  unfold potential; split <;> linarith

end
end IntegerRoots.Gap

