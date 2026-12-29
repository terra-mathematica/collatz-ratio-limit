import GapProject
import MixHigh

/-!
Joint highest-trit contrast implies a uniform interval estimate for every
polynomial range of moduli and arbitrary tests retaining the two counts.
-/

namespace IntegerRoots.Gap.Mix
open Finset Filter
open scoped Classical Topology
noncomputable section

private theorem scale_high {A B r p d : ℕ} (hr : 60 ≤ r) (ht : r ≤ 3*p)
    (hd : (3:ℝ)^d ≤ (r:ℝ)^B) {C : ℝ} (hc : 0 ≤ C)
    (h : cost (increment (p+d)) (lift p d) (p+d) (r+1+d) ≤
      ((r+1+d:ℕ):ℝ) * (2*d*(C/((p:ℝ)+1)^(A+1+1+B+B+B)))) :
    budget r d p ≤ (6 * C * 3^(A+1+1+B+B+B)) / (r:ℝ)^(A+1) := by
  let M := A+1+1+B+B+B
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 : 0 < (r:ℝ) := by linarith
  have hd' : (d:ℝ) ≤ (r:ℝ)^B :=
    le_trans (by exact_mod_cast (Nat.lt_pow_self (n:=d) (by decide : 1 < 3)).le) hd
  have hL : ((r+1+d:ℕ):ℝ) ≤ 3*(r:ℝ)*(r:ℝ)^B := by
    push_cast
    have hh := one_le_pow₀ (n:=B) hr'
    nlinarith
  have hM : C / ((p:ℝ)+1)^M ≤ C / ((r:ℝ)/3)^M := by
    have hp : (r:ℝ) ≤ 3*(p:ℝ) := by exact_mod_cast ht
    exact div_le_div_of_nonneg_left hc (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) M)
  unfold budget
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  calc
    _ ≤ (r:ℝ)^B * (3*(r:ℝ)*(r:ℝ)^B * (2*(r:ℝ)^B*(C / ((r:ℝ)/3)^M))) := by
      exact mul_le_mul hd (mul_le_mul hL
        (mul_le_mul (mul_le_mul_of_nonneg_left hd' (by norm_num)) hM
          (by positivity) (by positivity)) (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = _ := by
      rw [div_pow]
      unfold M
      simp only [pow_add,pow_one]
      field_simp
      ring

/-- Uniform polynomial error for every polynomial range of moduli. -/
theorem budget_power (A B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∀ d : ℕ,
      (3:ℝ)^d ≤ (r:ℝ)^B → totalBudget r d ≤ K / (r:ℝ)^A := by
  obtain ⟨C,hc,H⟩ := many_power high_power (A+1+1+B+B+B)
  let c := 6 * C * 3^(A+1+1+B+B+B)
  have hc' : 0 ≤ c := by unfold c; positivity
  refine ⟨1+2*c,by positivity,?_⟩
  have he := tendsto_pow_const_mul_const_pow_of_lt_one A
    (by norm_num : (0:ℝ) ≤ 39/40) (by norm_num)
  filter_upwards [eventually_ge_atTop 60,
    he.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr htail
  intro d hd
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  have hr0 : 0 < (r:ℝ) := by linarith
  have ht : (39/40:ℝ)^r ≤ 1 / (r:ℝ)^A := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact htail.le
  rw [add_div]
  refine (totalBudget_bound r d).trans (add_le_add ht ?_)
  have hu (p) (hp : p ∈ (range (r+1)).filter (fun p => r ≤ 3*p)) :
      budget r d p ≤ c / (r:ℝ)^(A+1) := by
    have hm := (mem_filter.mp hp).2
    exact scale_high hr hm hd hc (H p (by omega) d (r+1+d))
  refine (Finset.sum_le_sum hu).trans ?_
  have hcard : ((((range (r+1)).filter (fun p => r ≤ 3*p)).card:ℕ):ℝ) ≤ 2*r := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans (by rw [card_range]; omega :
      (range (r+1)).card ≤ 2*r))
  rw [Finset.sum_const,nsmul_eq_mul,pow_succ]
  refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
  field_simp

theorem interval_power (A B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∀ d : ℕ, (3:ℝ)^d ≤ (r:ℝ)^B →
      ∀ X N : ℕ, ∀ b : Trit d → ℝ, (∑ a, b a = 0) → (∀ a, |b a| ≤ 1) →
      ∀ f : ℕ → ℕ → ℝ, (∀ p y, |f p y| ≤ 1) →
      |∑ i ∈ range N, b (X+i:ℕ) * f (oddCount (X+i) r) (T^[r] (X+i))| ≤
        (N:ℝ)*(K/(r:ℝ)^A) + 5*(2:ℝ)^r*3^d := by
  obtain ⟨K,hk,H⟩ := budget_power A B
  refine ⟨K,hk,?_⟩
  filter_upwards [H] with r hr
  intro d hd X N b hb hu f hf
  refine (interval_budget r d X N hb hu hf).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hr d hd) (by positivity)) ?_)
  unfold period
  push_cast
  exact le_of_eq (by ring)

theorem prefix_power (A B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ r : ℕ in atTop, ∀ s : ℕ, (3:ℝ)^(s+1) ≤ (r:ℝ)^B →
      ∀ X N : ℕ, ∀ b : Trit 1 → ℝ, (∑ a, b a = 0) → (∀ a, |b a| ≤ 1) →
      ∀ f : List ℕ → ℕ → ℕ → ℝ, (∀ w i z, |f w i z| ≤ 1) →
      |∑ i ∈ range (2^s*N), b (X+i:ℕ) *
        f (decode (X+i) s) (oddCount (T^[s] (X+i)) r) (T^[s+r] (X+i))| ≤
        (2:ℝ)^s * (N*(K/(r:ℝ)^A) + 5*period r (s+1)) := by
  obtain ⟨K,hk,H⟩ := budget_power (A+B) B
  refine ⟨K,hk,?_⟩
  filter_upwards [H,eventually_gt_atTop 0] with r hr hpos
  intro s hs X N b hb hu f hf
  apply prefix_erasure _ _ _ _ hb hu hf
  intro p hp
  have h₁ : (3:ℝ)^(p+1) ≤ (r:ℝ)^B :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : p+1 ≤ s+1)).trans hs
  have h₂ : (3:ℝ)^p ≤ (r:ℝ)^B :=
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : p ≤ s+1)).trans hs
  refine (mul_le_mul h₂ (hr _ h₁) (totalBudget_nonneg _ _) (by positivity)).trans_eq ?_
  rw [pow_add]
  field_simp

end
end IntegerRoots.Gap.Mix
