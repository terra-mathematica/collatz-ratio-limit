import RatioLimit.Prefix
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Topology.Algebra.InfiniteSum.Real
namespace Cuts

/- The list is stored in reverse order. Thus e :: w appends the newest
   gap e+1 to a word w in the notation of the note. For D = total w,
   numerator w is the integer 2^D B(w). -/
def total : List Nat → Nat
  | [] => 0
  | e :: w => total w + (e + 1)

def numerator : List Nat → Nat
  | [] => 0
  | e :: w => 2^(e+1) * numerator w + 3^w.length

private theorem oddThreePow (k : Nat) : 3^k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

theorem oddNumerator (e : Nat) (w : List Nat) : numerator (e :: w) % 2 = 1 := by
  rw [numerator, Nat.pow_succ, Nat.mul_comm (2^e) 2, Nat.mul_assoc]
  have h := oddThreePow w.length
  omega

private theorem uniquePower {x y : Nat} (a b : Nat)
    (hx : x % 2 = 1) (hy : y % 2 = 1) (h : 2^a*x = 2^b*y) :
    a = b ∧ x = y := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp at h; exact ⟨rfl,h⟩
    | succ b =>
      rw [Nat.pow_zero, Nat.one_mul, Nat.pow_succ, Nat.mul_comm (2^b) 2,
          Nat.mul_assoc] at h
      omega
  | succ a ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^a) 2, Nat.mul_assoc] at h
    cases b with
    | zero => rw [Nat.pow_zero, Nat.one_mul] at h; omega
    | succ b =>
      rw [Nat.pow_succ, Nat.mul_comm (2^b) 2, Nat.mul_assoc] at h
      have hh := ih b (by omega)
      exact ⟨congrArg Nat.succ hh.1,hh.2⟩

theorem spacing {w v : List Nat} (len : w.length = v.length)
    (clock : total w = total v) (num : numerator w = numerator v) : w = v := by
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons e w ih =>
    cases v with
    | nil => simp at len
    | cons f v =>
      have lt : w.length = v.length := by simpa using len
      rw [total, total] at clock
      rw [numerator, numerator, lt] at num
      have h := Nat.add_right_cancel num
      have same : e + 1 = f + 1 ∧ numerator w = numerator v := by
        cases w with
        | nil =>
          cases v with
          | nil => simp only [total] at clock; exact ⟨by omega,rfl⟩
          | cons => simp at lt
        | cons a w =>
          cases v with
          | nil => simp at lt
          | cons b v => exact uniquePower _ _ (oddNumerator a w) (oddNumerator b v) h
      have ef : e = f := by omega
      have clocks : total w = total v := by omega
      rw [ef, ih lt clocks same.2]

end Cuts

namespace RL
open Finset Cuts

/-- All reversed words of length r whose gaps belong to {1,…,K}. -/
def prefixBox : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | r+1, K => ((range K) ×ˢ (prefixBox r K)).image (fun p => p.1 :: p.2)

theorem mem_prefixBox {r K : ℕ} {l : List ℕ} :
    l ∈ prefixBox r K ↔ l.length = r ∧ ∀ e ∈ l, e < K := by
  induction r generalizing l with
  | zero =>
    cases l <;> simp [prefixBox]
  | succ r ih =>
    cases l with
    | nil => simp [prefixBox]
    | cons e l =>
      simp only [prefixBox, mem_image, mem_product, mem_range, Prod.exists, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨a,w,⟨ha,hw⟩,rfl,rfl⟩
        exact ⟨(ih.mp hw).1,ha,(ih.mp hw).2⟩
      · rintro ⟨hl,he,h⟩
        exact ⟨e,l,⟨he,ih.mpr ⟨hl,h⟩⟩,rfl,rfl⟩

theorem subset_prefixBox {r : ℕ} (S : Finset (List ℕ)) (hlen : ∀ l ∈ S, l.length = r) :
    ∃ K, S ⊆ prefixBox r K := by
  refine ⟨S.sup (fun l => l.sum) + 1, ?_⟩
  intro l hl
  refine mem_prefixBox.mpr ⟨hlen l hl, ?_⟩
  intro e he
  exact Nat.lt_succ_of_le ((List.le_sum_of_mem he).trans (Finset.le_sup (f := fun l => l.sum) hl))

theorem prefixBox_succ_sum {R : Type*} [AddCommMonoid R] (r K : ℕ) (f : List ℕ → R) :
    ∑ w ∈ prefixBox (r+1) K, f w =
      ∑ e ∈ range K, ∑ w ∈ prefixBox r K, f (e :: w) := by
  rw [prefixBox, Finset.sum_image, Finset.sum_product]
  rintro ⟨a,u⟩ _ ⟨b,v⟩ _ h
  simp only [List.cons.injEq] at h
  exact Prod.ext h.1 h.2

private theorem prefix_geom_le (K : ℕ) {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hxq : q*x+x ≤ q) : ∑ e ∈ range K, x^(e+1) ≤ q := by
  induction K with
  | zero =>
    simpa using hq
  | succ K ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ x (_+1), ← Finset.sum_mul, Nat.zero_add, pow_one]
    exact (add_le_add_left (mul_le_mul_of_nonneg_right ih hx) x).trans hxq

theorem prefix_power_sum (r K : ℕ) {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q)
    (hxq : q*x+x ≤ q) : ∑ w ∈ prefixBox r K, x^(total w) ≤ q^r := by
  induction r with
  | zero => simp [prefixBox, total]
  | succ r ih =>
    rw [prefixBox_succ_sum]
    simp only [total, pow_add x (total _) (_+1), ← Finset.sum_mul, ← Finset.mul_sum]
    rw [pow_succ]
    exact mul_le_mul ih (prefix_geom_le K hx hq hxq)
      (Finset.sum_nonneg fun _ _ => by positivity) (pow_nonneg hq _)

theorem prefix_power_subsum {r : ℕ} (S : Finset (List ℕ))
    (hlen : ∀ l ∈ S, l.length = r)
    {x q : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hxq : q*x+x ≤ q) :
    ∑ w ∈ S, x^(total w) ≤ q^r := by
  obtain ⟨K,hK⟩ := subset_prefixBox S hlen
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => by positivity))
    (prefix_power_sum r K hx hq hxq)

theorem prefix_mass {r : ℕ} (S : Finset (List ℕ)) (hlen : ∀ l ∈ S, l.length = r) :
    ∑ w ∈ S, (1/2:ℝ)^(total w) ≤ 1 := by
  simpa only [one_pow] using prefix_power_subsum S hlen (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1 by norm_num) (by norm_num)

/-- A finite family of words has total expected B at most r/3.
    This uses the exponent 1/4 to combine the word weight with the denominator of B. -/
theorem prefix_num_sum (r K : ℕ) :
    ∑ w ∈ prefixBox r K, (numerator w:ℝ) * (1/4:ℝ)^(total w) ≤ (r:ℝ)/3 := by
  induction r with
  | zero => simp [prefixBox, total, numerator]
  | succ r ih =>
    have h₁ := prefix_geom_le K (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1 by norm_num) (by norm_num)
    have h₂ := prefix_geom_le K (show (0:ℝ) ≤ 1/4 by norm_num)
      (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
    have h₃ := prefix_power_sum r K (show (0:ℝ) ≤ 1/4 by norm_num)
      (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
    have ht : (3:ℝ)^r * ∑ w ∈ prefixBox r K, (1/4:ℝ)^(total w) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left h₃ (by positivity)) ?_
      rw [← mul_pow]
      norm_num
    calc
      _ = ∑ e ∈ range K, ∑ w ∈ prefixBox r K,
          ((numerator w:ℝ) * (1/4:ℝ)^(total w) * (1/2:ℝ)^(e+1)
             + 3^r * (1/4:ℝ)^(total w) * (1/4:ℝ)^(e+1)) := by
        rw [prefixBox_succ_sum]
        apply Finset.sum_congr rfl
        intro e _
        apply Finset.sum_congr rfl
        intro w hw
        rw [total, numerator, (mem_prefixBox.mp hw).1, pow_add]
        push_cast
        have h : (2:ℝ)^(e+1) * (1/4)^(e+1) = (1/2:ℝ)^(e+1) := by
          rw [← mul_pow]
          norm_num
        rw [← h]
        ring
      _ ≤ ((r:ℝ)/3)*1 + 1 * (1/3:ℝ) := by
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        exact add_le_add (mul_le_mul ih h₁ (by positivity) (by positivity))
          (mul_le_mul ht h₂ (by positivity) (by positivity))
      _ = _ := by push_cast; ring

theorem prefix_num_subsum {r : ℕ} (S : Finset (List ℕ))
    (hlen : ∀ l ∈ S, l.length = r) :
    ∑ w ∈ S, (1/2:ℝ)^total w * ((numerator w : ℝ)/2^total w) ≤ (r:ℝ)/3 := by
  obtain ⟨K,hK⟩ := subset_prefixBox S hlen
  refine le_trans ?_ (prefix_num_sum r K)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => by positivity))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro w _
  rw [div_eq_mul_inv (numerator w:ℝ), ← inv_pow, ← one_div, mul_left_comm, ← mul_pow]
  norm_num

theorem prefix_moments (S : Finset (List ℕ)) {j r : ℕ}
    (hlo : 18*j ≤ r) (hhi : r ≤ 18*(j+2)) (hlen : ∀ l ∈ S, l.length = r) :
    (∑ i ∈ S, (1/2:ℝ)^total i ≤ 1) ∧
    (∑ i ∈ S, (1/2:ℝ)^total i * (9/10:ℝ)^(total i) ≤ (9/11:ℝ)^(18*j)) ∧
    (∑ i ∈ S, (1/2:ℝ)^total i * (4/3:ℝ)^(total i) ≤ (2:ℝ)^(18*(j+2))) ∧
    (∑ i ∈ S, (1/2:ℝ)^total i * ((numerator i:ℝ)/2^(total i)) ≤ 6*((j:ℝ)+2)) := by
  refine ⟨prefix_mass S hlen, ?_, ?_, ?_⟩
  · simp only [← mul_pow]
    refine le_trans (prefix_power_subsum S hlen (q := 9/11) (by norm_num) (by norm_num)
      (by norm_num)) ?_
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hlo
  · simp only [← mul_pow]
    refine le_trans (prefix_power_subsum S hlen (q := 2) (by norm_num) (by norm_num)
      (by norm_num)) ?_
    exact pow_le_pow_right₀ (by norm_num) hhi
  · refine (prefix_num_subsum S hlen).trans ?_
    have h : (r:ℝ) ≤ 18 * ((j:ℝ)+2) := by exact_mod_cast hhi
    linarith

theorem prefix_subtype_mass (r : ℕ) (S : Finset {l : List ℕ // l.length = r}) :
    ∑ i ∈ S, (1/2:ℝ)^total i.val ≤ 1 := by
  let f := Function.Embedding.subtype (fun l : List ℕ => l.length = r)
  have hl : ∀ l ∈ S.map f, l.length = r := by
    intro l hl
    obtain ⟨w,_,rfl⟩ := Finset.mem_map.mp hl
    exact w.property
  have h := prefix_mass (S.map f) hl
  rw [Finset.sum_map] at h
  exact h

theorem prefix_summable (r : ℕ) :
    Summable (fun i : {l : List ℕ // l.length = r} => (1/2:ℝ)^total i.val) := by
  exact summable_of_sum_le (fun _ => by positivity) (prefix_subtype_mass r)

end RL
