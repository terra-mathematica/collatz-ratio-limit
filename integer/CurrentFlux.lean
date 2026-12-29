import RatioLimit.ScalarTree

/-!
Terra Mathematica, 29 December 2026.
Exact integer identities from "Late currents and first mergers".
The finite cut, its harmonic boundary weight, and the change to counting
measure are proved here. No analytical error estimates are assumed or
formalized. Extensive use of OpenAI's ChatGPT 6.3.
-/

namespace CurrentFlux
open Finset
noncomputable section

/-- The shortcut map. Only positive arguments are used in sums. -/
def T (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3*x+1)/2

/-- A missing inverse odd branch contributes zero. -/
def oddTerm (h : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v % 3 = 2 then h ((2*v-1)/3) else 0

/-- Sum over internal edges in the interval of labels from 1 through X. -/
def edges (X : ℕ) (g h : ℕ → ℝ) : ℝ :=
  ∑ x ∈ Icc 1 X with T x ≤ X, g (T x) * h x

/-- Incoming edges are an even branch (possibly outside the cap) and,
for the class 2 mod 3, an odd branch always inside. -/
theorem children (X : ℕ) (g h : ℕ → ℝ) :
    edges X g h =
      (∑ v ∈ Icc 1 X with 2*v ≤ X, g v * h (2*v)) +
      ∑ v ∈ Icc 1 X, g v * oddTerm h v := by
  unfold edges
  rw [← sum_filter_add_sum_filter_not _ (fun x => x % 2 = 0)]
  congr 1
  · refine sum_bij' (fun x _ => x / 2) (fun v _ => 2 * v) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_Icc] at hx ⊢
      unfold T at hx
      split at hx <;> omega
    · intro v hv
      simp only [mem_filter, mem_Icc] at hv ⊢
      unfold T
      split <;> omega
    · intro x hx
      simp only [mem_filter] at hx
      omega
    · intro v hv
      omega
    · intro x hx
      simp only [mem_filter] at hx
      rw [T, ite_eq_left hx.2, show 2 * (x / 2) = x by omega]
  · have hodd : (∑ v ∈ Icc 1 X, g v * oddTerm h v) =
        ∑ v ∈ Icc 1 X with v % 3 = 2, g v * h ((2*v-1)/3) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro v _
      simp [oddTerm, mul_ite]
    rw [hodd]
    refine sum_bij' (fun x _ => (3*x+1)/2) (fun v _ => (2*v-1)/3) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_Icc] at hx ⊢
      unfold T at hx
      split at hx <;> omega
    · intro v hv
      simp only [mem_filter, mem_Icc] at hv ⊢
      unfold T
      split <;> omega
    · intro x hx
      simp only [mem_filter] at hx
      omega
    · intro v hv
      simp only [mem_filter] at hv
      omega
    · intro x hx
      simp only [mem_filter, mem_Icc] at hx
      rw [T, ite_eq_right hx.2, show (2 * ((3*x+1)/2)-1)/3 = x by omega]




/-- The two crossing sums, indexed by the low endpoint of the edge. -/
def inward (X : ℕ) (g h : ℕ → ℝ) : ℝ :=
  ∑ v ∈ Icc 1 X with ¬ 2*v ≤ X, g v * h (2*v)

def outward (X : ℕ) (g h : ℕ → ℝ) : ℝ :=
  ∑ x ∈ Icc 1 X with ¬ T x ≤ X, g (T x) * h x

/-- A weighted balance for any test, with both crossing signs explicit. -/
theorem cut (X : ℕ) (g h : ℕ → ℝ) :
    inward X g h - outward X g h =
      (∑ v ∈ Icc 1 X, g v * (h (2*v) + oddTerm h v - h v)) +
      ∑ v ∈ Icc 1 X, (g v - g (T v)) * h v := by
  have hc := children X g h
  have hi := sum_filter_add_sum_filter_not (Icc 1 X) (fun v => 2*v ≤ X)
    (fun v => g v * h (2*v))
  have ho := sum_filter_add_sum_filter_not (Icc 1 X) (fun x => T x ≤ X)
    (fun x => g (T x) * h x)
  unfold edges at hc
  unfold inward outward
  simp only [mul_sub, mul_add, sub_mul, sum_sub_distrib, sum_add_distrib]
  linear_combination hi - ho + hc

/-- Reciprocal kernel and exact source with its integer offset. -/
def recip (x : ℕ) : ℝ := 1 / (x : ℝ)

def q (v : ℕ) : ℝ :=
  (if v % 3 = 2 then 3 / (2*(v : ℝ)-1) else 0) - 1 / (2*(v : ℝ))

theorem odd_recip (v : ℕ) : oddTerm recip v =
    if v % 3 = 2 then 3 / (2*(v : ℝ)-1) else 0 := by
  unfold oddTerm
  split
  · rename_i h
    let u := (2*v-1)/3
    have hu : 2*v = 3*u+1 := by unfold u; omega
    have hr : 2*(v : ℝ) = 3*(u : ℝ)+1 := by exact_mod_cast hu
    change 1 / (u : ℝ) = _
    rw [hr, add_sub_cancel_right]
    ring
  · rfl

/-- The signed crossing formula (14) at a finite integer cut. -/
theorem harmonic_cut (X : ℕ) (g : ℕ → ℝ) :
    inward X g recip - outward X g recip =
      (∑ v ∈ Icc 1 X, g v * q v) +
      ∑ v ∈ Icc 1 X, (g v - g (T v)) * recip v := by
  rw [cut]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [odd_recip]
  unfold q recip
  push_cast
  ring


/-- If the weight and mark vanish beyond the cap, defect plus odd correction
is exactly the weighted count. The comparison term u can be chosen freely. -/
theorem weighted (X : ℕ) (g h u : ℕ → ℝ)
    (hg : ∀ x, X < x → g x = 0) (hh : ∀ x, X < x → h x = 0) :
    (∑ v ∈ Icc 1 X, g v * (h v - h (2*v) - u v)) =
      (∑ v ∈ Icc 1 X, (g v - g (T v)) * h v) +
      ∑ v ∈ Icc 1 X, g v * (oddTerm h v - u v) := by
  have hi : inward X g h = 0 := by
    apply sum_eq_zero
    intro v hv
    rw [hh _ (lt_of_not_ge (mem_filter.mp hv).2), mul_zero]
  have ho : outward X g h = 0 := by
    apply sum_eq_zero
    intro v hv
    rw [hg _ (lt_of_not_ge (mem_filter.mp hv).2), zero_mul]
  have hc := cut X g h
  rw [hi, ho] at hc
  simp only [mul_sub, mul_add, sub_mul, sum_sub_distrib, sum_add_distrib] at hc ⊢
  linear_combination hc

/-- Scalar kernel after subtracting the harmonic reference with coefficient c.
The real argument allows the nonintegral inverse 2v/3. -/
def residual (X : ℕ) (c u : ℝ) : ℝ :=
  (RL.meanΦ (u / X) - if u ≤ (X : ℝ) then c else 0) / u

theorem residual_zero {X : ℕ} (hX : 0 < X) (c : ℝ) {v : ℕ} (hv : X < v) :
    residual X c v = 0 := by
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hv' : (X : ℝ) < v := by exact_mod_cast hv
  unfold residual
  rw [RL.meanΦ_zero ((one_lt_div hX').mpr hv'), ite_eq_right (not_le.mpr hv')]
  simp

/-- The scalar step for an integer label, exact through the upper boundary. -/
theorem residual_step {X v : ℕ} (hv : v ∈ Icc 1 X) (c : ℝ) :
    residual X c v - residual X c (↑(2*v : ℕ)) - residual X c (2*(v : ℝ)/3) / 3 =
      1 / (X : ℝ) - if X < 2*v then c / (2*(v : ℝ)) else 0 := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hv
  have hvl : 0 < (v : ℝ) := by exact_mod_cast hl
  have hvu : (v : ℝ) ≤ X := by exact_mod_cast hu
  have hX : 0 < (X : ℝ) := hvl.trans_le hvu
  unfold residual
  push_cast
  rw [RL.meanΦ_rec_full (div_pos hvl hX) ((div_le_one hX).mpr hvu),
    ite_eq_left hvu, ite_eq_left (show 2*(v : ℝ)/3 ≤ X by linarith),
    show 2*((v : ℝ)/X) = 2*v/X by ring,
    show 2*(v : ℝ)/X/3 = 2*v/3/X by ring]
  by_cases h : X < 2*v
  · have hh : (X : ℝ) < 2*v := by exact_mod_cast h
    rw [ite_eq_right (not_le.mpr hh), ite_eq_left h]
    field_simp
    ring
  · have hh : 2*(v : ℝ) ≤ X := by exact_mod_cast le_of_not_gt h
    rw [ite_eq_left hh, ite_eq_right h]
    field_simp
    ring


/-- Exact conversion of a marked count to boundary, defect and correction.
Choose c = RL.cStar to obtain the residual identity on p. 10. -/
theorem count_transfer {X : ℕ} (hX : 0 < X) (c : ℝ) (g : ℕ → ℝ)
    (hg : ∀ x, X < x → g x = 0) :
    (∑ v ∈ Icc 1 X, g v) / (X : ℝ) -
        c * (∑ v ∈ Icc 1 X with X < 2*v, g v / (2*(v : ℝ))) =
      (∑ v ∈ Icc 1 X, (g v - g (T v)) * residual X c v) +
      ∑ v ∈ Icc 1 X, g v * (oddTerm (fun u => residual X c u) v -
        residual X c (2*(v : ℝ)/3) / 3) := by
  rw [← weighted X g (fun u => residual X c u)
    (fun v => residual X c (2*(v : ℝ)/3) / 3) hg (fun _ hv => residual_zero hX c hv)]
  rw [sum_div, sum_filter, mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro v hv
  rw [residual_step hv c]
  split <;> ring

/-- At the full cap, the signed source differs from the retained harmonic
weight exactly by the defect sum. A mark outside the cap must be zero. -/
theorem boundary_transfer (X : ℕ) (g : ℕ → ℝ) (hg : ∀ x, X < x → g x = 0) :
    (∑ v ∈ Icc 1 X with X < 2*v, g v / (2*(v : ℝ))) =
      (∑ v ∈ Icc 1 X, g v * q v) +
      ∑ v ∈ Icc 1 X, (g v - g (T v)) * recip v := by
  have ho : outward X g recip = 0 := by
    apply sum_eq_zero
    intro v hv
    rw [hg _ (lt_of_not_ge (mem_filter.mp hv).2), zero_mul]
  rw [← harmonic_cut, ho, sub_zero]
  unfold inward recip
  simp only [not_le, Nat.cast_mul, Nat.cast_ofNat, mul_one_div]

end
end CurrentFlux

