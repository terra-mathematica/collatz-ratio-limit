import RatioLimit.Word
import RatioLimit.Tao

/-!
Exact conversion from the conditional pair law to weighted gap words.
Lists are stored newest letter first. Each letter e encodes the gap e+1.
At a prescribed level n the ceiling tests apply only to times strictly below n.
-/

open Finset Cuts
open scoped Classical
noncomputable section
namespace RL

variable {j : ℕ}

private theorem finPartial_succ {R : Type*} [AddCommMonoid R] (f : Fin j → R)
    (u : ℕ) (hu : u < j) :
    (∑ i : Fin j, if i.val < u+1 then f i else 0) =
      (∑ i : Fin j, if i.val < u then f i else 0) + f ⟨u,hu⟩ := by
  let k : Fin j := ⟨u,hu⟩
  have he : f ⟨u,hu⟩ = ∑ i, if k = i then f i else 0 := by simp [k]
  rw [he, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  by_cases h : k = i
  · subst i
    simp [k]
  · have hh : i.val ≠ u := fun h' => h (Fin.ext h'.symm)
    simp only [ite_eq_right h, add_zero, show (i.val < u+1) = (i.val < u) by
      exact propext (by omega)]

theorem pairsD_succ (s : Fin j → ℕ) (u : ℕ) (hu : u < j) :
    pairsD s (u+1) = pairsD s u + (s ⟨u,hu⟩ + 2) :=
  finPartial_succ (fun i => s i + 2) u hu

theorem pairsD_full (s : Fin j → ℕ) : pairsD s j = ∑ i, (s i + 2) := by
  simp [pairsD]

/-- Append the first u pairs to the given prefix word w, newest gap first. -/
def pairUpTo (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1)) : ℕ → List ℕ
  | 0 => w
  | u+1 =>
      if h : u < j then
        let i : Fin j := ⟨u,h⟩
        (t i).val :: (s i - (t i).val) :: pairUpTo w s t u
      else pairUpTo w s t u

def pairWord (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1)) : List ℕ :=
  pairUpTo w s t j

theorem pairUpTo_succ (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1))
    (u : ℕ) (hu : u < j) :
    pairUpTo w s t (u+1) =
      (t ⟨u,hu⟩).val :: (s ⟨u,hu⟩ - (t ⟨u,hu⟩).val) :: pairUpTo w s t u := by
  simp [pairUpTo, hu]

theorem pairUpTo_length (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1))
    (u : ℕ) (hu : u ≤ j) :
    (pairUpTo w s t u).length = w.length + 2*u := by
  induction u with
  | zero => simp [pairUpTo]
  | succ u ih =>
    rw [pairUpTo_succ w s t u hu, List.length_cons, List.length_cons, ih (by omega)]
    omega

theorem pairUpTo_total (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1))
    (u : ℕ) (hu : u ≤ j) :
    total (pairUpTo w s t u) = total w + pairsD s u := by
  induction u with
  | zero => simp [pairUpTo, pairsD]
  | succ u ih =>
    rw [pairUpTo_succ w s t u hu, total, total, ih (by omega), pairsD_succ s u hu]
    have := (t ⟨u,hu⟩).isLt
    omega

theorem pairWord_length (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1)) :
    (pairWord w s t).length = w.length + 2*j := pairUpTo_length w s t j le_rfl

theorem pairWord_total (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1)) :
    total (pairWord w s t) = total w + pairsD s j := pairUpTo_total w s t j le_rfl

theorem offset_pair (n a b : ℕ) (w : List ℕ) :
    offset n (b :: a :: w) =
      offset n w + 3^w.length * ((2:ZMod (3^n))⁻¹)^(total (b :: a :: w)) *
        (2^(b+1)+3) := by
  have hnum : numerator (b :: a :: w) =
      2^(a+b+2) * numerator w + 3^w.length * (2^(b+1)+3) := by
    rw [numerator, numerator, List.length_cons, pow_succ 3,
      show a+b+2 = (b+1)+(a+1) by omega, pow_add 2 (b+1) (a+1)]
    ring
  have htot : total (b :: a :: w) = total w + (a+b+2) := by
    rw [total, total]
    omega
  unfold offset
  rw [hnum, htot]
  push_cast
  let t := (2:ZMod (3^n))⁻¹
  have h : (2:ZMod (3^n))^(a+b+2) * t^(a+b+2) = 1 := by
    rw [← mul_pow, two_mul_inv_ternary, one_pow]
  rw [pow_add t (total w) (a+b+2)]
  unfold t at h
  linear_combination ((numerator w : ZMod (3^n)) *
    ((2:ZMod (3^n))⁻¹)^total w) * h

theorem pairUpTo_offset (n : ℕ) (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1))
    (u : ℕ) (hu : u ≤ j) :
    offset n (pairUpTo w s t u) = offset n w +
      ∑ i : Fin j, if i.val < u then
        phaseX n w.length (total w) s i * (2^((t i).val+1)+3) else 0 := by
  induction u with
  | zero => simp [pairUpTo]
  | succ u ih =>
    rw [pairUpTo_succ w s t u hu, offset_pair, ← pairUpTo_succ w s t u hu,
      pairUpTo_length w s t u (by omega), pairUpTo_total w s t (u+1) hu,
      ih (by omega), finPartial_succ
        (fun i : Fin j => phaseX n w.length (total w) s i * (2^((t i).val+1)+3)) u hu,
      add_assoc]
    rfl

theorem pairWord_offset (n : ℕ) (w : List ℕ) (s : Fin j → ℕ) (t : ∀ i, Fin (s i + 1)) :
    offset n (pairWord w s t) = offset n w +
      pairResidue (s := s) (phaseX n w.length (total w) s) t := by
  simpa [pairWord, pairResidue] using pairUpTo_offset n w s t j le_rfl

/-- At fixed totals all earlier pairs contribute exactly pairsD s i.val
    to the clock. Hence each remaining ceiling test is local to one split. -/
def pairMasks (y : ℝ) (n r j : ℕ) : Masks j :=
  fun d s i t =>
    (r+2*i.val+1 < n →
      y * ((2:ℝ)^(d+pairsD s i.val+(s i - t.val+1)) / 3^(r+2*i.val+1)) ≤ 2/3) ∧
    (r+2*i.val+2 < n →
      y * ((2:ℝ)^(d+pairsD s (i.val+1)) / 3^(r+2*i.val+2)) ≤ 2/3)

theorem pairUpTo_passing (y : ℝ) (n : ℕ) (w : List ℕ) (s : Fin j → ℕ)
    (t : ∀ i, Fin (s i + 1)) (u : ℕ) (hu : u ≤ j) :
    passing y n (pairUpTo w s t u) ↔ passing y n w ∧
      ∀ i : Fin j, i.val < u → pairMasks y n w.length j (total w) s i (t i) := by
  induction u with
  | zero => simp [pairUpTo]
  | succ u ih =>
    let k : Fin j := ⟨u,hu⟩
    let P (i : Fin j) := pairMasks y n w.length j (total w) s i (t i)
    have hstep : (∀ i : Fin j, i.val < u+1 → P i) ↔
        (∀ i : Fin j, i.val < u → P i) ∧ P k := by
      constructor
      · intro h
        exact ⟨fun i hi => h i (by omega), h k (Nat.lt_succ_self u)⟩
      · rintro ⟨h,hk⟩ i hi
        by_cases h' : i.val = u
        · have e : i = k := Fin.ext h'
          exact e.symm ▸ hk
        · exact h i (by omega)
    rw [hstep, pairUpTo_succ w s t u hu, passing, passing, ← pairUpTo_succ w s t u hu,
      List.length_cons, pairUpTo_length w s t u (by omega), pairUpTo_total w s t (u+1) hu,
      total, pairUpTo_total w s t u (by omega), ih (by omega)]
    simp only [and_assoc]
    rfl

theorem pairWord_passing (y : ℝ) (n : ℕ) (w : List ℕ) (s : Fin j → ℕ)
    (t : ∀ i, Fin (s i + 1)) :
    passing y n (pairWord w s t) ↔ passing y n w ∧
      ∀ i : Fin j, pairMasks y n w.length j (total w) s i (t i) := by
  simpa [pairWord] using pairUpTo_passing y n w s t j le_rfl

theorem pairWt_normalize (s : Fin j → ℕ) :
    pairWt s / (∏ i, ((s i:ℝ)+1)) = (1/2:ℝ)^(pairsD s j) := by
  rw [pairWt, prod_div_distrib, prod_pow_eq_pow_sum, pairsD_full, one_div_pow]
  have h : 0 < ∏ i, ((s i:ℝ)+1) := prod_pos (fun _ _ => by positivity)
  field_simp

theorem block_pairWord (F : ℝ → ℝ) (c y : ℝ) (n r : ℕ) (S : Finset (List ℕ))
    (box : Finset (Fin j → ℕ)) (hlen : ∀ w ∈ S, w.length = r) (z : ZMod (3^n)) :
    block F c y n r (S.filter (passing y n)) box (pairMasks y n r j) z =
      ∑ w ∈ S, ∑ s ∈ box, ∑ t : ∀ i, Fin (s i+1), wordMass F c y n (pairWord w s t) z := by
  unfold block mixture
  rw [sum_filter]
  refine sum_congr rfl ?_
  intro w hw
  rw [← hlen w hw]
  by_cases hp : passing y n w
  · rw [ite_eq_left hp]
    unfold killedLaw
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro s _
    rw [pairAtom, sum_div, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl ?_
    intro t _
    rw [wordMass, pairWord_passing, pairWord_offset, pairWord_total]
    by_cases hm : ∀ i, pairMasks y n w.length j (total w) s i (t i)
    · simp only [ite_eq_left hm, eq_sub_iff_add_eq']
      split
      · rename_i hz
        rw [ite_eq_left ⟨⟨hp,hm⟩,hz⟩, weight, weight, pairWord_total, pow_add (1/2:ℝ) (total w) (pairsD s j)]
        unfold pay
        have h := pairWt_normalize s
        rw [← h]
        ring
      · rename_i hz
        simp [hz]
    · simp [hm]
  · simp [wordMass, pairWord_passing, hp]

end RL
