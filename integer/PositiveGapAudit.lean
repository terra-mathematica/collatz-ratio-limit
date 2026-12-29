import IntegerTrace
import MixLaw
import RecordCount

/-!
Terra Mathematica, 29 December 2026.
An audit of the interfaces in positive, chronologically ordered gap notation.
All series use HasSum, so no value assigned to a divergent tsum is involved.
Extensive use of OpenAI's ChatGPT 6.3.
-/

namespace IntegerRoots.PositiveGapAudit
open RL Cuts Finset Gap Gap.Mix
open scoped Classical
noncomputable section

/-- In a gap list of length k, entry i is the number of shortcuts through
the i-th inverse odd step, counted from the preceding inverse odd step. -/
def S (A : List ℕ+) (j : ℕ) := ((A.map (fun a : ℕ+ => (a:ℕ))).take j).sum

def X (k : ℕ) (A : List ℕ+) : ZMod (3^k) :=
  ∑ i ∈ range A.length, 3^i * (2⁻¹ : ZMod (3^k))^(S A (i+1))

def probWord (A : List ℕ+) :=
  (A.map (fun a : ℕ+ => (1/2:ℝ)^(a:ℕ))).prod

def legalAt (n : ℕ) (A : List ℕ+) :=
  X A.length A = (n : ZMod (3^A.length))

def H (y : ℝ) (A : List ℕ+) (j : ℕ) := y * (2^(S A j) / 3^j)

def accepted (y : ℝ) (A : List ℕ+) :=
  ∀ j : ℕ, 1 ≤ j → j ≤ A.length → H y A j ≤ 2/3

def firstRejection (y : ℝ) (A : List ℕ+) :=
  0 < A.length ∧ (∀ j : ℕ, 1 ≤ j → j < A.length → H y A j ≤ 2/3) ∧
  2/3 < H y A A.length

/-- Reverse the list and subtract one from each gap. -/
def encode : List ℕ+ ≃ List ℕ :=
  (Equiv.listEquivOfEquiv Equiv.pnatEquivNat).trans
    (⟨List.reverse,List.reverse,List.reverse_reverse,List.reverse_reverse⟩ :
      List ℕ ≃ List ℕ)

theorem encoded (A : List ℕ+) : encode A = (A.map PNat.natPred).reverse := rfl

theorem encoded_length (A : List ℕ+) : (encode A).length = A.length := by
  rw [encoded,List.length_reverse,List.length_map]

theorem encoded_gaps (A : List ℕ+) :
    positiveGaps (encode A) = A.map (fun a : ℕ+ => (a:ℕ)) := by
  rw [positiveGaps,encoded,List.reverse_reverse,List.map_map]
  simp only [Function.comp_def,PNat.natPred_add_one]

theorem encoded_prob (A : List ℕ+) :
    weight (encode A) = probWord A := by
  rw [product_gaps,encoded_gaps,List.map_map]
  rfl

theorem encoded_X (k : ℕ) (A : List ℕ+) : offset k (encode A) = X k A := by
  rw [cumulative_offset,encoded_length,encoded_gaps]
  rfl

theorem encoded_legal (n : ℕ) (A : List ℕ+) : legal3 n (encode A) ↔ legalAt n A := by
  rw [legal3,encoded_X,encoded_length,res3,map_natCast,legalAt,eq_comm]

theorem encoded_height (y : ℝ) (A : List ℕ+) :
    height y (encode A) = H y A A.length := by
  rw [height,total_gaps,encoded_gaps,encoded_length,H,S,
    List.take_of_length_le (by simp)]

theorem H_append (y : ℝ) (A : List ℕ+) (a : ℕ+) {j : ℕ} (hj : j ≤ A.length) :
    H y (A ++ [a]) j = H y A j := by
  rw [H,H,S,S,List.map_append,List.take_append_of_le_length (by simpa using hj)]

theorem encoded_append (A : List ℕ+) (a : ℕ+) :
    encode (A ++ [a]) = a.natPred :: encode A := by
  simp [encoded]

theorem encoded_accepted (y : ℝ) (A : List ℕ+) :
    survives y (encode A) ↔ accepted y A := by
  induction A using List.reverseRecOn with
  | nil => simp [encoded,survives,passing,accepted]
  | append_singleton A a ih =>
    rw [encoded_append,survives_cons,ih,← encoded_append,encoded_height]
    simp only [accepted,List.length_append,List.length_cons,List.length_nil]
    constructor
    · rintro ⟨hl,hr⟩ j hp hj
      rcases eq_or_lt_of_le hj with hj' | hj'
      · rwa [hj']
      rw [H_append _ _ _ (by omega)]
      exact hl j hp (by omega)
    intro h
    refine ⟨fun j hp hj => ?_,h _ (by omega) le_rfl⟩
    rw [← H_append _ _ a hj]
    exact h j hp (by omega)

theorem encoded_exit (y : ℝ) (A : List ℕ+) :
    exit y (encode A) = if firstRejection y A then probWord A else 0 := by
  induction A using List.reverseRecOn with
  | nil => simp [encoded,exit,firstRejection]
  | append_singleton A a _ =>
    rw [encoded_append,exit_cons,encoded_accepted,← encoded_append,encoded_height,encoded_prob]
    have h : (accepted y A ∧ 2/3 < H y (A ++ [a]) (A ++ [a]).length) ↔
        firstRejection y (A ++ [a]) := by
      simp only [firstRejection,List.length_append,List.length_cons,List.length_nil,
        accepted,Nat.lt_succ_iff]
      constructor
      · rintro ⟨hl,hr⟩
        refine ⟨by omega,fun j hp hj => ?_,hr⟩
        rw [H_append _ _ _ (by omega)]
        exact hl j hp (by omega)
      rintro ⟨_,hl,hr⟩
      refine ⟨fun j hp hj => ?_,hr⟩
      rw [← H_append _ _ a hj]
      exact hl j hp (by omega)
    simp only [h]

/-- Cylinder densities, including k=0, at the exact integer residue. -/
theorem digit_hasSum (n k : ℕ) :
    HasSum (fun A : List ℕ+ =>
      if A.length = k ∧ X k A = (n:ZMod (3^k)) then 3^k * probWord A else 0)
      (digit n k) := by
  have hh : HasSum (atomWt k (res3 k n)) (syracuse k (res3 k n)) :=
    (atomWt_sum k (res3 k n)).hasSum
  refine (encode.hasSum_iff.mpr (hh.mul_left ((3:ℝ)^k))).congr_fun ?_
  intro A
  simp only [Function.comp_apply,atomWt,encoded_length,encoded_X,encoded_prob,res3,
    map_natCast,mul_ite,mul_zero]

/-- All legal rejections enter, with the factor 3 for each gap including
the rejected one. The gap that reaches height exactly 2/3 passes. -/
theorem exit_hasSum (n : ℕ) {y : ℝ} (hy : 0 < y) :
    HasSum (fun A : List ℕ+ =>
      if legalAt n A ∧ firstRejection y A then 3^A.length * probWord A else 0)
      (R y n) := by
  rw [R,density_treeObs3]
  refine (encode.hasSum_iff.mpr (exit_at_nat n hy).hasSum).congr_fun ?_
  intro A
  simp only [Function.comp_apply,treeObs,encoded_legal,encoded_exit,encoded_length,mul_ite,
    mul_zero,ite_and]

/-- The full count, with each accepted gap list contributing the number
of vertices in its final run, including its initial vertex. -/
theorem count_hasSum (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    HasSum (fun A : List ℕ+ =>
      if legalAt n A ∧ accepted y A then (runLength (H y A A.length):ℝ) else 0)
      (M y n) := by
  let f (w : List ℕ) := if legal3 n w ∧ survives y w then (runLength (height y w):ℝ) else 0
  have hh : HasSum f (M y n) := by
    have he : M y n = ∑ w ∈ words n y, f w := by
      rw [Uniform.count_runs n hy hu]
      exact Finset.sum_congr rfl fun w hw => (ite_eq_left ((mem_words hy hu).mp hw)).symm
    rw [he]
    exact hasSum_sum_of_ne_finset_zero fun w hw =>
      ite_eq_right (mt (mem_words hy hu).mpr hw)
  refine (encode.hasSum_iff.mpr hh).congr_fun ?_
  intro A
  simp only [Function.comp_apply,f,encoded_legal,encoded_accepted,encoded_height]

end
end IntegerRoots.PositiveGapAudit
