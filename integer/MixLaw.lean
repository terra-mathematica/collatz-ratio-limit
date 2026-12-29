import MixJoint

/-!
Terra Mathematica, 29 December 2026.
Normalizing the recursive histogram and identifying the averaging
kernel with the independent uniform law on the subgroup of lifts.
Extensive use of OpenAI's ChatGPT 6.3.
-/
namespace IntegerRoots.Gap.Mix
open Finset Filter RL Cuts
open scoped Classical
noncomputable section

theorem timeLift_unit {f : ℕ → ℝ} (hf : ∀ l, 0 ≤ f l) (hs : HasSum f 1) :
    HasSum (timeLift f) 1 := by
  have hp (l) : 0 ≤ timeLift f l :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (hf j)
  have he (L) : (∑ l ∈ range L, timeLift f l) ≤ 1 := by
    refine (timeLift_contract f hf L).trans ?_
    exact (hs.summable.sum_le_tsum (range L) (fun j _ => hf j)).trans_eq hs.tsum_eq
  have hu := summable_of_sum_range_le hp he
  have ht : (∑' l, 2 * timeLift f (l+1)) = ∑' l, (timeLift f l + f l) :=
    tsum_congr (timeLift_step f)
  rw [tsum_mul_left,hu.tsum_add hs.summable,hs.tsum_eq] at ht
  have h0 := hu.tsum_eq_zero_add
  rw [show timeLift f 0 = 0 by simp [timeLift],zero_add] at h0
  have h1 : (∑' l, timeLift f l) = 1 := by linarith
  rw [← h1]
  exact hu.hasSum

theorem hist_unit (m i : ℕ) :
    HasSum (fun l => ∑ z, hist (increment m) i l z) 1 := by
  induction i with
  | zero =>
    refine (hasSum_ite_eq 0 (1:ℝ)).congr_fun ?_
    intro l
    by_cases h : l = 0
    · simp [hist,h]
    simp [hist,h]
  | succ i ih =>
    have hp (l : ℕ) : 0 ≤ ∑ z, hist (increment m) i l z := by
      refine sum_nonneg fun z _ => ?_
      rw [hist_box _ _ (le_refl l)]
      refine sum_nonneg fun _ _ => ?_
      unfold weight
      split <;> positivity
    refine (timeLift_unit hp ih).congr_fun ?_
    intro l
    simp only [hist,timeLift]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum]
    congr 1
    simpa only [Equiv.coe_addRight, sub_eq_add_neg] using
      Equiv.sum_comp (Equiv.addRight (-increment m i l)) (hist (increment m) i j)

/-- Actual subgroup of shifts fixing the low p trits. -/
def subgroup (p d : ℕ) : Finset (Trit (p+d)) :=
  univ.filter (fun u => (u.cast : Trit p) = 0)

theorem subgroup_size (p d : ℕ) : (subgroup p d).card = 3^d := by
  have hd : (3:ℕ)^d * 3^p = 3^(p+d) := by rw [← pow_add,add_comm]
  have h := sum_on_fibre hd (fun _ => (1:ℝ)) 0
  rw [ZMod.cast_zero] at h
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  unfold subgroup
  exact_mod_cast h.symm

theorem subgroup_sum (p d : ℕ) (f : Trit (p+d) → ℝ) (z : Trit (p+d)) :
    (∑ a : Trit d, f (z+lift p d a)) = ∑ u ∈ subgroup p d, f (z-u) := by
  have hd : (3:ℕ)^d * 3^p = 3^(p+d) := by rw [← pow_add,add_comm]
  have h := sum_on_fibre hd (fun u => f (z-u)) 0
  rw [ZMod.cast_zero] at h
  simp only [zero_sub,sub_neg_eq_add] at h
  refine Eq.trans ?_ h
  refine sum_bij' (fun a _ => ⟨a.val,ZMod.val_lt a⟩) (fun i _ => (i.val:Trit d))
    (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro a _
    exact ZMod.natCast_zmod_val a
  · intro i _
    exact Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  · intro a _
    simp only [lift,Nat.cast_pow,Nat.cast_ofNat,mul_comm]



/-- The probability of a state (l,z) under the joint gap law. -/
def joint (n l : ℕ) (z : Trit n) := hist (increment n) n l z

/-- The gap list in chronological order, with gaps starting at one. -/
def positiveGaps (w : List ℕ) := w.reverse.map (fun e => e+1)

theorem positive_cons (e : ℕ) (w : List ℕ) :
    positiveGaps (e::w) = positiveGaps w ++ [e+1] := by
  simp only [positiveGaps,List.reverse_cons,List.map_append,List.map_cons,List.map_nil]

theorem total_gaps (w : List ℕ) : total w = (positiveGaps w).sum := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    rw [total,positive_cons,List.sum_append,ih]
    simp

theorem product_gaps (w : List ℕ) :
    weight w = ((positiveGaps w).map (fun a => (1/2:ℝ)^a)).prod := by
  unfold weight
  induction w with
  | nil => simp [total,positiveGaps]
  | cons e w ih =>
    rw [positive_cons,List.map_append,List.prod_append,total,pow_add,ih]
    simp

theorem cumulative_offset (n : ℕ) (w : List ℕ) :
    offset n w = ∑ i ∈ range w.length,
      (3:Trit n)^i * ((2:Trit n)⁻¹)^((positiveGaps w).take (i+1)).sum := by
  induction w with
  | nil => simp [offset,numerator]
  | cons e w ih =>
    rw [offset_cons,List.length_cons,sum_range_succ,ih]
    congr 1
    · apply sum_congr rfl
      intro i hi
      have hh : i+1 ≤ (positiveGaps w).length := by
        simpa [positiveGaps] using (show i+1 ≤ w.length from mem_range.mp hi)
      rw [positive_cons,List.take_append_of_le_length hh]
    · have hh : (positiveGaps (e::w)).length ≤ w.length+1 := by simp [positiveGaps]
      rw [List.take_of_length_le hh,increment,total_gaps]

/-- At fixed total l, every gap is at most l. The finite box therefore
enumerates the full probability of the event (S_n,X_n) = (l,z).
The exponent of 3 begins at zero and the inner sum includes gap i+1. -/
theorem joint_formula (n l : ℕ) (z : Trit n) :
    joint n l z = ∑ w ∈ prefixBox n l,
      if (positiveGaps w).sum = l ∧
        (∑ i ∈ range n, (3:Trit n)^i * ((2:Trit n)⁻¹)^
          ((positiveGaps w).take (i+1)).sum) = z
      then ((positiveGaps w).map (fun a => (1/2:ℝ)^a)).prod else 0 := by
  rw [joint,hist_box _ _ (le_refl l)]
  refine sum_congr rfl ?_
  intro w hw
  rw [total_gaps,cumulative_offset,(mem_prefixBox.mp hw).1,product_gaps]

/-- Add an independent uniform element of the kernel of reduction modulo
3^p. The total time l is not randomized. -/
def shifted (p d l : ℕ) (z : Trit (p+d)) : ℝ :=
  (∑ u ∈ subgroup p d, joint (p+d) l (z-u)) / (subgroup p d).card

theorem joint_osc (p d l : ℕ) :
    (∑ z, |joint (p+d) l z - shifted p d l z|) =
      defect (lift p d) (hist (increment (p+d)) (p+d) l) := by
  apply sum_congr rfl
  intro z _
  rw [shifted,← subgroup_sum,subgroup_size,div_eq_inv_mul]
  simp only [err,Trit,ZMod.card,joint]

theorem shifted_pos (p d l : ℕ) (z : Trit (p+d)) : 0 ≤ shifted p d l z :=
  div_nonneg (sum_nonneg fun _ _ => hist_pos _ _ _) (by positivity)

theorem shifted_marginal (p d l : ℕ) :
    (∑ z, shifted p d l z) = ∑ z, joint (p+d) l z := by
  have he (u : Trit (p+d)) : (∑ z, joint (p+d) l (z-u)) = ∑ z, joint (p+d) l z := by
    simpa only [Equiv.coe_addRight,sub_eq_add_neg] using
      Equiv.sum_comp (Equiv.addRight (-u)) (joint (p+d) l)
  unfold shifted
  rw [← sum_div, sum_comm]
  simp_rw [he]
  rw [sum_const,nsmul_eq_mul,subgroup_size,mul_div_cancel_left₀ _ (by positivity)]

/-- A real-exponent form of equation (1) of rStation Collatz paper 5 v3,
with n=m+d. The sum is over every clock value, with no truncation.
The total variation convention is the full sum, with no factor of 1/2. -/
theorem rstation_five (B : ℝ) (_hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m d : ℕ, 1 ≤ m →
      (∀ l z, 0 ≤ joint (m+d) l z) ∧
      HasSum (fun l => ∑ z, joint (m+d) l z) 1 ∧
      (∀ l z, 0 ≤ shifted m d l z) ∧
      HasSum (fun l => ∑ z, shifted m d l z) 1 ∧
      Summable (fun l => ∑ z, |joint (m+d) l z - shifted m d l z|) ∧
      (∑' l, ∑ z, |joint (m+d) l z - shifted m d l z|) ≤ C/(m:ℝ)^B := by
  obtain ⟨C,hC,h⟩ := joint_power ⌈B⌉₊
  refine ⟨C,hC,?_⟩
  intro m d hm
  refine ⟨hist_pos (m+d), hist_unit (m+d) (m+d), shifted_pos m d,
    (hist_unit (m+d) (m+d)).congr_fun (shifted_marginal m d), ?_⟩
  simp_rw [joint_osc]
  refine ⟨(h m d).1,(h m d).2.trans ?_⟩
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := Real.rpow_pos_of_pos (zero_lt_one.trans_le hm') B
  apply div_le_div_of_nonneg_left hC hp
  have he := Real.rpow_le_rpow_of_exponent_le hm' (Nat.le_ceil B)
  rw [Real.rpow_natCast] at he
  exact he.trans (pow_le_pow_left₀ (by positivity) (by linarith) _)

end
end IntegerRoots.Gap.Mix



