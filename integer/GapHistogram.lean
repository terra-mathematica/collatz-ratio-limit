import GapDelete

/-!
The recursive histogram uses precisely the offsets and gap weights of RL.
An exact word enumerator is possible at every finite total time, with no
tail error. The initial even string supplies the missing time.
-/

namespace IntegerRoots.Gap.Mix
open RL Cuts Finset
open scoped Classical
noncomputable section

theorem offset_cons (m e : ℕ) (w : List ℕ) :
    offset m (e::w) = offset m w + increment m w.length (total (e::w)) := by
  have ht := ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right m)
  push_cast at ht
  simp only [offset,numerator,total,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    increment,add_mul,pow_add _ (total w)]
  rw [show (2:Trit m)^(e+1) * (numerator w:Trit m) *
      (((2:Trit m)⁻¹)^total w * ((2:Trit m)⁻¹)^(e+1)) =
      (2:Trit m)^(e+1) * ((2:Trit m)⁻¹)^(e+1) *
        ((numerator w:Trit m) * ((2:Trit m)⁻¹)^total w) by ring,
    ← mul_pow,ht,one_pow,one_mul]

/-- Every gap in a word of total time l is at most l. The finite box
may therefore be any box of width K at least l. -/
theorem hist_box (m i : ℕ) {l K : ℕ} (hk : l ≤ K) (z : Trit m) :
    hist (increment m) i l z = ∑ w ∈ prefixBox i K,
      if total w = l ∧ offset m w = z then weight w else 0 := by
  induction i generalizing l z with
  | zero =>
    simp only [hist,prefixBox,Finset.sum_singleton,total,offset,numerator,weight,
      Nat.cast_zero,zero_mul,pow_zero]
    simp only [eq_comm]
    split_ifs <;> rfl
  | succ i ih =>
    rw [hist,prefixBox_succ_sum]
    let f := fun (e : ℕ) (w : List ℕ) =>
      if total (e::w) = l ∧ offset m (e::w) = z then weight (e::w) else 0
    have hz (e : ℕ) (_ : e ∈ range K) (he : e ∉ range l) :
        (∑ w ∈ prefixBox i K, f e w) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      have hh : total (e::w) ≠ l := by
        simp only [mem_range] at he
        rw [total]
        omega
      simp only [f,hh,false_and,ite_false]
    rw [← Finset.sum_subset (range_mono hk) hz,
      ← Finset.sum_range_reflect (fun e => ∑ w ∈ prefixBox i K, f e w)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [ih (by omega : j ≤ K),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w hw
    have ha := (mem_prefixBox.mp hw).1
    have hb : total ((l-1-j)::w) = l ↔ total w = j := by rw [total]; omega
    unfold f
    by_cases h : total w = j
    · simp only [offset_cons,hb.mpr h,ha,← eq_sub_iff_add_eq,h,eq_self,true_and]
      split
      · rw [weight,weight,hb.mpr h,h,← pow_add,Nat.sub_add_cancel hj'.le]
      rw [mul_zero]
    simp only [hb,h,false_and,ite_false,mul_zero]

theorem window_box (m p r : ℕ) (z : Trit m) :
    window (increment m) p r z =
      ∑ w ∈ prefixBox p r,
        if total w ≤ r ∧ offset m w = z then (1/2:ℝ)^r else 0 := by
  have he (l) (hl : l ∈ range (r+1)) :
      (1/2:ℝ)^(r-l) * hist (increment m) p l z =
      ∑ w ∈ prefixBox p r, if total w = l ∧ offset m w = z then (1/2:ℝ)^r else 0 := by
    have ha := Nat.lt_succ_iff.mp (mem_range.mp hl)
    rw [hist_box _ _ ha,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    split
    · rename_i h
      rw [weight,h.1,← pow_add,Nat.sub_add_cancel ha]
    rw [mul_zero]
  rw [window,Finset.sum_congr rfl he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  simp only [ite_and]
  simp only [Finset.sum_ite_eq,Finset.mem_range,Nat.lt_succ_iff]

/-- The selected odd steps are encoded by their distances from the end
of the forward trajectory, with the most distant step first. -/
def decode (x : ℕ) : ℕ → List ℕ
  | 0 => []
  | r+1 =>
    let w := decode (T x) r
    if x%2=1 then (r-total w)::w else w

theorem decode_total (x r : ℕ) : total (decode x r) ≤ r := by
  induction r generalizing x with
  | zero => simp [decode,total]
  | succ r ih =>
    have := ih (T x)
    simp only [decode]
    split
    · rw [total]
      omega
    omega

def oddCount (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | r+1 => oddCount (T x) r + (if x%2=1 then 1 else 0)

theorem decode_length (x r : ℕ) : (decode x r).length = oddCount x r := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    simp only [decode,oddCount]
    split <;> simp only [List.length_cons,ih,Nat.add_zero]

theorem decode_affine (x r : ℕ) :
    2^r * (T^[r] x) = 3^(decode x r).length * x +
      2^(r-total (decode x r)) * numerator (decode x r) := by
  induction r generalizing x with
  | zero => simp [decode,numerator]
  | succ r ih =>
    have hh := decode_total (T x) r
    have hu := ih (T x)
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, hu]
    simp only [decode]
    split
    · rename_i h
      have ha : 2 * T x = 3*x+1 := by rw [T,ite_eq_left h]; omega
      have ht : total ((r-total (decode (T x) r))::decode (T x) r) = r+1 := by
        rw [total]
        omega
      rw [mul_add,mul_left_comm 2 (3^_) _,ha,ht, Nat.sub_self,pow_zero,one_mul,
        numerator, List.length_cons,pow_succ (3:ℕ),pow_succ (2:ℕ)]
      ring
    rename_i h
    have ha : 2*T x=x := by rw [T,ite_eq_right h]; omega
    rw [mul_add,mul_left_comm 2 (3^_) _,ha,
      show r+1-total (decode (T x) r) = r-total (decode (T x) r)+1 by omega,pow_succ']
    ring

theorem decode_offset (m x r : ℕ) :
    ((T^[r] x : ℕ) : Trit m) =
      3^(oddCount x r) * (x:Trit m) * ((2:Trit m)⁻¹)^r + offset m (decode x r) := by
  have ht := ZMod.coe_mul_inv_eq_one 2 ((show Nat.Coprime 2 3 by decide).pow_right m)
  push_cast at ht
  have h := congrArg (fun u : ℕ => (u:Trit m)) (decode_affine x r)
  push_cast at h
  rw [clear_offset,← mul_assoc,← pow_add,Nat.sub_add_cancel (decode_total x r),
    decode_length] at h
  have hv : (2:Trit m)^r * ((2:Trit m)⁻¹)^r = 1 := by
    rw [← mul_pow,ht,one_pow]
  have hu := congrArg (fun z : Trit m => z * ((2:Trit m)⁻¹)^r) h
  rw [mul_right_comm _ _ (((2:Trit m)⁻¹)^r),hv,one_mul,add_mul,
    mul_right_comm (2^r:Trit m),hv,one_mul] at hu
  exact hu

private theorem odd_pow (k : ℕ) : (3^k:ℕ)%2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- An integral affine endpoint forces the parities at every step.
There is no sign or positivity restriction on the chosen natural
endpoints, including zero. -/
theorem affine_forces {x r y : ℕ} {w : List ℕ} (ht : total w ≤ r)
    (he : 2^r * y = 3^w.length * x + 2^(r-total w) * numerator w) :
    decode x r = w ∧ T^[r] x = y := by
  induction r generalizing x y w with
  | zero =>
    cases w with
    | nil =>
      simp only [List.length_nil,pow_zero,one_mul,numerator,mul_zero,add_zero] at he
      exact ⟨rfl,he.symm⟩
    | cons e w => rw [total] at ht; omega
  | succ r ih =>
    rw [pow_succ',mul_assoc] at he
    rw [Function.iterate_succ_apply]
    by_cases h : total w ≤ r
    · rw [show r+1-total w = r-total w+1 by omega,pow_succ',mul_assoc 2] at he
      have hh : x%2 ≠ 1 := by
        intro hx
        have hp : (3^w.length*x)%2 = 1 := by rw [Nat.mul_mod,odd_pow,hx]
        omega
      have ha : 2*T x=x := by rw [T,ite_eq_right hh]; omega
      have hu : 2^r*y = 3^w.length*T x + 2^(r-total w)*numerator w := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
        rw [mul_add,mul_left_comm 2 (3^_),ha]
        exact he
      simp only [decode,hh,ite_false]
      exact ih h hu
    have hrt : total w = r+1 := by omega
    rw [hrt,Nat.sub_self,pow_zero,one_mul] at he
    cases w with
    | nil => rw [total] at hrt; omega
    | cons e w =>
      have hh : x%2 = 1 := by
        have hp : (3^(e::w).length*x)%2 = x%2 := by rw [Nat.mul_mod,odd_pow]; omega
        have ho := oddNumerator e w
        omega
      have ha : 2*T x=3*x+1 := by rw [T,ite_eq_left hh]; omega
      rw [total] at hrt
      rw [numerator,List.length_cons,pow_succ (3:ℕ),pow_succ (2:ℕ)] at he
      have hu : 2^r*y = 3^w.length*T x + 2^(r-total w)*numerator w := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by decide)
        rw [mul_add,mul_left_comm 2 (3^_),ha,show r-total w=e by omega,he]
        ring
      obtain ⟨h₁,h₂⟩ := ih (by omega : total w ≤ r) hu
      simp only [decode,hh,ite_true,h₁,show r-total w=e by omega,h₂,and_self]

end
end IntegerRoots.Gap.Mix
