import GapPower

/-!
Exceptional starts inside a complete octave. We discard the possibility
of a very early hit, and a large gain on the erased portion of a trajectory.
-/

namespace IntegerRoots.Gap.Mix
open Finset
open scoped Classical
noncomputable section

theorem stride (x s j : ℕ) :
    decode (x+2^s*j) s = decode x s ∧
    T^[s] (x+2^s*j) = T^[s] x + 3^(oddCount x s)*j := by
  simpa only [period,pow_zero,mul_one,Nat.add_zero] using period_progression x s 0 j

theorem odd_stride (x s j : ℕ) :
    oddCount (x+2^s*j) s = oddCount x s := by
  rw [← decode_length,(stride _ _ _).1,decode_length]

theorem mod_decode (x s : ℕ) : decode x s = decode (x%2^s) s := by
  have he := stride (x%2^s) s (x/2^s)
  rw [Nat.mod_add_div] at he
  exact he.1

theorem moment (q : ℝ) (s : ℕ) :
    (∑ x ∈ range (2^s), q^(oddCount x s)) = (q+1)^s := by
  have hm : ∀ x ∈ range (2^s), oddCount x s ∈ range (s+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (oddCount_le x s))
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun x => oddCount x s) hm,add_pow]
  apply Finset.sum_congr rfl
  intro p _
  have ht := oddCount_card s 0 p
  simp only [period,pow_zero,mul_one,one_mul] at ht
  have hu (x) (hx : x ∈ (range (2^s)).filter (fun x => oddCount x s = p)) :
      q^(oddCount x s) = q^p := by rw [(mem_filter.mp hx).2]
  rw [Finset.sum_congr rfl hu,Finset.sum_const,ht,nsmul_eq_mul,one_pow,mul_one,mul_comm]

theorem octave_moment (q : ℝ) {j a : ℕ} (hj : j ≤ a) :
    (∑ i ∈ range (2^a), q^(oddCount (2^a+i) j)) = 2^(a-j)*(q+1)^j := by
  have he : 2^j * 2^(a-j) = (2:ℕ)^a := by rw [← pow_add,Nat.add_sub_of_le hj]
  rw [← he,sum_grid]
  have hu (x t : ℕ) :
      oddCount (2^j*2^(a-j)+(x+2^j*t)) j = oddCount x j := by
    rw [show 2^j*2^(a-j)+(x+2^j*t) = x+2^j*(2^(a-j)+t) by ring,odd_stride]
  simp only [hu,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_pow,
    Nat.cast_ofNat,← Finset.mul_sum,moment]

def G (x j : ℕ) : ℝ := 3^(oddCount x j) / 2^j

theorem G_pos (x j : ℕ) : 0 < G x j := by unfold G; positivity

theorem rare_gain {j a : ℕ} (hj : j ≤ a) :
    (∑ i ∈ range (2^a), if 1 < G (2^a+i) j then (1:ℝ) else 0) ≤
      2^a * (31/32:ℝ)^j := by
  have hm (x : ℕ) : (if 1 < G x j then (1:ℝ) else 0) ≤
      (Real.sqrt 3)^oddCount x j / (Real.sqrt 2)^j := by
    split
    · rename_i h
      apply le_of_sq_le_sq _ (by positivity)
      rw [one_pow,div_pow,← pow_mul,Nat.mul_comm, pow_mul,Real.sq_sqrt (by norm_num),
        ← pow_mul,Nat.mul_comm j, pow_mul,Real.sq_sqrt (by norm_num)]
      exact h.le
    positivity
  have hθ : (Real.sqrt 3+1)/(2*Real.sqrt 2) ≤ (31/32:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    have h₃ : Real.sqrt 3 ≤ (7/4:ℝ) :=
      (Real.sqrt_le_left (by positivity)).mpr (by norm_num)
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  refine (Finset.sum_le_sum (fun i _ => hm (2^a+i))).trans ?_
  rw [← Finset.sum_div,octave_moment _ hj]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hθ j)
    (by positivity))
  rw [div_pow,mul_pow,← pow_sub_mul_pow (2:ℝ) hj]
  exact le_of_eq (by field_simp)

def earlyHit (n L x : ℕ) : Prop := ∃ j ∈ range (L+1), T^[j] x = n
def crossing (s r x : ℕ) : Prop := ∃ j ∈ range r, 1 < G x (s+j)
def good (n s r x : ℕ) : Prop := ¬ earlyHit n (s+r) x ∧ ¬ crossing s r x

theorem rare_crossing {s r a : ℕ} (h : s+r ≤ a) :
    (∑ i ∈ range (2^a), if crossing s r (2^a+i) then (1:ℝ) else 0) ≤
      2^a * (32*(31/32:ℝ)^s) := by
  have hm (x) : (if crossing s r x then (1:ℝ) else 0) ≤
      ∑ j ∈ range r, if 1 < G x (s+j) then (1:ℝ) else 0 := by
    split
    · rename_i hh
      obtain ⟨j,hj,hg⟩ := hh
      apply le_trans _ (Finset.single_le_sum (fun i _ => by split <;> norm_num) hj)
      rw [ite_eq_left hg]
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  refine (Finset.sum_le_sum (fun i _ => hm (2^a+i))).trans ?_
  rw [Finset.sum_comm]
  have hj (j) (hj : j ∈ range r) : s+j ≤ a := by
    have := mem_range.mp hj
    omega
  refine (Finset.sum_le_sum (fun j hj' => rare_gain (hj j hj'))).trans ?_
  simp_rw [pow_add (31/32:ℝ)]
  rw [← Finset.mul_sum,← Finset.mul_sum,geom_sum_eq (by norm_num : (31/32:ℝ) ≠ 1)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : ((31/32:ℝ)^r-1)/(31/32-1) ≤ 32 := by
    norm_num
    linarith [show 0 ≤ (31/32:ℝ)^r by positivity]
  rw [mul_comm 32]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem one_time (n a j : ℕ) :
    (∑ i ∈ range (2^a), if T^[j] (2^a+i) = n then (1:ℝ) else 0) ≤ 2^j := by
  let S := (range (2^a)).filter (fun i => T^[j] (2^a+i) = n)
  have hi : Set.InjOn (fun i => (2^a+i)%2^j) (↑S : Set ℕ) := by
    intro i hi k hk he
    dsimp only at he
    have hw : decode (2^a+i) j = decode (2^a+k) j := by
      rw [mod_decode (2^a+i),mod_decode (2^a+k),he]
    have hu := decode_affine (2^a+i) j
    rw [(mem_filter.mp hi).2,hw,← (mem_filter.mp hk).2,decode_affine] at hu
    exact Nat.add_left_cancel (Nat.mul_left_cancel (by positivity) (Nat.add_right_cancel hu.symm))
  have hm := Finset.card_le_card_of_injOn (t:=range (2^j)) _
    (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))) hi
  rw [Finset.card_range] at hm
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hm

theorem rare_hit (n a L : ℕ) :
    (∑ i ∈ range (2^a), if earlyHit n L (2^a+i) then (1:ℝ) else 0) ≤ 2^(L+1) := by
  have hm (x) : (if earlyHit n L x then (1:ℝ) else 0) ≤
      ∑ j ∈ range (L+1), if T^[j] x = n then (1:ℝ) else 0 := by
    split
    · rename_i hh
      obtain ⟨j,hj,hg⟩ := hh
      apply le_trans _ (Finset.single_le_sum (fun i _ => by split <;> norm_num) hj)
      rw [ite_eq_left hg]
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num
  refine (Finset.sum_le_sum (fun i _ => hm (2^a+i))).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun j _ => one_time n a j)).trans ?_
  rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1)]
  norm_num

theorem rare (n : ℕ) {s r a : ℕ} (h : s+r ≤ a) :
    (∑ i ∈ range (2^a), if ¬ good n s r (2^a+i) then (1:ℝ) else 0) ≤
      2^(s+r+1)+2^a * (32*(31/32:ℝ)^s) := by
  refine le_trans ?_ (add_le_add (rare_hit n a (s+r)) (rare_crossing h))
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold good
  split_ifs <;> norm_num
  tauto

end
end IntegerRoots.Gap.Mix
