import RecordCount

/-!
Two elementary finite certificates for inverse growth, followed by a
power saving at height one. No primality or orbit assumption is used.
The weights depend on the target modulo 81. A legal odd inverse child
is known modulo 81 once the target is specified modulo 243.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

def flatData : List ℕ :=
  [1,616,837,1,481,542,1,356,653,1,736,759,1,695,484,1,346,770,
   1,555,1000,1,676,412,1,301,945,1,657,720,1,478,470,1,288,571,
   1,671,754,1,665,454,1,399,919,1,559,865,1,567,409,1,303,702,
   1,530,893,1,420,495,1,334,650,1,637,711,1,517,391,1,364,981,
   1,523,912,1,722,386,1,284,904]

def tiltedData : List ℕ :=
  [1,267,428,1,202,271,1,126,324,1,434,336,1,448,202,1,114,381,
   1,224,697,1,351,132,1,88,720,1,323,294,1,183,183,1,72,217,
   1,346,360,1,448,168,1,169,563,1,210,468,1,238,141,1,83,358,
   1,183,519,1,136,217,1,105,294,1,292,306,1,223,115,1,136,716,
   1,191,556,1,446,120,1,75,719]

def wt (D : List ℕ) (n : ℕ) : ℕ := D[n%81]?.getD 0

def checkRow (D : List ℕ) (a b c K n : ℕ) : Prop :=
  1 ≤ wt D n ∧ wt D n ≤ K ∧
  a * wt D (2*n) + (if n%3=2 then b * wt D ((2*n-1)/3) else 0) ≤ c * wt D n

instance (D : List ℕ) (a b c K n : ℕ) : Decidable (checkRow D a b c K n) := by
  unfold checkRow
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem flat_certificate : ∀ i : Fin 243, checkRow flatData 25 25 34 1000 i.val := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem tilt_certificate : ∀ i : Fin 243, checkRow tiltedData 28 42 45 720 i.val := by
  decide +kernel

theorem certificate_lift {D : List ℕ} {a b c K : ℕ}
    (h : ∀ i : Fin 243, checkRow D a b c K i.val) (n : ℕ) : checkRow D a b c K n := by
  have hh : checkRow D a b c K (n%243) := h ⟨_,Nat.mod_lt n (by decide)⟩
  have h₁ : wt D (n%243) = wt D n := by
    unfold wt
    rw [Nat.mod_mod_of_dvd _ (by decide : 81 ∣ 243)]
  have h₂ : wt D (2*(n%243)) = wt D (2*n) := by
    unfold wt
    rw [show (2*(n%243))%81 = (2*n)%81 by omega]
  unfold checkRow at hh ⊢
  rw [h₁,h₂,Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 243)] at hh
  by_cases hn : n%3=2
  · have h₃ : wt D ((2*(n%243)-1)/3) = wt D ((2*n-1)/3) := by
      unfold wt
      rw [show (2*(n%243)-1)/3%81 = (2*n-1)/3%81 by omega]
    rwa [h₃] at hh
  simpa only [hn,ite_false] using hh

def Certificate (W : ℕ → ℝ) (z b K : ℝ) : Prop :=
  0 ≤ z ∧ 0 < b ∧ ∀ n : ℕ, 1 ≤ W n ∧ W n ≤ K ∧
    W (2*n) + (if n%3=2 then z*W ((2*n-1)/3) else 0) ≤ b*W n

theorem flat_weight : Certificate (fun n => (wt flatData n : ℝ)) 1 (34/25) 1000 := by
  refine ⟨by norm_num,by norm_num,fun n => ?_⟩
  obtain ⟨ha,hb,hc⟩ := certificate_lift flat_certificate n
  dsimp only
  refine ⟨by exact_mod_cast ha,by exact_mod_cast hb,?_⟩
  split
  · rename_i h
    rw [ite_eq_left h] at hc
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
    push_cast at hh
    linarith
  rename_i h
  rw [ite_eq_right h] at hc
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hh
  linarith

theorem tilted_weight : Certificate (fun n => (wt tiltedData n : ℝ)) (3/2) (45/28) 720 := by
  refine ⟨by norm_num,by norm_num,fun n => ?_⟩
  obtain ⟨ha,hb,hc⟩ := certificate_lift tilt_certificate n
  dsimp only
  refine ⟨by exact_mod_cast ha,by exact_mod_cast hb,?_⟩
  split
  · rename_i h
    rw [ite_eq_left h] at hc
    have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
    push_cast at hh
    linarith
  rename_i h
  rw [ite_eq_right h] at hc
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hh
  linarith

theorem odd_inverse {x n : ℕ} (ht : T x = n) (h : x ≠ 2*n) :
    x%2=1 ∧ n%3=2 ∧ x = (2*n-1)/3 := by
  rw [T] at ht
  split at ht <;> omega

theorem weighted_time {W : ℕ → ℝ} {z b K : ℝ} (h : Certificate W z b K)
    (n t : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, T^[t] x = n) :
    ∑ x ∈ S, z^oddCount x t ≤ b^t * W n := by
  obtain ⟨hz,hb,hw⟩ := h
  induction t generalizing S n with
  | zero =>
    have hu : S ⊆ {n} := fun x hx => mem_singleton.mpr (hs x hx)
    refine (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)).trans ?_
    simpa only [Finset.sum_singleton,oddCount,pow_zero,one_mul] using (hw n).1
  | succ t ih =>
    let P (x : ℕ) := T^[t] x = 2*n
    let A := S.filter P
    let B := S.filter fun x => ¬ P x
    have hu (x) (hx : x ∈ A) : T^[t] x = 2*n := (mem_filter.mp hx).2
    have hv (x) (hx : x ∈ B) :
        (T^[t] x)%2=1 ∧ n%3=2 ∧ T^[t] x = (2*n-1)/3 := by
      obtain ⟨hx',hh⟩ := mem_filter.mp hx
      have ht := hs x hx'
      rw [Function.iterate_succ_apply'] at ht
      exact odd_inverse ht hh
    have h₁ : ∑ x ∈ A, z^oddCount x (t+1) ≤ b^t * W (2*n) := by
      have he (x) (hx : x ∈ A) : z^oddCount x (t+1) = z^oddCount x t := by
        rw [odd_add,hu x hx]
        simp [oddCount]
      rw [Finset.sum_congr rfl he]
      exact ih _ A hu
    have h₂ : ∑ x ∈ B, z^oddCount x (t+1) ≤
        b^t * (if n%3=2 then z*W ((2*n-1)/3) else 0) := by
      split
      · have he (x) (hx : x ∈ B) : z^oddCount x (t+1) = z*z^oddCount x t := by
          rw [odd_add]
          simp only [oddCount,(hv x hx).1,ite_true,zero_add,pow_succ']
        rw [Finset.sum_congr rfl he,← Finset.mul_sum,mul_left_comm (b^t) z]
        exact mul_le_mul_of_nonneg_left (ih _ B (fun x hx => (hv x hx).2.2)) hz
      rename_i h
      have hem : B = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => h (hv x hx).2.1
      rw [hem,Finset.sum_empty,mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not S P _]
    refine (add_le_add h₁ h₂).trans ?_
    rw [← mul_add,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw n).2.2 (by positivity)

theorem one_time_flat (n t : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, T^[t] x = n) :
    (S.card:ℝ) ≤ 1000*(34/25:ℝ)^t := by
  have hh := weighted_time flat_weight n t S hs
  simp only [one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  rw [mul_comm]
  exact hh.trans (mul_le_mul_of_nonneg_left (flat_weight.2.2 n).2.1 (by positivity))

theorem record_tilt {x t : ℕ} (h : recordAt x t) :
    (9/7:ℝ)^t ≤ (3/2:ℝ)^(oddCount x t) := by
  have hh := h 0 (Nat.zero_le _)
  simp only [oddCount,pow_zero,one_mul,mul_one] at hh
  have hu : 5*t ≤ 8*oddCount x t := by
    have he := Nat.pow_le_pow_left hh 5
    rw [← pow_mul,Nat.mul_comm t,← pow_mul,Nat.mul_comm (oddCount x t),pow_mul 3] at he
    have hv := he.trans (Nat.pow_le_pow_left (by decide : 3^5 ≤ (2:ℕ)^8) _)
    rw [← pow_mul] at hv
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hv
  apply le_of_pow_le_pow_left₀ (by norm_num : (8:ℕ) ≠ 0) (by positivity)
  rw [← pow_mul,Nat.mul_comm t,pow_mul,← pow_mul _ (oddCount x t) 8]
  calc
    _ ≤ ((3/2:ℝ)^5)^t := pow_le_pow_left₀ (by positivity) (by norm_num) _
    _ ≤ _ := by
      rw [← pow_mul,Nat.mul_comm (oddCount x t)]
      exact pow_le_pow_right₀ (by norm_num) hu

theorem one_time_record (n t : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, T^[t] x = n ∧ recordAt x t) :
    (S.card:ℝ) ≤ 720*(5/4:ℝ)^t := by
  have hh := weighted_time tilted_weight n t S (fun x hx => (hs x hx).1)
  have he := Finset.sum_le_sum (s:=S) (fun x hx => record_tilt (hs x hx).2)
  rw [Finset.sum_const,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (9/7:ℝ)^t by positivity)
  refine (he.trans hh).trans ?_
  rw [mul_assoc,← mul_pow,show (5/4:ℝ)*(9/7)=45/28 by norm_num,mul_comm (720:ℝ)]
  exact mul_le_mul_of_nonneg_left (tilted_weight.2.2 n).2.1 (by positivity)

theorem upto_bound (P : ℕ → ℕ → Prop) {a b C : ℝ} (hb : 0 < b)
    (ha : a ≤ C) (hC : C+a*b ≤ C*b)
    (h : ∀ t : ℕ, ∀ S : Finset ℕ, (∀ x ∈ S, P x t) → (S.card:ℝ) ≤ a*b^t)
    (t : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, ∃ j ≤ t, P x j) :
    (S.card:ℝ) ≤ C*b^t := by
  induction t generalizing S with
  | zero =>
    have hu (x) (hx : x ∈ S) : P x 0 := by
      obtain ⟨j,hj,hp⟩ := hs x hx
      rwa [show j=0 by omega] at hp
    exact (h 0 S hu).trans (mul_le_mul_of_nonneg_right ha (by positivity))
  | succ t ih =>
    let U := S.filter fun x => P x (t+1)
    let V := S.filter fun x => ¬ P x (t+1)
    have hv (x) (hx : x ∈ V) : ∃ j ≤ t, P x j := by
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
      obtain ⟨j,hj,hp⟩ := hs x h₁
      have hh : j ≠ t+1 := by intro hh; rw [hh] at hp; contradiction
      exact ⟨j,by omega,hp⟩
    rw [← Finset.card_filter_add_card_filter_not (s:=S) (fun x => P x (t+1)),Nat.cast_add]
    refine (add_le_add (h (t+1) U (fun x hx => (mem_filter.mp hx).2)) (ih V hv)).trans ?_
    have hh := mul_le_mul_of_nonneg_right hC (pow_pos hb t).le
    rw [pow_succ]
    linarith

theorem hits_bound (n t : ℕ) (S : Finset ℕ) (hs : ∀ x ∈ S, ∃ j ≤ t, T^[j] x = n) :
    (S.card:ℝ) ≤ 4000*(34/25:ℝ)^t :=
  upto_bound (fun x j => T^[j] x = n) (by norm_num) (by norm_num : (1000:ℝ) ≤ 4000)
    (by norm_num) (one_time_flat n) t S hs

theorem record_hits_bound (n t : ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, ∃ j ≤ t, T^[j] x = n ∧ recordAt x j) :
    (S.card:ℝ) ≤ 3600*(5/4:ℝ)^t :=
  upto_bound (fun x j => T^[j] x = n ∧ recordAt x j) (by norm_num)
    (by norm_num : (720:ℝ) ≤ 3600) (by norm_num) (one_time_record n) t S hs

/-- All positive starts visiting the prescribed target by the deadline. -/
def hitsBy (n t : ℕ) :=
  (Icc 1 (2^t*n)).filter fun x => ∃ j ≤ t, T^[j] x = n

theorem deadline_range (x t : ℕ) : x ≤ 2^t*T^[t] x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have hh : x ≤ 2*T x := by unfold T;split <;> omega
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc]
    exact hh.trans (Nat.mul_le_mul_left _ (ih _))

theorem mem_hitsBy (x n t : ℕ) :
    x ∈ hitsBy n t ↔ 0 < x ∧ ∃ j ≤ t, T^[j] x = n := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp ha).1,hb⟩
  rintro ⟨hx,j,hj,he⟩
  have hh := deadline_range x j
  rw [he] at hh
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hx,hh.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) hj))⟩,j,hj,he⟩

theorem hitsBy_card (n t : ℕ) :
    ((hitsBy n t).card:ℝ) ≤ 4000*(34/25:ℝ)^t :=
  hits_bound n t _ (fun x hx => ((mem_hitsBy x n t).mp hx).2)

/-- A finite test at arbitrary depth. -/
def deep (n t : ℕ) : Prop :=
  pair n ∧ ∃ x ∈ Icc 1 n, T^[t] x = n ∧ recordAt x t

def candidate3 (n : ℕ) : Prop := deep n (3*Nat.clog 2 n)

theorem deep_shorter {n t j : ℕ} (ht : deep n t) (hj : j ≤ t) : deep n j := by
  obtain ⟨hp,x,hx,he,hc⟩ := ht
  obtain ⟨v,hv,ha,hb⟩ := within_tail (mem_Icc.mp hx).1 ((record_iff x t).mp hc) hj
  rw [he] at ha
  exact ⟨hp,v,mem_Icc.mpr ⟨hv,record_range hv ha hb⟩,ha,(record_iff _ _).mpr hb⟩

theorem candidate3_subset {n : ℕ} (h : candidate3 n) : candidate n :=
  deep_shorter h (by omega : Nat.clog 2 n ≤ 3*Nat.clog 2 n)

theorem candidate3_sparse (a : ℕ) :
    (((Ioc (2^(a-1)) (2^a)).filter candidate3).card:ℝ) ≤ 2^a*(31/32:ℝ)^a := by
  refine le_trans ?_ (watch_sparse a)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hu,h⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hu,(candidate_iff n).mp (candidate3_subset h)⟩

theorem off_deep {n t : ℕ} (hn : 0 < n) (h : ¬ deep n t) :
    M 1 n ≤ 3600*(5/4:ℝ)^(t-1) := by
  by_cases hp : pair n
  · rw [count_starts hn]
    apply record_hits_bound
    intro x hx
    obtain ⟨hu,j,_,he,hc⟩ := mem_filter.mp hx
    have hh : j < t := by
      by_contra! hle
      exact h (deep_shorter ⟨hp,x,hu,he,hc⟩ hle)
    exact ⟨j,by omega,he,hc⟩
  have ho : outside n := by unfold outside;unfold pair at hp;omega
  refine (ceiling_bound n ho).trans ?_
  have hh := one_le_pow₀ (n:=t-1) (by norm_num : (1:ℝ) ≤ 5/4)
  linarith

theorem clog_small {n : ℕ} (hn : 0 < n) :
    (2:ℝ)^(Nat.clog 2 n - 1) ≤ n := by
  have hh : (2:ℕ)^(Nat.clog 2 n - 1) ≤ n := by
    by_cases h : Nat.clog 2 n = 0
    · simpa only [h,Nat.zero_sub,pow_zero] using (show 1 ≤ n from hn)
    by_contra! h'
    have h₀ := Nat.clog_le_of_le_pow h'.le
    omega
  exact_mod_cast hh

/-- A cubic power saving off the onefold test. -/
theorem off_candidate {n : ℕ} (hn : 0 < n) (h : ¬ candidate n) :
    (M 1 n)^3 ≤ (3600:ℝ)^3 * (n:ℝ) := by
  have hm : 0 ≤ M 1 n := by rw [count_starts hn]; positivity
  refine (pow_le_pow_left₀ hm (off_deep (t:=Nat.clog 2 n) hn h) 3).trans ?_
  rw [mul_pow,← pow_mul,Nat.mul_comm (Nat.clog 2 n-1),pow_mul]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num)
    (by norm_num : (5/4:ℝ)^3 ≤ 2) _).trans (clog_small hn)) (by norm_num)

theorem off_watch {n : ℕ} (hn : 0 < n) (h : ¬ watch n) :
    (M 1 n)^3 ≤ (3600:ℝ)^3 * (n:ℝ) :=
  off_candidate hn (fun he => h ((candidate_iff n).mp he))

theorem off_candidate3_geometric {n : ℕ} (hn : 0 < n) (h : ¬ candidate3 n) :
    M 1 n ≤ 7200*(125/64:ℝ)^(Nat.clog 2 n - 1) := by
  refine (off_deep (t:=3*Nat.clog 2 n) hn h).trans ?_
  calc
    _ ≤ 3600 * (5/4:ℝ)^(3+3*(Nat.clog 2 n - 1)) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    _ ≤ _ := by
      rw [pow_add,pow_mul,← mul_assoc,show (5/4:ℝ)^3=125/64 by norm_num]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- A sublinear power bound off the threefold test. -/
theorem off_candidate3 {n : ℕ} (hn : 0 < n) (h : ¬ candidate3 n) :
    (M 1 n)^32 ≤ (7200:ℝ)^32 * (n:ℝ)^31 := by
  have hm : 0 ≤ M 1 n := by rw [count_starts hn]; positivity
  refine (pow_le_pow_left₀ hm (off_candidate3_geometric hn h) 32).trans ?_
  rw [mul_pow,← pow_mul,Nat.mul_comm (Nat.clog 2 n-1),pow_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (pow_le_pow_left₀ (by norm_num) (by norm_num : (125/64:ℝ)^32 ≤ 2^31)
    (Nat.clog 2 n - 1)).trans ?_
  rw [← pow_mul,Nat.mul_comm 31,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (clog_small hn) 31


theorem tiny_off_candidate3 {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ¬ candidate3 n → M 1 n < ε*n := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((7200:ℝ)^32 / ε^32)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hp ho
  have hh : (7200:ℝ)^32 < n*ε^32 := (div_lt_iff₀ (by positivity)).mp
    (hN.trans_le (Nat.cast_le.mpr hn))
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  by_contra! h
  have H := (pow_le_pow_left₀ (by positivity) h 32).trans (off_candidate3 hp ho)
  have hc := mul_lt_mul_of_pos_right hh (show 0 < (n:ℝ)^31 by positivity)
  rw [mul_comm (n:ℝ),mul_assoc,← pow_succ',← mul_pow] at hc
  exact (not_lt_of_ge H) hc

/-- A more selective criterion using only finite shortcut orbits. -/
theorem bounded_iff_candidate3 :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → candidate3 n →
      k * (starts n).card < n := by
  rw [bounded_iff_integer_counts]
  constructor
  · intro h k hk
    obtain ⟨N,hN⟩ := h k hk
    exact ⟨N,fun n hn _ => hN n hn⟩
  intro h k hk
  obtain ⟨N,hN⟩ := h k hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  apply eventually_atTop.mp
  filter_upwards [tiny_off_candidate3 (show (0:ℝ)<1/k by positivity),
    eventually_ge_atTop N, eventually_gt_atTop 0] with n hh hn hp
  by_cases he : candidate3 n
  · exact hN n hn he
  have H := hh he
  rw [count_starts hp,one_div, inv_mul_eq_div,lt_div_iff₀ hk',mul_comm] at H
  exact_mod_cast H

end
end IntegerRoots.Gap.Uniform

#print axioms IntegerRoots.Gap.Uniform.flat_certificate
#print axioms IntegerRoots.Gap.Uniform.tilt_certificate
#print axioms IntegerRoots.Gap.Uniform.hitsBy_card
#print axioms IntegerRoots.Gap.Uniform.mem_hitsBy
#print axioms IntegerRoots.Gap.Uniform.record_hits_bound
#print axioms IntegerRoots.Gap.Uniform.off_candidate
#print axioms IntegerRoots.Gap.Uniform.off_watch
#print axioms IntegerRoots.Gap.Uniform.candidate3_subset
#print axioms IntegerRoots.Gap.Uniform.candidate3_sparse
#print axioms IntegerRoots.Gap.Uniform.off_candidate3
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_candidate3

