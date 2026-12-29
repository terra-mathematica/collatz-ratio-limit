import RestrictedBound
import UniformSparse

/-! A finite criterion with no 3-adic definitions in the test. The count is
    over positive starts, each counted once if the target is a gain record. -/
namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

def recordAt (x t : ℕ) : Prop :=
  ∀ i ≤ t, (3:ℕ)^(oddCount x i) * 2^t ≤ 3^(oddCount x t) * 2^i

def starts (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => ∃ t < n, T^[t] x = n ∧ recordAt x t)

theorem record_iff (x t : ℕ) : recordAt x t ↔ within x t 1 := by
  unfold recordAt within
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [one_mul,G,G,div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

theorem suffix_record {x t i : ℕ} (h : within x t 1) (hi : i ≤ t) :
    within (T^[i] x) (t-i) 1 := by
  intro j hj
  have hc := h (i+j) (by omega)
  have he := G_add x i (t-i)
  rw [Nat.add_sub_of_le hi] at he
  rw [he,G_add,one_mul] at hc
  rw [one_mul]
  exact (mul_le_mul_iff_right₀ (G_pos x i)).mp hc

theorem record_range {x n t : ℕ} (hx : 0 < x)
    (ht : T^[t] x = n) (h : within x t 1) : x ≤ n := by
  have hg := (cap_exact x t 1).mp h
  have hi := orbit_identity hx t
  rw [ht] at hi
  apply (Nat.cast_le (α:=ℝ)).mp
  calc
    _ ≤ (x:ℝ)*G x t := le_mul_of_one_le_right (Nat.cast_nonneg _) hg.2
    _ = _ := hi
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (factor_le _ _)

theorem record_time {x n t : ℕ} (hx : 0 < x)
    (ht : T^[t] x = n) (h : within x t 1) : t < n := by
  have he (j) (hj : j ≤ t) : T^[t-j] (T^[j] x) = n := by
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hj,ht]
  have hi (i j : ℕ) (hj : j ≤ t) (hij : T^[i] x = T^[j] x) : j ≤ i := by
    have H := he j hj
    rw [← hij,← Function.iterate_add_apply] at H
    have := once H ht h
    omega
  have H : #(range (t+1)) ≤ #(Icc 1 n) := by
    apply Finset.card_le_card_of_injOn (fun i => T^[i] x)
    · intro i hm
      have hh := Nat.le_of_lt_succ (mem_range.mp hm)
      exact mem_Icc.mpr ⟨iterate_pos hx i,record_range (iterate_pos hx i)
        (he i hh) (suffix_record h hh)⟩
    intro i hi' j hj' eq
    exact le_antisymm (hi j i (Nat.le_of_lt_succ (mem_range.mp hi')) eq.symm)
      (hi i j (Nat.le_of_lt_succ (mem_range.mp hj')) eq)
  rw [card_range,Nat.card_Icc] at H
  omega

theorem run_iff {e : ℕ} {h : ℝ} (hh : 0 < h) :
    e < runLength h ↔ 2^e*h ≤ 1 := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (1/h) (show (1:ℝ) < 2 by norm_num)
  have he : ∃ k : ℕ, 1 < 2^k*h := ⟨j,(div_lt_iff₀ hh).mp hj⟩
  rw [runLength,dite_eq_left he]
  constructor
  · intro hm
    exact le_of_not_gt (Nat.find_min he hm)
  intro hm
  by_contra! h'
  exact (not_lt_of_ge hm) ((Nat.find_spec he).trans_le
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h') hh.le))

theorem even_decode (e v t : ℕ) :
    decode (2^e*v) (e+t) = decode v t := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ',mul_assoc,Nat.succ_add,decode]
    simp [T,ih]

theorem gain_run (e v t : ℕ) :
    G (2^e*v) (e+t) = G v t / 2^e := by
  have h : oddCount (2^e*v) (e+t) = oddCount v t := by
    rw [← decode_length,even_decode,decode_length]
  rw [G,h,pow_add,G,div_div, mul_comm ((2:ℝ)^e)]

theorem starts_of_run {n e : ℕ} {w : List ℕ} (_hn : 0 < n)
    (hw : w ∈ words n 1) (he : e < runLength (height 1 w)) :
    T^[e+total w] (2^e * value n w) = n ∧
    within (2^e * value n w) (e+total w) 1 ∧
    decode (2^e * value n w) (e+total w) = w := by
  obtain ⟨hl,ha⟩ := (mem_words zero_lt_one le_rfl).mp hw
  have hd := even_decode e (value n w) (total w)
  rw [decode_value hl] at hd
  refine ⟨(even_run e _ _).1.trans (reaches hl).1,?_,hd⟩
  rw [cap_exact,hd,gain_run]
  refine ⟨ha,?_⟩
  have hh : height 1 w = 1/G (value n w) (total w) := by
    have h := decode_height (x:=value n w) (t:=total w)
      (by rw [decode_value hl]) 1
    rwa [decode_value hl] at h
  have hr := (run_iff (height_pos zero_lt_one w)).mp he
  rw [hh,one_div,← div_eq_mul_inv,div_le_iff₀ (G_pos _ _),one_mul] at hr
  rw [le_div_iff₀ (by positivity),one_mul]
  exact hr


theorem decode_start {n x t : ℕ} (ht : T^[t] x = n) :
    2^(t-total (decode x t))*value n (decode x t) = x := by
  have he := decode_affine x t
  rw [ht] at he
  have hw := value_affine (decode_legal ht)
  have hc := congrArg (fun z : ℕ => 2^(t-total (decode x t))*z) hw
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (decode_total x t), he,mul_add] at hc
  have ha := Nat.add_right_cancel hc
  rw [mul_left_comm] at ha
  exact (Nat.mul_left_cancel (by positivity) ha).symm

theorem run_of_start {n x t : ℕ} (ht : T^[t] x = n) (h : within x t 1) :
    decode x t ∈ words n 1 ∧
    t-total (decode x t) < runLength (height 1 (decode x t)) := by
  obtain ⟨ha,hb⟩ := (cap_exact _ _ _).mp h
  refine ⟨(mem_words zero_lt_one le_rfl).mpr ⟨decode_legal ht,ha⟩,?_⟩
  apply (run_iff (height_pos zero_lt_one _)).mpr
  rw [height,one_mul,← mul_div_assoc,← pow_add,Nat.sub_add_cancel (decode_total x t),
    div_le_iff₀ (by positivity),one_mul,decode_length]
  rw [G,le_div_iff₀ (by positivity),one_mul] at hb
  exact hb

theorem count_starts {n : ℕ} (hn : 0 < n) :
    M 1 n = ((starts n).card:ℝ) := by
  let S : Finset (Σ _ : List ℕ, ℕ) :=
    (words n 1).sigma fun w => range (runLength (height 1 w))
  let v (p : Σ _ : List ℕ, ℕ) := 2^p.2 * value n p.1
  let a (p : Σ _ : List ℕ, ℕ) := p.2 + total p.1
  have H (p) (hp : p ∈ S) : T^[a p] (v p) = n ∧ within (v p) (a p) 1 ∧
      decode (v p) (a p) = p.1 :=
    starts_of_run hn (mem_sigma.mp hp).1 (mem_range.mp (mem_sigma.mp hp).2)
  have hm : S.card = (starts n).card := by
    apply Finset.card_bij (fun p _ => v p)
    · intro p hp
      obtain ⟨ht,hc,_⟩ := H p hp
      have hl := ((mem_words zero_lt_one le_rfl).mp (mem_sigma.mp hp).1).1
      have hv : 0 < v p := Nat.mul_pos (by positivity) (value_pos hn hl)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hv,record_range hv ht hc⟩,
        a p, record_time hv ht hc,ht,(record_iff _ _).mpr hc⟩
    · intro p hp q hq he
      obtain ⟨ht,hc,hd⟩ := H p hp
      obtain ⟨ht',hc',hd'⟩ := H q hq
      change v p = v q at he
      rw [he] at ht hc hd
      have ha := le_antisymm (once ht' ht hc) (once ht ht' hc')
      rw [ha,hd'] at hd
      rcases p with ⟨w,i⟩
      rcases q with ⟨u,j⟩
      change u = w at hd
      subst u
      change i + total w = j + total w at ha
      rw [Nat.add_right_cancel ha]
    intro x hx
    obtain ⟨_,t,_,ht,hc⟩ := mem_filter.mp hx
    obtain ⟨hw,he⟩ := run_of_start ht ((record_iff _ _).mp hc)
    exact ⟨⟨decode x t,t-total (decode x t)⟩,mem_sigma.mpr ⟨hw,mem_range.mpr he⟩,decode_start ht⟩
  rw [count_runs n zero_lt_one le_rfl,← hm]
  simp [S,Finset.card_sigma]

theorem ceiling_linear {n : ℕ} (hn : 0 < n) : M 1 n ≤ n := by
  have h : starts n ⊆ Icc 1 n := filter_subset _ _
  rw [count_starts hn]
  exact_mod_cast (show (starts n).card ≤ n by simpa [Nat.card_Icc] using card_le_card h)

theorem bounded_iff_starts :
    BoundedOrbits ↔ Tendsto (fun n : ℕ => ((starts n).card:ℝ) / n) atTop (𝓝 0) := by
  rw [bounded_iff]
  apply tendsto_congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [count_starts hn]

end
end IntegerRoots.Gap.Uniform
#print axioms IntegerRoots.Gap.Uniform.count_starts
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_starts

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

/-- A version of the short test with only natural number arithmetic. -/
def candidate (n : ℕ) : Prop :=
  (n%27=17 ∨ n%27=26) ∧ ∃ x ∈ Icc 1 n,
    T^[Nat.clog 2 n] x = n ∧ recordAt x (Nat.clog 2 n)

theorem candidate_iff (n : ℕ) : candidate n ↔ watch n := by
  constructor
  · rintro ⟨hp,x,hh,ht,hr⟩
    exact ⟨hp,x,(mem_Icc.mp hh).1,ht,(record_iff _ _).mp hr⟩
  rintro ⟨hp,x,hx,ht,hc⟩
  exact ⟨hp,x,mem_Icc.mpr ⟨hx,record_range hx ht hc⟩,ht,(record_iff _ _).mpr hc⟩

theorem finite_test (P : ℕ → Prop) (hp : ∀ n, candidate n → P n) :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → P n →
      k * (starts n).card < n := by
  rw [bounded_iff_count P (fun n h => hp n ((candidate_iff n).mpr h))]
  constructor
  · intro h k hk
    have H := h (1/(k:ℝ)) (by positivity)
    apply eventually_atTop.mp
    filter_upwards [H,eventually_gt_atTop 0] with n hh hn hw
    have ha := hh hw
    rw [count_starts hn, one_div, inv_mul_eq_div,lt_div_iff₀ (by positivity),mul_comm] at ha
    exact_mod_cast ha
  intro h ε he
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  obtain ⟨N,hN⟩ := h k (by exact_mod_cast hk')
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hh hn hw
  rw [count_starts hn]
  have ha : (k:ℝ)*(starts n).card < n := by exact_mod_cast hN n hh hw
  rw [mul_comm,← lt_div_iff₀ hk'] at ha
  have hb : (1:ℝ)/k < ε := by
    rw [div_lt_iff₀ hk',mul_comm]
    exact (div_lt_iff₀ he).mp hk
  have hmul := mul_le_mul_of_nonneg_right hb.le (Nat.cast_nonneg (α:=ℝ) n)
  rw [one_div, inv_mul_eq_div] at hmul
  exact ha.trans_le hmul

/-- The only tests remaining on the right involve finite integer orbits. -/
theorem bounded_iff_candidate :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → candidate n →
      k * (starts n).card < n := finite_test candidate (fun _ h => h)

theorem bounded_iff_integer_counts :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      k * (starts n).card < n := by
  simpa only [true_implies] using finite_test (fun _ => True) (fun _ _ => trivial)

end
end IntegerRoots.Gap.Uniform
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_candidate
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_integer_counts
