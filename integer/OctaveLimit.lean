import Shallow

/-!
For a hypothetical escaping orbit, every sufficiently large interval
(Y,qY] of a fixed ratio q > 3/2 contains a record with positive relative
mass. Consequently boundedness is equivalent to small octave maxima
along an unbounded sequence, even with the threefold finite test.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

theorem escape_odd_later {x : ℕ} (hx : 0 < x) (he : Escapes x) :
    ∃ t : ℕ, 0 < T^[t] x ∧ Escapes (T^[t] x) ∧ T^[t] x % 2 = 1 ∧
      (x % 3 ≠ 0 → T^[t] x % 3 ≠ 0) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases ho : x%2=1
    · exact ⟨0,hx,he,ho,fun h => h⟩
    have hl : T x < x := by rw [T,ite_eq_right ho]; omega
    obtain ⟨t,ht,he',ho',hu⟩ := ih (T x) hl (T_pos hx) (escapes_next he)
    refine ⟨t+1,?_⟩
    rw [Function.iterate_succ_apply]
    exact ⟨ht,he',ho',fun h => hu (by rw [T,ite_eq_right ho]; omega)⟩

/-- An escaping orbit has an escaping odd unit in its own tail. -/
theorem escape_unit_later {x : ℕ} (hx : 0 < x) (he : Escapes x) :
    ∃ t : ℕ, 0 < T^[t] x ∧ Escapes (T^[t] x) ∧ T^[t] x % 2 = 1 ∧
      T^[t] x % 3 ≠ 0 := by
  obtain ⟨i,hi,he',ho,_⟩ := escape_odd_later hx he
  have hu : T (T^[i] x)%3 ≠ 0 := by rw [T,ite_eq_left ho]; omega
  obtain ⟨j,hj,hf,hp,hq⟩ := escape_odd_later (T_pos hi) (escapes_next he')
  refine ⟨j+(i+1),?_⟩
  rw [Function.iterate_add_apply,Function.iterate_succ_apply']
  exact ⟨hj,hf,hp,hq hu⟩

theorem discount_antitone (x : ℕ) : Antitone (factor x) := by
  apply antitone_nat_of_succ_le
  intro i
  induction i generalizing x with
  | zero => exact factor_le x 1
  | succ i ih =>
    conv_lhs => rw [factor]
    conv_rhs => rw [factor]
    exact mul_le_mul_of_nonneg_left (ih _) (discount_nonneg _)

theorem gain_step (x i : ℕ) : G x (i+1) ≤ G x i * (3/2) := by
  rw [G_add]
  apply mul_le_mul_of_nonneg_left _ (G_pos x i).le
  rw [G_next _ 0,G_zero,mul_one]
  split <;> norm_num

theorem gain_growth (x i : ℕ) : G x i ≤ (3/2)^i := by
  induction i with
  | zero => rw [G_zero,pow_zero]
  | succ i ih =>
    rw [pow_succ]
    exact (gain_step _ _).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem first_gain {x : ℕ} (hx : 0 < x) (he : Escapes x) {L : ℝ} (hl : 1 ≤ L) :
    ∃ t : ℕ, 0 < t ∧ within x t 1 ∧ L < G x t ∧ G x t ≤ L * (3/2) := by
  have hh := arbitrarily_high_gain hx he L
  let t := Nat.find hh
  have ht : L < G x t := Nat.find_spec hh
  have hp : 0 < t := by
    by_contra! h
    rw [show t = 0 by omega,G_zero] at ht
    exact (not_lt_of_ge hl) ht
  have hprev (j : ℕ) (hj : j < t) : G x j ≤ L :=
    le_of_not_gt (Nat.find_min hh hj)
  refine ⟨t,hp,?_,ht,?_⟩
  · intro j hj
    rw [one_mul]
    rcases eq_or_lt_of_le hj with h|h
    · rw [h]
    exact (hprev j h).trans ht.le
  have h := gain_step x (t-1)
  rw [Nat.sub_add_cancel hp] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hprev _ (by omega)) (by norm_num))

def factorFloor (x : ℕ) : ℝ := sInf (Set.range (factor x))

theorem factorFloor_pos {x : ℕ} (hx : 0 < x) (he : Escapes x) :
    0 < factorFloor x := by
  refine lt_of_lt_of_le (Real.exp_pos (-500/3))
    (le_csInf (Set.range_nonempty (factor x)) ?_)
  rintro _ ⟨t,rfl⟩
  exact factor_lower hx (injective_of_escapes he) t

theorem factorFloor_le (x t : ℕ) : factorFloor x ≤ factor x t := by
  have hb : BddBelow (Set.range (factor x)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact factor_nonneg x j
  exact csInf_le hb (Set.mem_range_self t)



/-- First crossings locate gain records in every large interval of ratio
greater than the maximal one-step increase. -/
theorem record_interval {x : ℕ} (hx : 0 < x) (he : Escapes x) (L : ℝ)
    {q : ℝ} (hq : 3/2 < q) :
    ∀ᶠ Y : ℝ in atTop, ∃ t : ℕ, 0 < t ∧ within x t 1 ∧ L < G x t ∧
      Y < ((T^[t] x : ℕ) : ℝ) ∧ ((T^[t] x : ℕ) : ℝ) ≤ q*Y := by
  let d := factorFloor x
  have hd : 0 < d := factorFloor_pos hx he
  let u := 2*q*d/3
  have hu : d < u := by unfold u; nlinarith
  have hu' : 0 < u := hd.trans hu
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := exists_lt_of_csInf_lt (Set.range_nonempty (factor x)) hu
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  let K := max ((3/2:ℝ)^j) L
  filter_upwards [eventually_gt_atTop (K*x/u), eventually_gt_atTop 0] with Y hY hY'
  have hb : K < u*Y/x := by
    rw [lt_div_iff₀ hx',mul_comm u]
    exact (div_lt_iff₀ hu').mp hY
  have hK : 1 ≤ K := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3/2)).trans (le_max_left _ _)
  obtain ⟨t,ht,hw,hg,hg'⟩ := first_gain hx he (hK.trans hb.le)
  have hK' := hb.trans hg
  have hjt : j ≤ t := by
    by_contra! h
    exact hK'.not_ge ((gain_growth x t).trans
      ((pow_le_pow_right₀ (by norm_num) h.le).trans (le_max_left _ _)))
  have ht' : factor x t ≤ u := (discount_antitone x hjt).trans hj.le
  let n := T^[t] x
  have hi : (x:ℝ)*G x t = n*factor x t := orbit_identity hx t
  refine ⟨t,ht,hw,(le_max_right _ _).trans_lt hK',?_,?_⟩
  · apply lt_of_mul_lt_mul_right _ (factor_nonneg x t)
    calc
      _ ≤ Y*u := mul_le_mul_of_nonneg_left ht' hY'.le
      _ = u*Y := mul_comm _ _
      _ < (x:ℝ)*G x t := by rw [mul_comm (x:ℝ)]; exact (div_lt_iff₀ hx').mp hg
      _ = _ := hi
  apply le_of_mul_le_mul_right _ hd
  calc
    _ ≤ (n:ℝ)*factor x t := mul_le_mul_of_nonneg_left (factorFloor_le _ _) (Nat.cast_nonneg _)
    _ = (x:ℝ)*G x t := hi.symm
    _ ≤ (x:ℝ)*(u*Y/x*(3/2)) := mul_le_mul_of_nonneg_left hg' hx'.le
    _ = _ := by unfold u; field_simp

/-- The lower bound is uniform over all sufficiently high records of x. -/
theorem record_mass {x : ℕ} (hx : 0 < x) (ho : x%2=1) (hu : x%3 ≠ 0) (he : Escapes x) :
    ∃ c : ℝ, 0 < c ∧ ∃ L : ℝ, ∀ t : ℕ, 0 < t → within x t 1 → L < G x t →
      c * ((T^[t] x : ℕ) : ℝ) < M 1 (T^[t] x) := by
  obtain ⟨b,hb,η,hη,hf⟩ := integer_floor hu
  have hd := factorFloor_pos hx he
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  refine ⟨b*factorFloor x/x,by positivity,1/η,?_⟩
  intro t ht hw hg
  have hp := G_pos x t
  have hη' : 1/G x t < η := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hη).mp hg
  have hl := hf _ (one_div_pos.mpr hp) hη'
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ hp] at hl
  have hm := hl.trans_le (insert_count hx ht ho hw)
  let n := T^[t] x
  have hi : (x:ℝ)*G x t = n*factor x t := orbit_identity hx t
  calc
    _ ≤ b*factor x t/x*(n:ℝ) := by
      have hh := factorFloor_le x t
      gcongr
    _ = b * G x t := by
      rw [div_mul_eq_mul_div,div_eq_iff hx'.ne',mul_assoc b,mul_comm (factor x t),← hi]
      ring
    _ < _ := hm



/-- The witness belongs to the given orbit. The same positive lower bound
works for every fixed ratio q > 3/2 and every ratio-limit tolerance. -/
theorem escaped_interval {x : ℕ} (hx : 0 < x) (ho : x%2=1) (hu : x%3 ≠ 0) (he : Escapes x) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : ℝ, 3/2 < q → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ Y : ℝ in atTop, ∃ t n : ℕ, T^[t] x = n ∧ recordAt x t ∧
        Y < n ∧ (n:ℝ) ≤ q*Y ∧ candidate3 n ∧ c*n < M 1 n ∧
        |M 1 n / R 1 n - cStar| < ε := by
  obtain ⟨c,hc,L,hL⟩ := record_mass hx ho hu he
  refine ⟨c,hc,?_⟩
  intro q hq ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tiny_off_candidate3 hc).and (large_ratio hc hε))
  filter_upwards [record_interval hx he L hq,eventually_ge_atTop (N:ℝ)] with Y hY hY'
  obtain ⟨t,ht,hw,hg,hl,hr⟩ := hY
  let n := T^[t] x
  have hn : N ≤ n := by exact_mod_cast (hY'.trans hl.le)
  have hm := hL t ht hw hg
  have hs : candidate3 n := by
    by_contra hf
    exact hm.not_ge ((hN n hn).1 hf).le
  exact ⟨t,n,rfl,(record_iff x t).mpr hw,hl,hr,hs,hm,(hN n hn).2 hm.le⟩

/-- On any hypothetical escaping orbit one can start the record count at
an odd unit in the same orbit and find witnesses in all large octaves. -/
theorem orbit_octaves {x : ℕ} (hx : 0 < x) (he : Escapes x) :
    ∃ j : ℕ, 0 < T^[j] x ∧ T^[j] x % 2 = 1 ∧ T^[j] x % 3 ≠ 0 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop, ∃ t n : ℕ,
        T^[t+j] x = n ∧ recordAt (T^[j] x) t ∧
        Y < n ∧ n ≤ 2*Y ∧ candidate3 n ∧ c*n < M 1 n := by
  obtain ⟨j,hj,hf,ho,hu⟩ := escape_unit_later hx he
  obtain ⟨c,hc,H⟩ := escaped_interval hj ho hu hf
  refine ⟨j,hj,ho,hu,c,hc,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (H 2 (by norm_num) 1 zero_lt_one)] with Y hY
  obtain ⟨t,n,ht,hw,hl,hr,hs,hm,_⟩ := hY
  refine ⟨t,n,?_,hw,by exact_mod_cast hl,by exact_mod_cast hr,hs,hm⟩
  rwa [Function.iterate_add_apply]

theorem escape_octaves (h : ¬ BoundedOrbits) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop, ∃ n : ℕ,
      Y < n ∧ n ≤ 2*Y ∧ candidate3 n ∧ c*n < M 1 n := by
  obtain ⟨x,hx,_,_,he⟩ := escape_unit h
  obtain ⟨_,_,_,_,c,hc,H⟩ := orbit_octaves hx he
  refine ⟨c,hc,?_⟩
  filter_upwards [H] with Y hY
  obtain ⟨_,n,_,_,hn⟩ := hY
  exact ⟨n,hn⟩

/-- Quantifier form of the zero lower limit of octave maxima. -/
theorem bounded_iff_octaves_on (P : ℕ → Prop) (hP : ∀ n : ℕ, candidate3 n → P n) :
    BoundedOrbits ↔ ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      ∀ n : ℕ, Y < n → n ≤ 2*Y → P n → M 1 n < ε*n := by
  constructor
  · intro h ε hε B
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((bounded_iff.mp h).eventually (gt_mem_nhds hε))
    refine ⟨max B N,le_max_left _ _,?_⟩
    intro n hn _ _
    have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    exact (div_lt_iff₀ hp).mp (hN n (by omega))
  intro h
  by_contra he
  obtain ⟨c,hc,H⟩ := escape_octaves he
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  obtain ⟨Y,hY,hy⟩ := h c hc N
  obtain ⟨n,hl,hr,hs,hm⟩ := hN Y hY
  exact hm.not_ge (hy n hl hr (hP n hs)).le

theorem bounded_iff_octaves :
    BoundedOrbits ↔ ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      ∀ n : ℕ, Y < n → n ≤ 2*Y → M 1 n < ε*n := by
  simpa only [true_implies] using bounded_iff_octaves_on (fun _ => True) (fun _ _ => trivial)

theorem bounded_iff_octaves_candidate3 :
    BoundedOrbits ↔ ∀ ε : ℝ, 0 < ε → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      ∀ n : ℕ, Y < n → n ≤ 2*Y → candidate3 n → M 1 n < ε*n :=
  bounded_iff_octaves_on candidate3 (fun _ h => h)



/-- The criterion over integers only, using the count of distinct starts. -/
theorem bounded_iff_integer_octaves :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      ∀ n : ℕ, Y < n → n ≤ 2*Y → candidate3 n → k*(starts n).card < n := by
  constructor
  · intro h k hk B
    obtain ⟨N,hN⟩ := bounded_iff_candidate3.mp h k hk
    exact ⟨max B N,le_max_left _ _,fun n hn _ hs => hN n (by omega) hs⟩
  intro h
  by_contra he
  obtain ⟨c,hc,H⟩ := escape_octaves he
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  have hk' : (0:ℝ) < k := (one_div_pos.mpr hc).trans hk
  obtain ⟨Y,hY,hy⟩ := h k (by exact_mod_cast hk') N
  obtain ⟨n,hl,hr,hs,hm⟩ := hN Y hY
  have hn : 0 < n := by omega
  have hu : (k:ℝ)*((starts n).card:ℝ) < n := by exact_mod_cast hy n hl hr hs
  rw [← count_starts hn,mul_comm,← lt_div_iff₀ hk',← inv_mul_eq_div,← one_div] at hu
  have hkc : 1/(k:ℝ) < c := by
    rw [div_lt_iff₀ hk',mul_comm]
    exact (div_lt_iff₀ hc).mp hk
  exact hm.not_ge (hu.le.trans (mul_le_mul_of_nonneg_right hkc.le (Nat.cast_nonneg _)))

end
end IntegerRoots.Gap.Uniform

#print axioms IntegerRoots.Gap.Uniform.escape_unit_later
#print axioms IntegerRoots.Gap.Uniform.record_interval
#print axioms IntegerRoots.Gap.Uniform.record_mass
#print axioms IntegerRoots.Gap.Uniform.escaped_interval
#print axioms IntegerRoots.Gap.Uniform.orbit_octaves
#print axioms IntegerRoots.Gap.Uniform.escape_octaves
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_octaves
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_octaves_candidate3
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_integer_octaves

