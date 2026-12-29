import GapResidues

/-!
A complete-period estimate in the original integer variable. We use
the actual odd count and endpoint of the positive shortcut map, with
no hypothesis on its orbits.
-/

namespace IntegerRoots.Gap.Mix
open RL Cuts Finset
open scoped Classical
noncomputable section

def phase (p d r : ℕ) (a : Trit d) : Trit d :=
  -(((((2:Trit (p+d))⁻¹)^r).val : ℕ) : Trit d) * a

theorem phase_lift (p d r x : ℕ) :
    lift p d (phase p d r x) =
      -(3^p * (x:Trit (p+d)) * ((2:Trit (p+d))⁻¹)^r) := by
  let u := (((2:Trit (p+d))⁻¹)^r).val
  have he (v : Trit d) : lift p d (-v) = -lift p d v := by
    have hh := lift_add p d (-v) v
    rw [neg_add_cancel,show lift p d 0 = 0 by simp [lift]] at hh
    exact eq_neg_of_add_eq_zero_left hh.symm
  have hh := lift_cast p d (u*x)
  rw [Nat.cast_mul,Nat.cast_mul] at hh
  unfold phase
  rw [neg_mul,he,hh]
  unfold u
  rw [ZMod.natCast_zmod_val]
  ring

theorem endpoint_class (d r x : ℕ) :
    ((T^[r] x : ℕ) : Trit (oddCount x r+d)) =
      offset (oddCount x r+d) (decode x r) -
        lift (oddCount x r) d (phase (oddCount x r) d r (x:Trit d)) := by
  rw [phase_lift,sub_neg_eq_add,decode_offset,add_comm _ (offset _ _)]

theorem window_sum (m p r : ℕ) (u : Trit m) (g : Trit m → ℝ) :
    ∑ w ∈ prefixBox p r with total w ≤ r, g (offset m w-u) =
      2^r * ∑ z, window (increment m) p r (z+u) * g z := by
  simp_rw [window_box,Finset.sum_mul]
  rw [Finset.sum_comm,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : total w ≤ r
  · simp only [h,true_and,← sub_eq_iff_eq_add,ite_mul,zero_mul,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2)=1 by norm_num,one_pow,one_mul]
  simp [h]

def source (d r p : ℕ) (b : Trit d → ℝ) (g : Trit (p+d) → ℝ) :=
  ∑ x ∈ range (period r d) with oddCount x r = p, b x * g (T^[r] x)

theorem period_law (d r p : ℕ) (b : Trit d → ℝ) (g : Trit (p+d) → ℝ) :
    source d r p b g =
      2^r * ∑ a, b a * ∑ z,
        window (increment (p+d)) p r (z+lift p d (phase p d r a)) * g z := by
  let h (a : Trit d) (w : List ℕ) :=
    b a * g (offset (p+d) w-lift p d (phase p d r a))
  have hs : source d r p b g =
      ∑ x ∈ range (period r d) with oddCount x r = p, h x (decode x r) := by
    apply Finset.sum_congr rfl
    intro x hx
    have hu := endpoint_class d r x
    rw [(Finset.mem_filter.mp hx).2] at hu
    unfold h
    rw [hu]
  rw [hs,decode_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  unfold h
  rw [← Finset.mul_sum,window_sum]
  ring

def budget (r d p : ℕ) :=
  3^d * cost (increment (p+d)) (lift p d) (p+d) (r+1+d)

theorem budget_nonneg (r d p : ℕ) : 0 ≤ budget r d p := by
  unfold budget
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => defect_nonneg _ _)

theorem period_bound (d r p : ℕ) {b : Trit d → ℝ} (hb : ∑ a, b a = 0)
    (hu : ∀ a, |b a| ≤ 1) {g : Trit (p+d) → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    |source d r p b g| ≤ (period r d : ℝ) * budget r d p := by
  rw [period_law,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^r)]
  have he : (∑ a, |b a|) ≤ 3^d := by
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun a _ => hu a)).trans ?_
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,
      Nat.cast_pow,Nat.cast_ofNat,mul_one,le_refl]
  rw [period,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left ((trit_test p d r (phase p d r) hb hg).trans
    (mul_le_mul_of_nonneg_right he (budget_nonneg _ _ _))) (by positivity)

private theorem hockey (r p : ℕ) :
    (∑ j ∈ range r, j.choose p) = r.choose (p+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ,ih,Nat.choose_succ_succ,add_comm]

theorem prefix_count (p : ℕ) {r K : ℕ} (hk : r ≤ K) :
    (∑ w ∈ prefixBox p K, if total w ≤ r then (1:ℕ) else 0) = r.choose p := by
  induction p generalizing r with
  | zero => rw [prefixBox,Finset.sum_singleton,total,ite_eq_left (Nat.zero_le _),Nat.choose_zero_right]
  | succ p ih =>
    rw [prefixBox_succ_sum,← hockey]
    let f := fun (e : ℕ) (w : List ℕ) => if total (e::w) ≤ r then (1:ℕ) else 0
    have hz (e : ℕ) (_ : e ∈ range K) (he : e ∉ range r) :
        (∑ w ∈ prefixBox p K, f e w) = 0 := by
      apply Finset.sum_eq_zero
      intro w _
      have hh : ¬ total (e::w) ≤ r := by
        simp only [mem_range] at he
        rw [total]
        omega
      simp only [f,hh,ite_false]
    rw [← Finset.sum_subset (range_mono hk) hz,
      ← Finset.sum_range_reflect (fun e => ∑ w ∈ prefixBox p K, f e w)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [← ih (by omega : j ≤ K)]
    apply Finset.sum_congr rfl
    intro w _
    have hb : total ((r-1-j)::w) ≤ r ↔ total w ≤ j := by rw [total]; omega
    simp only [f,hb]

theorem oddCount_card (r d p : ℕ) :
    ((range (period r d)).filter (fun x => oddCount x r = p)).card =
      3^d * r.choose p := by
  have he := decode_sum r d p (fun _ _ => (1:ℝ))
  have hh : ((prefixBox p r).filter (fun w => total w ≤ r)).card = r.choose p := by
    simpa only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
      prefix_count p (le_refl r)
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hh,Finset.card_univ,ZMod.card] at he
  exact_mod_cast he

def binom (r p : ℕ) := (r.choose p:ℝ) / 2^r

theorem binom_nonneg (r p : ℕ) : 0 ≤ binom r p := by unfold binom; positivity

theorem period_trivial (d r p : ℕ) {b : Trit d → ℝ}
    (hu : ∀ a, |b a| ≤ 1) {g : Trit (p+d) → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    |source d r p b g| ≤ (period r d : ℝ) * binom r p := by
  unfold source
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (x : ℕ) : |b x * g (T^[r] x)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hu _)).trans (hg _)
  refine (Finset.sum_le_sum (fun x _ => he x)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,oddCount_card,period,binom]
  push_cast
  exact le_of_eq (by field_simp)
theorem oddCount_le (x r : ℕ) : oddCount x r ≤ r := by
  rw [← decode_length]
  exact (length_le_total _).trans (decode_total _ _)

def imageTest (r d j x : ℕ) :=
  ((T^[r] x : ℕ) % 3^(oddCount x r+d)) + 3^(oddCount x r+d)*j

def totalBudget (r d : ℕ) := ∑ p ∈ range (r+1), min (binom r p) (budget r d p)

theorem totalBudget_nonneg (r d : ℕ) : 0 ≤ totalBudget r d :=
  Finset.sum_nonneg fun _ _ => le_min (binom_nonneg _ _) (budget_nonneg _ _ _)

theorem full_period (r d j : ℕ) {b : Trit d → ℝ} (hb : ∑ a, b a = 0)
    (hu : ∀ a, |b a| ≤ 1) {f : ℕ → ℕ → ℝ} (hf : ∀ p y, |f p y| ≤ 1) :
    |∑ x ∈ range (period r d), b x * f (oddCount x r) (imageTest r d j x)| ≤
      (period r d : ℝ) * totalBudget r d := by
  have hm : ∀ x ∈ range (period r d), oddCount x r ∈ range (r+1) :=
    fun x _ => mem_range.mpr (Nat.lt_succ_of_le (oddCount_le x r))
  rw [← Finset.sum_fiberwise_of_maps_to (g:=fun x => oddCount x r) hm,
    totalBudget,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro p _
  let g := fun z : Trit (p+d) => f p (z.val+3^(p+d)*j)
  have he : (∑ x ∈ range (period r d) with oddCount x r = p,
      b x * f (oddCount x r) (imageTest r d j x)) = source d r p b g := by
    apply Finset.sum_congr rfl
    intro x hx
    unfold imageTest g
    rw [(mem_filter.mp hx).2,ZMod.val_natCast]
  rw [he]
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (period_trivial d r p hu (fun _ => hf _ _))
    (period_bound d r p hb hu (fun _ => hf _ _))

theorem binom_moment (r : ℕ) (u : ℝ) :
    (∑ p ∈ range (r+1), u^p * binom r p) = ((u+1)/2)^r := by
  rw [div_pow,add_pow,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  rw [binom,one_pow,mul_one,mul_div_assoc]

/-- An elementary exponential lower-tail bound. -/
theorem binom_low (r : ℕ) :
    (∑ p ∈ range (r+1) with 3*p < r, binom r p) ≤ (39/40:ℝ)^r := by
  have hh : (39/40:ℝ)^r = (13/10:ℝ)^r * (((1/2:ℝ)+1)/2)^r := by
    rw [← mul_pow]
    norm_num
  rw [hh,← binom_moment,Finset.mul_sum,Finset.sum_filter]
  apply Finset.sum_le_sum
  intro p _
  split
  · rename_i h
    have hu : (2:ℝ)^p ≤ (13/10:ℝ)^r := by
      have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 13/10) h.le
      rw [pow_mul] at hh
      exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ (13/10)^3) _).trans hh
    calc
      _ = (2:ℝ)^p * ((1/2:ℝ)^p * binom r p) := by
        rw [← mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hu
        (mul_nonneg (by positivity) (binom_nonneg _ _))
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (binom_nonneg _ _))

theorem totalBudget_bound (r d : ℕ) :
    totalBudget r d ≤ (39/40:ℝ)^r +
      ∑ p ∈ range (r+1) with r ≤ 3*p, budget r d p := by
  have he := binom_low r
  refine le_trans ?_ (add_le_add he le_rfl)
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  by_cases h : 3*p < r
  · rw [ite_eq_left h,ite_eq_right (not_le_of_gt h),add_zero]
    exact min_le_left _ _
  rw [ite_eq_right h,ite_eq_left (le_of_not_gt h),zero_add]
  exact min_le_right _ _

end
end IntegerRoots.Gap.Mix
