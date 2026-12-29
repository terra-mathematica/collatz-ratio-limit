import UniformSmall

/-!
A simple packing argument for an injective shortcut trajectory.
In octave a, split the starts according to the gain after a steps.
Small gains force small and distinct outputs. Large gains are rare by
the exact fair-bit moment. Both bounds are summable after division by
2^a, hence the whole discounted orbit has a uniform positive lower bound.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

def q : ℝ := 99/100

theorem q_pos : 0 < q := by norm_num [q]
theorem q_le : q ≤ 1 := by norm_num [q]

theorem T_pos {x : ℕ} (h : 0 < x) : 0 < T x := by unfold T; split <;> omega

theorem iterate_pos {x : ℕ} (h : 0 < x) (t : ℕ) : 0 < T^[t] x := by
  induction t with
  | zero => exact h
  | succ t ih => rw [Function.iterate_succ_apply']; exact T_pos ih

theorem output_upper {a x : ℕ} (hx : x < 2^(a+1)) :
    ((T^[a] x:ℕ):ℝ) < 3*2^a*G x a := by
  let w := decode x a
  have hh := Nat.mul_lt_mul_of_pos_left (numerator_bound w)
    (show 0 < 2^(a-total w) by positivity)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (decode_total x a)] at hh
  have hu := Nat.mul_lt_mul_of_pos_left hx (show 0 < 3^w.length by positivity)
  rw [pow_succ] at hu
  have he : T^[a] x < 3*3^w.length := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^a)
    rw [decode_affine]
    change 3^w.length*x + 2^(a-total w)*numerator w < _
    linarith
  rw [G,← decode_length,← mul_div_assoc, mul_right_comm (3:ℝ) (2^a),
    mul_div_cancel_right₀ _ (by positivity)]
  exact_mod_cast he

theorem light {a : ℕ} (S : Finset ℕ) (hs : ∀ x ∈ S, x < 2^(a+1))
    (hi : Set.InjOn (T^[a]) (↑S : Set ℕ)) :
    (((S.filter (fun x => G x a < (q^a)^2)).card:ℕ):ℝ) ≤
      4*2^a*q^a := by
  let U := S.filter (fun x => G x a < (q^a)^2)
  let L : ℝ := 3*2^a*q^a
  have hL : 0 ≤ L := by unfold L q;positivity
  have hm : Set.MapsTo (T^[a]) (↑U : Set ℕ) (↑(range ⌈L⌉₊) : Set ℕ) := by
    intro x h
    obtain ⟨hx,hg⟩ := mem_filter.mp h
    have hu : (q^a)^2 ≤ q^a := by
      rw [sq]
      exact mul_le_of_le_one_left (pow_nonneg q_pos.le _) (pow_le_one₀ q_pos.le q_le)
    exact mem_range.mpr (Nat.lt_ceil.mpr ((output_upper (hs x hx)).trans
      (mul_lt_mul_of_pos_left (hg.trans_le hu) (by positivity))))
  have he := Finset.card_le_card_of_injOn _ hm
    (hi.mono (show (↑U : Set ℕ) ⊆ ↑S from fun _ h => (mem_filter.mp h).1))
  rw [Finset.card_range] at he
  have hv : (1:ℝ) ≤ 2^a*q^a := by
    rw [← mul_pow]
    exact one_le_pow₀ (by norm_num [q])
  have ht := Nat.ceil_lt_add_one hL
  change (U.card:ℝ) ≤ _
  have hv' : (U.card:ℝ) ≤ (⌈L⌉₊:ℝ) := by exact_mod_cast he
  unfold L at ht hv'
  linarith

def rootGain (x a : ℕ) : ℝ := (Real.sqrt 3)^oddCount x a / (Real.sqrt 2)^a

theorem rootGain_nonneg (x a : ℕ) : 0 ≤ rootGain x a := by unfold rootGain; positivity

theorem rootGain_sq (x a : ℕ) : (rootGain x a)^2 = G x a := by
  rw [rootGain,G,div_pow,← pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by norm_num),
    ← pow_mul,Nat.mul_comm a,pow_mul,Real.sq_sqrt (by norm_num)]

theorem square_weight (a : ℕ) :
    (∑ i ∈ range (2^a), rootGain (2^a+i) a) ≤ 2^a*q^a*q^a := by
  unfold rootGain
  rw [← Finset.sum_div,octave_moment _ (le_refl a),Nat.sub_self,pow_zero,one_mul,
    ← div_pow,← mul_pow,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by unfold q;positivity)
  have h₃ : Real.sqrt 3 ≤ (7/4:ℝ) :=
    (Real.sqrt_le_left (by positivity)).mpr (by norm_num)
  unfold q
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem heavy {a : ℕ} (S : Finset ℕ) (hs : ∀ x ∈ S, 2^a ≤ x ∧ x < 2^(a+1)) :
    (((S.filter (fun x => ¬ G x a < (q^a)^2)).card:ℕ):ℝ) ≤ 2^a*q^a := by
  let U := S.filter (fun x => ¬ G x a < (q^a)^2)
  let f := fun x => x-2^a
  have hu (x) (hx : x ∈ U) : 2^a ≤ x ∧ x < 2^(a+1) := hs _ (mem_filter.mp hx).1
  have hi : Set.InjOn f (↑U : Set ℕ) := by
    intro x hx y hy he
    have := hu x hx
    have := hu y hy
    unfold f at he
    omega
  have ht : U.image f ⊆ range (2^a) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have h := hu x hx
    rw [pow_succ] at h
    apply mem_range.mpr
    unfold f
    omega
  have hv := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=fun i => rootGain (2^a+i) a) ht (fun _ _ _ => rootGain_nonneg _ _)
  rw [Finset.sum_image hi] at hv
  apply le_of_mul_le_mul_right _ (pow_pos q_pos a)
  change (U.card:ℝ) * q^a ≤ _
  rw [← nsmul_eq_mul,← Finset.sum_const]
  refine le_trans ?_ (hv.trans (square_weight a))
  apply Finset.sum_le_sum
  intro x hx
  have he : 2^a + f x = x := Nat.add_sub_of_le (hu _ hx).1
  rw [he]
  apply le_of_sq_le_sq _ (rootGain_nonneg _ _)
  rw [rootGain_sq]
  exact le_of_not_gt (mem_filter.mp hx).2

theorem pack_octave {a : ℕ} (S : Finset ℕ) (hs : ∀ x ∈ S, 2^a ≤ x ∧ x < 2^(a+1))
    (hi : Set.InjOn (T^[a]) (↑S : Set ℕ)) :
    (S.card:ℝ) ≤ 5*2^a*q^a := by
  have hh := light S (fun x hx => (hs x hx).2) hi
  have hu := heavy S hs
  rw [← Finset.card_filter_add_card_filter_not (s:=S) (fun x => G x a < (q^a)^2),
    Nat.cast_add]
  linarith

theorem reciprocal_pack (S : Finset ℕ) (hp : ∀ x ∈ S, 0 < x)
    (hi : ∀ a : ℕ, Set.InjOn (T^[a]) (↑S : Set ℕ)) :
    ∑ x ∈ S, 1/(x:ℝ) ≤ 500 := by
  let f := Nat.log 2
  have hm : ∀ x ∈ S, f x ∈ S.image f := fun _ h => mem_image_of_mem f h
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  have hh (a) : (∑ x ∈ S with f x = a, 1/(x:ℝ)) ≤ 5*q^a := by
    let U := S.filter (fun x => f x = a)
    have hu (x) (hx : x ∈ U) : 2^a ≤ x ∧ x < 2^(a+1) :=
      (Nat.log_eq_iff (Or.inr ⟨by decide,(hp x (mem_filter.mp hx).1).ne'⟩)).mp (mem_filter.mp hx).2
    have hc := pack_octave U hu
      ((hi a).mono (show (↑U : Set ℕ) ⊆ ↑S from fun _ h => (mem_filter.mp h).1))
    have ht (x) (hx : x ∈ U) : 1/(x:ℝ) ≤ 1/(2:ℝ)^a :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hu x hx).1)
    refine (Finset.sum_le_sum ht).trans ?_
    rw [Finset.sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)
  refine (Finset.sum_le_sum (fun a _ => hh a)).trans ?_
  have hg := (hasSum_geometric_of_lt_one q_pos.le (by norm_num [q])).mul_left 5
  refine (hg.summable.sum_le_tsum _ (fun _ _ => mul_nonneg (by norm_num)
    (pow_nonneg q_pos.le _))).trans ?_
  rw [hg.tsum_eq]
  norm_num [q]

def InjectiveOrbit (x : ℕ) : Prop := Function.Injective (fun t : ℕ => T^[t] x)

theorem reciprocal_orbit {x : ℕ} (hx : 0 < x) (hi : InjectiveOrbit x) (N : ℕ) :
    (∑ t ∈ range N, 1 / ((T^[t] x : ℕ):ℝ)) ≤ 500 := by
  let f := fun t => T^[t] x
  let S := (range N).image f
  have hp (z) (hz : z ∈ S) : 0 < z := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact iterate_pos hx t
  have hu (a : ℕ) : Set.InjOn (T^[a]) (↑S : Set ℕ) := by
    intro u h₁ v h₂ he
    obtain ⟨t,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨j,_,rfl⟩ := mem_image.mp h₂
    unfold f at he
    rw [← Function.iterate_add_apply,← Function.iterate_add_apply] at he
    have hh : a+t=a+j := hi he
    rw [Nat.add_left_cancel hh]
  have hh := reciprocal_pack S hp hu
  unfold S at hh
  rw [Finset.sum_image (show Set.InjOn f (↑(range N) : Set ℕ) from fun _ _ _ _ h => hi h)] at hh
  exact hh

theorem discount_lower {x : ℕ} (hx : 0 < x) :
    Real.exp (-(1/(x:ℝ))/3) ≤ discount x := by
  have hp : (0:ℝ) < x := by exact_mod_cast hx
  have hh : Real.exp (-(1/(x:ℝ))/3) ≤ 3*(x:ℝ)/(3*x+1) := by
    rw [neg_div,Real.exp_neg,← one_div (Real.exp _)]
    refine (one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp _)).trans_eq ?_
    field_simp
    ring
  unfold discount
  split
  · exact hh
  refine hh.trans ?_
  rw [div_le_iff₀ (by positivity),one_mul]
  linarith

theorem factor_lower_sum {x : ℕ} (hx : 0 < x) (N : ℕ) :
    Real.exp (-(∑ t ∈ range N, 1 / ((T^[t] x:ℕ):ℝ))/3) ≤ factor x N := by
  induction N generalizing x with
  | zero => simp [factor]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply]
    rw [neg_add,add_div,Real.exp_add,factor,mul_comm (discount x)]
    exact mul_le_mul (ih (T_pos hx)) (discount_lower hx) (Real.exp_pos _).le
      (factor_nonneg _ _)

theorem factor_lower {x : ℕ} (hx : 0 < x) (hi : InjectiveOrbit x) (N : ℕ) :
    Real.exp (-500/3) ≤ factor x N := by
  refine le_trans ?_ (factor_lower_sum hx N)
  rw [Real.exp_le_exp]
  linarith [reciprocal_orbit hx hi N]

theorem orbit_identity {x : ℕ} (hx : 0 < x) (t : ℕ) :
    (x:ℝ) * G x t = ((T^[t] x:ℕ):ℝ) * factor x t := by
  induction t generalizing x with
  | zero => simp [G_zero,factor]
  | succ t ih =>
    have hh : (x:ℝ) * (if x%2=1 then 3/2 else 1/2) = (T x:ℝ) * discount x := by
      unfold discount
      split
      · rename_i h
        have ha : 2*T x = 3*x+1 := by rw [T,ite_eq_left h];omega
        have hr : 2*(T x:ℝ) = 3*x+1 := by exact_mod_cast ha
        field_simp
        linarith
      rename_i h
      have ha : 2*T x = x := by rw [T,ite_eq_right h];omega
      have hr : 2*(T x:ℝ) = x := by exact_mod_cast ha
      linarith
    rw [G_next,← mul_assoc,hh,mul_right_comm,ih (T_pos hx),Function.iterate_succ_apply,factor]
    ring

end
end IntegerRoots.Gap.Uniform
