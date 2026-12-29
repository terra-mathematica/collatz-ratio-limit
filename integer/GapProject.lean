import GapProgression

/-!
Project the joint law one trit at a time, keeping the total time.
A per-row bound on the RL highest-trit contrast yields a many-trit
bound with loss at most twice the number of deleted trits.
-/

namespace IntegerRoots.Gap.Mix
open Finset RL Cuts
open scoped Classical
noncomputable section

def moved {G : Type} [AddCommGroup G] [Fintype G] (f : G → ℝ) (u : G) :=
  ∑ z, |f z-f (z+u)|

theorem hist_project (n i l : ℕ) (y : Trit n) :
    (∑ x : Trit (n+1) with x.cast = y, hist (increment (n+1)) i l x) =
      hist (increment n) i l y := by
  simp_rw [hist_box _ _ (le_refl l)]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  by_cases ht : total w = l
  · simp only [ht,true_and,Finset.sum_ite_eq,Finset.mem_filter,Finset.mem_univ,true_and,
      offset_cast (by omega : n ≤ n+1)]
  simp [ht]

theorem hist_average (n i l : ℕ) (x : Trit (n+1)) :
    trAverage 3 (3^n) (hist (increment (n+1)) i l) x = hist (increment n) i l x.cast / 3 := by
  have hn : 3 * 3^n = (3:ℕ)^(n+1) := (pow_succ' _ _).symm
  have ht := sum_on_fibre hn (hist (increment (n+1)) i l) x
  rw [hist_project] at ht
  push_cast at ht
  simp only [trAverage,ht,Nat.cast_ofNat]

theorem moved_step (n i l : ℕ) (u : Trit (n+1)) :
    moved (hist (increment (n+1)) i l) u ≤
      2 * contrast (n+1) (hist (increment (n+1)) i l) +
      moved (hist (increment n) i l) (u.cast : Trit n) := by
  let f := hist (increment (n+1)) i l
  let g := hist (increment n) i l
  let H := trAverage 3 (3^n) f
  have hh : (∑ z, |H z-H (z+u)|) = moved g (u.cast : Trit n) := by
    have hu : 3 * 3^n = (3:ℕ)^(n+1) := (pow_succ' _ _).symm
    have he := sum_cast_fibre hu (fun x : Trit n => |g x-g (x+u.cast)|)
    have hd : (3:ℕ)^n ∣ 3^(n+1) := pow_dvd_pow _ (by omega)
    simp only [H,f,hist_average,ZMod.cast_add hd,← sub_div,abs_div,abs_of_pos
      (by norm_num : (0:ℝ) < 3),← Finset.sum_div]
    unfold g at he
    rw [he]
    norm_num
    unfold moved g
    ring
  have hk : (∑ z, |f (z+u)-H (z+u)|) = ∑ z, |f z - H z| :=
    Equiv.sum_comp (Equiv.addRight u) (fun z => |f z-H z|)
  change moved f u ≤ 2 * contrast (n+1) f + moved g (u.cast : Trit n)
  rw [← hh,contrast,Nat.add_sub_cancel,two_mul]
  change moved f u ≤ (∑ z, |f z-H z|) + (∑ z, |f z-H z|) + _
  nth_rw 2 [← hk]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  have hx := abs_sub_le (f z) (H z) (f (z+u))
  have hy := abs_sub_le (H z) (H (z+u)) (f (z+u))
  rw [abs_sub_comm (H (z+u))] at hy
  linarith

theorem last_shift_zero (n l : ℕ) : increment n n l = 0 := by
  have ht := ZMod.natCast_self (3^n)
  push_cast at ht
  simp only [increment,ht,zero_mul]

theorem gap_weight_le (l : ℕ) :
    (∑ j ∈ range l, (1/2:ℝ)^(l-j)) ≤ 1 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ,show l+1-l=1 by omega,pow_one]
    have he (j) (hj : j ∈ range l) : (1/2:ℝ)^(l+1-j) = (1/2:ℝ)^(l-j)*(1/2) := by
      have := Finset.mem_range.mp hj
      rw [show l+1-j=l-j+1 by omega,pow_succ]
    rw [Finset.sum_congr rfl he,← Finset.sum_mul]
    linarith

theorem moved_prefix (n l : ℕ) (u : Trit n) {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ j, moved (hist (increment n) n j) u ≤ K) :
    moved (hist (increment n) (n+1) l) u ≤ K := by
  have he (z : Trit n) : hist (increment n) (n+1) l z -
      hist (increment n) (n+1) l (z+u) =
      ∑ j ∈ range l, (1/2:ℝ)^(l-j) *
        (hist (increment n) n j z - hist (increment n) n j (z+u)) := by
    simp only [hist,last_shift_zero,sub_zero,mul_sub,Finset.sum_sub_distrib]
  unfold moved
  simp_rw [he]
  refine (Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  have h (j : ℕ) :
      (∑ z, |(1/2:ℝ)^(l-j) *
        (hist (increment n) n j z - hist (increment n) n j (z+u))|) ≤
          (1/2:ℝ)^(l-j) * K := by
    simp only [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(l-j)),← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hu j) (by positivity)
  refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_of_le_one_left hk (gap_weight_le l)

theorem moved_many (p d l a : ℕ) {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ n : ℕ, p < n → ∀ j, contrast n (hist (increment n) n j) ≤ K) :
    moved (hist (increment (p+d)) (p+d) l) (3^p*(a:Trit (p+d))) ≤ 2*d*K := by
  induction d generalizing l with
  | zero =>
    have ht := ZMod.natCast_self (3^p)
    push_cast at ht
    simp [ht,moved]
  | succ d ih =>
    let n := p+d
    have he : (((3^p*(a:Trit (n+1)) : Trit (n+1))).cast : Trit n) = 3^p*(a:Trit n) := by
      have hd : (3:ℕ)^n ∣ 3^(n+1) := pow_dvd_pow _ (by omega)
      change ZMod.castHom hd (Trit n) _ = _
      rw [map_mul,map_pow,map_ofNat,map_natCast]
    have hv := moved_step n (n+1) l (3^p*(a:Trit (n+1)))
    rw [he] at hv
    have hm := moved_prefix n l (3^p*(a:Trit n))
      (show 0 ≤ 2*(d:ℝ)*K by positivity) ih
    refine hv.trans ?_
    have ht := hu (n+1) (by unfold n;omega) l
    push_cast
    linarith

theorem defect_many (p d l : ℕ) {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ n : ℕ, p < n → ∀ j, contrast n (hist (increment n) n j) ≤ K) :
    defect (lift p d) (hist (increment (p+d)) (p+d) l) ≤ 2*d*K := by
  let f := hist (increment (p+d)) (p+d) l
  let L : ℝ := Fintype.card (Trit d)
  have hl : 0 < L := by unfold L; positivity
  have he (z) : err (lift p d) f z * L =
      ∑ a, (f z - f (z+lift p d a)) := by
    rw [err,sub_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul]
    change f z * L - L⁻¹ * _ * L = L * f z - _
    rw [mul_right_comm L⁻¹ _ L,inv_mul_cancel₀ hl.ne',one_mul,mul_comm (f z)]
  apply le_of_mul_le_mul_right _ hl
  change (∑ z, |err (lift p d) f z|) * L ≤ _
  rw [Finset.sum_mul]
  have hm (z) : |err (lift p d) f z| * L = |∑ a, (f z-f (z+lift p d a))| := by
    rw [← he,abs_mul,abs_of_pos hl]
  simp_rw [hm]
  refine (Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun a _ => moved_many p d l a.val hk hu)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact le_of_eq (mul_comm _ _)

theorem cost_many (p d L : ℕ) {K : ℝ} (hk : 0 ≤ K)
    (hu : ∀ n : ℕ, p < n → ∀ j, contrast n (hist (increment n) n j) ≤ K) :
    cost (increment (p+d)) (lift p d) (p+d) L ≤ L * (2*d*K) := by
  refine (Finset.sum_le_sum (s:=range L) (fun l _ => defect_many p d l hk hu)).trans ?_
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]

/-- Joint contrast on the top trit suffices. -/
def HighPower : Prop := ∀ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 20 ≤ n → ∀ l : ℕ,
  contrast n (hist (increment n) n l) ≤ C / ((n:ℝ)+1)^A

theorem many_power (h : HighPower) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, 20 ≤ p → ∀ d L : ℕ,
      cost (increment (p+d)) (lift p d) (p+d) L ≤ L * (2*d*(C/((p:ℝ)+1)^A)) := by
  obtain ⟨C,hc,H⟩ := h A
  refine ⟨C,hc,fun p hp d L => cost_many p d L (by positivity) ?_⟩
  intro n hn j
  refine (H n (by omega) j).trans ?_
  have hpn : (p:ℝ)+1 ≤ n+1 := by exact_mod_cast Nat.add_le_add_right hn.le 1
  exact div_le_div_of_nonneg_left hc (by positivity) (pow_le_pow_left₀ (by positivity) hpn A)

end
end IntegerRoots.Gap.Mix
