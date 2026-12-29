import GapOctaves

/-!
The geometric-gap deletion estimate at fixed modulus. Everything here
is finite. The same modulus, averaging subgroup and first p trits are
retained throughout all d deletions. The final estimate for the weighted
histogram of p gaps in r bits costs at most 3^d.
-/

namespace IntegerRoots.Gap.Mix
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G]

/-- Joint probability mass on total time and offset. The newest gap
ending at date l adds kick i l after i earlier gaps. -/
def hist (kick : ℕ → ℕ → G) : ℕ → ℕ → G → ℝ
  | 0, l, z => if l = 0 ∧ z = 0 then 1 else 0
  | i+1, l, z => ∑ j ∈ Finset.range l,
      (1/2:ℝ)^(l-j) * hist kick i j (z - kick i l)

variable (kick : ℕ → ℕ → G)

theorem hist_unshift (i l : ℕ) (z : G) :
    hist kick (i+1) l (z+kick i l) =
      ∑ j ∈ Finset.range l, (1/2:ℝ)^(l-j) * hist kick i j z := by
  simp only [hist,add_sub_cancel_right]

/-- Invert the geometric recursion with two adjacent time rows. -/
theorem hist_recover (i l : ℕ) (z : G) :
    hist kick i l z = 2 * hist kick (i+1) (l+1) (z+kick i (l+1))
        - hist kick (i+1) l (z+kick i l) := by
  rw [hist_unshift,hist_unshift,Finset.sum_range_succ,mul_add,Finset.mul_sum]
  have he (j) (hj : j ∈ Finset.range l) :
      2 * ((1/2:ℝ)^(l+1-j) * hist kick i j z) = (1/2:ℝ)^(l-j) * hist kick i j z := by
    have := Finset.mem_range.mp hj
    rw [show l+1-j = l-j+1 by omega,pow_succ]
    ring
  rw [Finset.sum_congr rfl he,show l+1-l=1 by omega,pow_one]
  ring

variable {I : Type} [Fintype I] (shift : I → G)

/-- Error from averaging over the given shifts. -/
def err (shift : I → G) (f : G → ℝ) (z : G) :=
  f z - (Fintype.card I : ℝ)⁻¹ * ∑ a, f (z+shift a)

theorem err_recover (i l : ℕ) (z : G) :
    err shift (hist kick i l) z =
      2 * err shift (hist kick (i+1) (l+1)) (z+kick i (l+1))
        - err shift (hist kick (i+1) l) (z+kick i l) := by
  have he (a : I) : hist kick i l (z+shift a) =
      2 * hist kick (i+1) (l+1) (z+kick i (l+1)+shift a)
        - hist kick (i+1) l (z+kick i l+shift a) := by
    rw [hist_recover,add_right_comm z (shift a),add_right_comm z (shift a)]
  unfold err
  simp_rw [he]
  rw [hist_recover,Finset.sum_sub_distrib,← Finset.mul_sum]
  ring

variable [Fintype G]

def defect (shift : I → G) (f : G → ℝ) := ∑ z, |err shift f z|

theorem defect_nonneg (f : G → ℝ) : 0 ≤ defect shift f :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem row_delete (i l : ℕ) :
    defect shift (hist kick i l) ≤ 2 * defect shift (hist kick (i+1) (l+1)) +
      defect shift (hist kick (i+1) l) := by
  have he (u : G) (f : G → ℝ) : (∑ z, |err shift f (z+u)|) = defect shift f :=
    Equiv.sum_comp (Equiv.addRight u) (fun z => |err shift f z|)
  rw [← he (kick i (l+1)) (hist kick (i+1) (l+1)), ← he (kick i l) (hist kick (i+1) l),
    Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  rw [err_recover]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]

def cost (i L : ℕ) := ∑ l ∈ Finset.range L, defect shift (hist kick i l)

theorem delete_one (i L : ℕ) :
    cost kick shift i L ≤ 3 * cost kick shift (i+1) (L+1) := by
  have hu : (∑ l ∈ Finset.range L, defect shift (hist kick (i+1) (l+1))) ≤
      cost kick shift (i+1) (L+1) := by
    rw [cost,Finset.sum_range_succ']
    exact le_add_of_nonneg_right (defect_nonneg _ _)
  have hv : (∑ l ∈ Finset.range L, defect shift (hist kick (i+1) l)) ≤
      cost kick shift (i+1) (L+1) := by
    rw [cost,Finset.sum_range_succ]
    exact le_add_of_nonneg_right (defect_nonneg _ _)
  refine (Finset.sum_le_sum (s:=Finset.range L) (fun l _ =>
    row_delete kick shift i l)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  linarith

theorem delete_many (i L d : ℕ) :
    cost kick shift i L ≤ 3^d * cost kick shift (i+d) (L+d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (delete_one kick shift _ _) (by positivity))

/-- The factor 2^(-(r-l)) supplies the final string of even bits. -/
def window (p r : ℕ) (z : G) :=
  ∑ l ∈ Finset.range (r+1), (1/2:ℝ)^(r-l) * hist kick p l z

omit [Fintype G] in
theorem window_err (p r : ℕ) (z : G) :
    err shift (window kick p r) z = ∑ l ∈ Finset.range (r+1),
      (1/2:ℝ)^(r-l) * err shift (hist kick p l) z := by
  unfold window err
  rw [Finset.sum_comm (s:=Finset.univ),Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.mul_sum]
  ring

theorem window_cost (p r : ℕ) :
    defect shift (window kick p r) ≤ cost kick shift p (r+1) := by
  unfold cost defect
  rw [Finset.sum_comm (s:=Finset.range (r+1))]
  apply Finset.sum_le_sum
  intro z _
  rw [window_err]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro l _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (1/2:ℝ)^(r-l))]
  exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

theorem window_transfer (p r d : ℕ) :
    defect shift (window kick p r) ≤ 3^d * cost kick shift (p+d) (r+1+d) :=
  (window_cost kick shift p r).trans (delete_many kick shift p (r+1) d)

/- Invariance of averaging over a translated subgroup. -/
omit [Fintype G] in
theorem coset_mean [AddCommGroup I] (hs : ∀ a b, shift (a+b) = shift a + shift b)
    (f : G → ℝ) (u : I) (z : G) :
    (∑ a, f (z + shift u + shift a)) = ∑ a, f (z + shift a) := by
  simp_rw [add_assoc, ← hs]
  exact Equiv.sum_comp (Equiv.addLeft u) (fun a => f (z+shift a))

/-- Each shift class costs one copy of the discrepancy. Any centered
weight may be used, with any bounded test of the output class. -/
theorem test_transfer [AddCommGroup I] (hs : ∀ a b, shift (a+b) = shift a + shift b)
    (f : G → ℝ) (u : I → I) {b : I → ℝ} (hb : ∑ a, b a = 0)
    {g : G → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    |∑ a, b a * ∑ z, f (z + shift (u a)) * g z| ≤
      (∑ a, |b a|) * defect shift f := by
  let h (z : G) := (Fintype.card I : ℝ)⁻¹ * ∑ a, f (z+shift a)
  have he (a : I) : (∑ z, f (z + shift (u a)) * g z) =
      (∑ z, err shift f (z + shift (u a)) * g z) + ∑ z, h z * g z := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [← add_mul,err,coset_mean shift hs,sub_add_cancel]
  have hl (a : I) :
      |∑ z, err shift f (z+shift (u a)) * g z| ≤ defect shift f := by
    have hu : (∑ z, |err shift f (z+shift (u a))|) = defect shift f :=
      Equiv.sum_comp (Equiv.addRight _) (fun z => |err shift f z|)
    rw [← hu]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    apply Finset.sum_le_sum
    intro z _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg _)
  simp_rw [he,mul_add]
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hb,zero_mul,add_zero,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro a _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hl a) (abs_nonneg _)

/-- Arithmetic specialization. The value 3^p a in the larger modulus
indexes the distinct lifts of a class modulo 3^p. -/
abbrev Trit (p : ℕ) := ZMod (3^p)

def lift (p d : ℕ) (a : Trit d) : Trit (p+d) := 3^p * (a.val : Trit (p+d))

theorem lift_cast (p d a : ℕ) :
    lift p d (a : Trit d) = 3^p * (a : Trit (p+d)) := by
  rw [lift,ZMod.val_natCast]
  have hv : (3:Trit (p+d))^(p+d) = 0 := by
    norm_cast
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _)
  have he := congrArg (fun x : ℕ => (x : Trit (p+d))) (Nat.mod_add_div a (3^d))
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he
  conv_rhs => rw [← he,mul_add,← mul_assoc,← pow_add,hv,zero_mul,add_zero]

theorem lift_add (p d : ℕ) (a b : Trit d) :
    lift p d (a+b) = lift p d a + lift p d b := by
  have he := lift_cast p d (a.val+b.val)
  rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,
    Nat.cast_add,mul_add] at he
  exact he

def increment (m i l : ℕ) : Trit m := 3^i * ((2:Trit m)⁻¹)^l

/-- The arithmetic form for the centered complete-period test.
The right side uses p+d gaps, always in modulus 3^(p+d), and its
averaging still fixes the first p trits. -/
theorem trit_test (p d r : ℕ) (u : Trit d → Trit d)
    {b : Trit d → ℝ} (hb : ∑ a, b a = 0)
    {g : Trit (p+d) → ℝ} (hg : ∀ z, |g z| ≤ 1) :
    |∑ a, b a * ∑ z, window (increment (p+d)) p r (z + lift p d (u a)) * g z| ≤
      (∑ a, |b a|) * (3^d * cost (increment (p+d)) (lift p d) (p+d) (r+1+d)) :=
  (test_transfer (lift p d) (lift_add p d) _ u hb hg).trans
    (mul_le_mul_of_nonneg_left (window_transfer _ _ _ _ _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _))

end
end IntegerRoots.Gap.Mix
