import GapOrbit

/-! Digit densities and finite prefix operators at ordinary integer labels.
The word on the right is the first block in inverse time. -/
namespace IntegerRoots.Gap.Floor
open RL Cuts Finset
open scoped Classical
noncomputable section

def D (k x : ℕ) := digit (x:ℤ_[3]) k

def act (S : Finset (List ℕ)) (f : ℕ → ℝ) (x : ℕ) :=
  ∑ w ∈ S, if legal3 x w then gain w * f (value x w) else 0

def Period (q : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ x y, x ≡ y [MOD 3^q] → f x = f y

theorem D_period (q : ℕ) : Period q (D q) := by
  intro x y he
  unfold D digit res3
  rw [map_natCast,map_natCast,(ZMod.natCast_eq_natCast_iff x y (3^q)).mpr he]

theorem D_nonneg (q x : ℕ) : 0 ≤ D q x := by
  unfold D digit syracuse
  exact mul_nonneg (by positivity) (tsum_nonneg (atomWt_nonneg _ _))

theorem leg_iff (n : ℕ) (w : List ℕ) :
    legal3 n w ↔ 2^total w*n ≡ numerator w [MOD 3^w.length] := by
  rw [← ZMod.natCast_eq_natCast_iff, legal3,res3,map_natCast,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_ofNat,clear_offset]
  have hu : IsUnit (2 : ZMod (3^w.length)) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 (3^w.length)).mpr
      ((show Nat.Coprime 2 3 by decide).pow_right _)
  exact ⟨fun h => congrArg _ h, (hu.pow _).mul_left_cancel⟩

theorem value_equation {x : ℕ} {w : List ℕ} (h : legal3 x w) :
    2^total w*x = numerator w + 3^w.length*value x w := by
  induction w with
  | nil => simp [total,numerator,value]
  | cons e w ih =>
    have hp := ih ((labels3 _).tail _ _ h)
    rw [total,numerator,List.length_cons,pow_succ 3,pow_add,mul_comm (2^total w),
        mul_assoc,hp]
    rw [mul_add,← mul_assoc (2^(e+1)),mul_comm (2^(e+1)) (3^w.length),mul_assoc (3^w.length),← value_step h]
    ring

theorem legal_mul {d q : ℕ} {x y : ℕ} {w : List ℕ} (hl : w.length = d)
    (h : legal3 x w) :
    value x w ≡ y [MOD 3^q] ↔
      2^total w*x ≡ numerator w + 3^d*y [MOD 3^(d+q)] := by
  rw [value_equation h,hl,pow_add]
  constructor
  · intro hm
    exact (hm.mul_left' (3^d)).add_left _
  · intro hm
    exact Nat.ModEq.mul_left_cancel' (by positivity) (Nat.ModEq.add_left_cancel' _ hm)

theorem leg_back {d q : ℕ} {x y : ℕ} {w : List ℕ} (hl : w.length = d)
    (h : 2^total w*x ≡ numerator w + 3^d*y [MOD 3^(d+q)]) : legal3 x w := by
  rw [leg_iff,hl]
  have h' := Nat.ModEq.of_dvd (pow_dvd_pow 3 (show d ≤ d+q by omega)) h
  simpa [Nat.ModEq,Nat.add_mod] using h'

theorem act_period {S : Finset (List ℕ)} {f : ℕ → ℝ} {d q : ℕ}
    (hs : ∀ w ∈ S, w.length = d) (hf : Period q f) :
    Period (d+q) (act S f) := by
  intro x y he
  apply Finset.sum_congr rfl
  intro w hw
  have hl := hs w hw
  have hm := he.mul_left (2^total w)
  have hc : legal3 x w ↔ legal3 y w := by
    rw [leg_iff,leg_iff,hl]
    have h := Nat.ModEq.of_dvd (pow_dvd_pow 3 (show d ≤ d+q by omega)) hm
    exact ⟨fun hx => h.symm.trans hx,fun hy => h.trans hy⟩
  by_cases hx : legal3 x w
  · have hy := hc.mp hx
    rw [ite_eq_left hx,ite_eq_left hy]
    exact congrArg _ (hf _ _ ((legal_mul hl hx).mpr
      (hm.trans ((legal_mul hl hy).mp (Nat.ModEq.refl _)))))
  simp [hx,mt hc.mpr hx]

theorem total_app (u w : List ℕ) : total (u++w) = total u + total w := by
  induction u with
  | nil => simp [total]
  | cons e u ih => simp only [List.cons_append,total,ih]; omega

theorem num_app (u w : List ℕ) :
    numerator (u++w) = 2^total u*numerator w + 3^w.length*numerator u := by
  induction u with
  | nil => simp [total,numerator]
  | cons e u ih =>
    rw [List.cons_append,numerator,ih,List.length_append,total,numerator,pow_add,pow_add]
    ring

theorem legal_app {x : ℕ} (u w : List ℕ) :
    legal3 x (u++w) ↔ legal3 x w ∧ legal3 (value x w) u := by
  have ht : legal3 x (u++w) → legal3 x w := by
    induction u with
    | nil => exact id
    | cons e u ih => exact fun h => ih ((labels3 _).tail _ _ h)
  by_cases h : legal3 x w
  · rw [and_iff_right h,leg_iff,leg_iff,num_app,total_app,pow_add,mul_assoc,
        value_equation h,List.length_append,add_comm u.length,pow_add]
    rw [show 2^total u * (numerator w + 3^w.length * value x w)
        = 2^total u*numerator w + 3^w.length*(2^total u*value x w) by ring]
    exact ⟨fun h' => Nat.ModEq.mul_left_cancel' (by positivity)
       (Nat.ModEq.add_left_cancel' _ h'), fun h' => (h'.mul_left' _).add_left _⟩
  simp [h,mt ht h]

theorem value_app (x : ℕ) (u w : List ℕ) :
    value x (u++w) = value (value x w) u := by
  induction u with
  | nil => rfl
  | cons e u ih => simp only [List.cons_append,value,ih]

theorem gain_app (u w : List ℕ) : gain (u++w) = gain w * gain u := by
  rw [gain,gain,gain,weight,weight,weight,total_app,List.length_append,pow_add,pow_add]
  ring

theorem app_inj {a b c d : List ℕ} (h : a.length = c.length)
    (he : a ++ b = c ++ d) : a = c ∧ b = d := by
  have he' := congrArg (List.take a.length) he
  rw [List.take_left,h,List.take_left] at he'
  subst c
  exact ⟨rfl,List.append_cancel_left he⟩

def join (S U : Finset (List ℕ)) := (S ×ˢ U).image (fun p => p.2 ++ p.1)

theorem act_join {S U : Finset (List ℕ)} {b : ℕ}
    (hu : ∀ u ∈ U, u.length = b) (f : ℕ → ℝ) (x : ℕ) :
    act (join S U) f x = act S (act U f) x := by
  unfold act join
  rw [Finset.sum_image,Finset.sum_product]
  · apply Finset.sum_congr rfl
    intro w hw
    by_cases h : legal3 x w
    · rw [ite_eq_left h, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp [legal_app,h,value_app,gain_app,mul_assoc]
    simp [legal_app,h]
  · intro p hp z hz he
    obtain ⟨h₁,h₂⟩ := app_inj ((hu p.2 (Finset.mem_product.mp hp).2).trans
      (hu z.2 (Finset.mem_product.mp hz).2).symm) he
    exact Prod.ext h₂ h₁

end
end IntegerRoots.Gap.Floor
