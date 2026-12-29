import FloorBase
namespace IntegerRoots.Gap.Floor
open RL Cuts Finset
open scoped Classical
noncomputable section

def atom (k x : ℕ) (w : List ℕ) : ℝ :=
  if w.length = k ∧ legal3 x w then gain w else 0

theorem atom_eq (k x : ℕ) (w : List ℕ) :
    atom k x w = 3^k * atomWt k (res3 k x) w := by
  by_cases hh : w.length = k
  · subst k
    simp [atom,atomWt,legal3,gain,eq_comm]
  simp [atom,atomWt,hh]

theorem atom_sum (k x : ℕ) : HasSum (atom k x) (D k x) := by
  have he : atom k x = fun w => 3^k * atomWt k (res3 k x) w := funext (atom_eq k x)
  rw [he]
  exact ((atomWt_sum k (res3 k x)).hasSum.mul_left (3^k))

theorem atom_pos (k x : ℕ) (w : List ℕ) : 0 ≤ atom k x w := by
  rw [atom_eq]
  exact mul_nonneg (by positivity) (atomWt_nonneg _ _ _)

theorem weight_mass (n : ℕ) : ∑' w, wordProb n w = 1 := by
  induction n with
  | zero =>
    rw [tsum_eq_single []]
    · simp [wordProb,weight,total]
    · intro w hw
      simp [wordProb,hw]
  | succ n ih =>
    have he (w : List ℕ) : (∑' e, wordProb (n+1) (e::w)) = wordProb n w := by
      have hh (e : ℕ) : wordProb (n+1) (e::w) = prob e * wordProb n w := by
        simp only [wordProb,List.length_cons,Nat.succ_inj,weight,prob,total,pow_add]
        split <;> ring
      simp_rw [hh]
      rw [tsum_mul_right,prob_sum.tsum_eq,one_mul]
    rw [split_sum (wordSum (n+1))]
    simp_rw [he]
    simpa [wordProb] using ih

theorem D_mass (q : ℕ) : ∑ x ∈ range (3^q), D q x = 3^q := by
  have me (w : List ℕ) :
      ∑ x ∈ range (3^q), atom q x w = 3^q * wordProb q w := by
    by_cases h : w.length = q
    · have he (x : ℕ) (hx : x ∈ range (3^q)) :
          legal3 x w ↔ x = (offset q w).val := by
        rw [legal3,h,res3,map_natCast,← (show Function.Injective (fun z : ZMod (3^q) => z.val) from fun a b hh => by change a.val = b.val at hh; rw [← ZMod.natCast_zmod_val a,hh,ZMod.natCast_zmod_val]).eq_iff, ZMod.val_natCast,
          Nat.mod_eq_of_lt (mem_range.mp hx)]
      calc
        _ = ∑ x ∈ range (3^q), if x = (offset q w).val then gain w else 0 := by
          apply Finset.sum_congr rfl
          intro x hx
          simp [atom,h,he x hx]
        _ = _ := by
          rw [Finset.sum_ite_eq',ite_eq_left (mem_range.mpr (ZMod.val_lt _))]
          simp [wordProb,h,gain]
    simp [atom,h,wordProb]
  have hs : ∀ x ∈ range (3^q), Summable (atom q x) := fun x _ => (atom_sum q x).summable
  simp_rw [← fun x => (atom_sum q x).tsum_eq]
  rw [← Summable.tsum_finsetSum hs]
  simp_rw [me]
  rw [tsum_mul_left,weight_mass,mul_one]

/-- A finite collection of disjoint prefixes is a positive part of the full density. -/
theorem act_le {S : Finset (List ℕ)} {d : ℕ} (hs : ∀ w ∈ S, w.length = d)
    (q x : ℕ) : act S (D q) x ≤ D (d+q) x := by
  let e := fun p : (↥S × List ℕ) => p.2 ++ p.1.val
  have hi : Function.Injective e := by
    intro p z he
    have hl := congrArg List.length he
    simp only [e,List.length_append,hs p.1 p.1.property,hs z.1 z.1.property] at hl
    have hab := app_inj (Nat.add_right_cancel hl) he
    exact Prod.ext (Subtype.ext hab.2) hab.1
  let a := fun p : (↥S × List ℕ) => atom (d+q) x (e p)
  have he (w : ↥S) (u : List ℕ) :
      a (w,u) = (if legal3 x w then gain w else 0) * atom q (value x w) u := by
    have hc : u.length + d = d+q ↔ u.length = q := by omega
    simp only [a,e,atom,List.length_append,hs w w.property,hc,legal_app,gain_app]
    split_ifs <;> first | ring1 | tauto
  have ha : Summable a :=
    (atom_sum (d+q) x).summable.comp_injective hi
  have h := ha.tsum_le_tsum_of_inj e hi (fun v _ => atom_pos _ _ v) (fun _ => le_rfl)
    (atom_sum (d+q) x).summable
  rw [ha.tsum_prod,(atom_sum (d+q) x).tsum_eq] at h
  refine le_trans (le_of_eq ?_) h
  unfold act
  rw [← Finset.tsum_subtype]
  apply tsum_congr
  intro w
  simp_rw [he]
  rw [tsum_mul_left,(atom_sum _ _).tsum_eq]
  split <;> simp

/-- Each prefix hits every residue of the remaining level once per full period. -/
theorem act_mass {S : Finset (List ℕ)} {d q : ℕ} {f : ℕ → ℝ}
    (hs : ∀ w ∈ S, w.length = d) (hf : Period q f) :
    ∑ x ∈ range (3^(d+q)), act S f x =
      (3:ℝ)^d * (∑ w ∈ S, weight w) * ∑ y ∈ range (3^q), f y := by
  unfold act
  rw [Finset.sum_comm,Finset.mul_sum (s:=S),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w hw
  have hl := hs w hw
  rw [← Finset.sum_filter,← show gain w = 3^d*weight w by simp [gain,hl],Finset.mul_sum]
  let g := fun x => value x w % 3^q
  apply Finset.sum_bij (fun x _ => g x)
  · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ (by positivity))
  · intro x hx y hy he
    obtain ⟨hlx,hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hly,hy'⟩ := Finset.mem_filter.mp hy
    have hh : value x w ≡ value y w [MOD 3^q] := he
    have hm := ((legal_mul hl hx').mp hh).trans
      ((legal_mul hl hy').mp (Nat.ModEq.refl _)).symm
    have hc : Nat.Coprime (3^(d+q)) (2^total w) :=
      ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
    exact (Nat.ModEq.cancel_left_of_coprime hc hm).eq_of_lt_of_lt (mem_range.mp hlx)
      (mem_range.mp hly)
  · intro y hy
    let N := 3^(d+q)
    let z : ZMod N := (↑((2:ℕ)^total w) : ZMod N)⁻¹ * ↑(numerator w + 3^d*y)
    have hz : 2^total w*z.val ≡ numerator w + 3^d*y [MOD 3^(d+q)] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,ZMod.natCast_zmod_val]
      change (↑((2:ℕ)^total w) : ZMod N) * ((↑((2:ℕ)^total w) : ZMod N)⁻¹ *
        ↑(numerator w + 3^d*y)) = _
      rw [← mul_assoc,ZMod.coe_mul_inv_eq_one _
        (((by decide : Nat.Coprime 2 3).pow_right (d+q)).pow_left (total w)),one_mul]
    have hp := leg_back hl hz
    refine ⟨z.val,Finset.mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt z),hp⟩,?_⟩
    exact Eq.trans (((legal_mul hl hp).mpr hz) : value z.val w % 3^q = y % 3^q)
      (Nat.mod_eq_of_lt (mem_range.mp hy))
  · intro x _
    exact congrArg (gain w * ·) (hf _ _ (Nat.mod_modEq _ _).symm)
end
end IntegerRoots.Gap.Floor
