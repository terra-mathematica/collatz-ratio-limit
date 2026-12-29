import GapHistogram

/-!
The initial residues modulo 2^r 3^d parametrize all pairs consisting of
a compressed word and a residue modulo 3^d. This section also controls
the shift of the output period by at most one block.
-/

namespace IntegerRoots.Gap.Mix
open RL Cuts Finset
open scoped Classical
noncomputable section

def period (r d : ℕ) := 2^r * 3^d

theorem period_pos (r d : ℕ) : 0 < period r d := by unfold period; positivity

theorem decode_unique {x y r d : ℕ} (hx : x < period r d) (hy : y < period r d)
    (hw : decode x r = decode y r) (ha : (x : Trit d) = y) : x = y := by
  let c := 3^(decode y r).length
  have he (v : ℕ) (hv : decode v r = decode y r) :
      c*v + 2^(r-total (decode y r))*numerator (decode y r) ≡ 0 [MOD 2^r] := by
    unfold c
    rw [← hv,← decode_affine]
    simp [Nat.ModEq]
  have hh := Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) ((he x hw).trans (he y rfl).symm)
  have hc : Nat.Coprime (2^r) c := (by decide : Nat.Coprime 2 3).pow _ _
  have hx' := Nat.ModEq.cancel_left_of_coprime hc hh
  have hy' := (ZMod.natCast_eq_natCast_iff x y (3^d)).mp ha
  exact ((Nat.modEq_and_modEq_iff_modEq_mul
    ((by decide : Nat.Coprime 2 3).pow r d)).mp ⟨hx',hy'⟩).eq_of_lt_of_lt hx hy

theorem decode_exists {r : ℕ} {w : List ℕ} (ht : total w ≤ r) {d : ℕ} (a : Trit d) :
    ∃ x ∈ range (period r d), decode x r = w ∧ (x:Trit d) = a := by
  let c := 3^w.length
  let u := 2^(r-total w) * numerator w
  let k := -(c:ZMod (2^r))⁻¹ * (u : ZMod (2^r))
  have hc : Nat.Coprime c (2^r) := (by decide : Nat.Coprime 3 2).pow _ _
  have hp := (by decide : Nat.Coprime 2 3).pow r d
  let x := Nat.chineseRemainder hp k.val a.val
  have hx : (x.val : ZMod (2^r)) = k := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr x.property.1,ZMod.natCast_zmod_val]
  have ha : (x.val : Trit d) = a := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr x.property.2,ZMod.natCast_zmod_val]
  have hd : 2^r ∣ c*x.val+u := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_add,Nat.cast_mul,hx]
    unfold k
    rw [neg_mul,mul_neg,← mul_assoc,ZMod.coe_mul_inv_eq_one _ hc,one_mul,neg_add_cancel]
  obtain ⟨y,hy⟩ := hd
  refine ⟨x.val,mem_range.mpr (Nat.chineseRemainder_lt_mul hp _ _
    (by positivity) (by positivity)),(affine_forces ht hy.symm).1,ha⟩

theorem decode_mem (x r : ℕ) : decode x r ∈ prefixBox (oddCount x r) r := by
  have he (w : List ℕ) (e : ℕ) (hw : e ∈ w) : e < total w := by
    induction w with
    | nil => simp at hw
    | cons j w ih =>
      rw [total]
      rcases List.mem_cons.mp hw with hh|hh
      · omega
      have := ih hh
      omega
  exact mem_prefixBox.mpr ⟨decode_length x r,fun e hw =>
    (he _ e hw).trans_le (decode_total x r)⟩

theorem decode_sum (r d p : ℕ) (h : Trit d → List ℕ → ℝ) :
    ∑ x ∈ range (period r d) with oddCount x r = p, h (x:Trit d) (decode x r) =
      ∑ a, ∑ w ∈ prefixBox p r with total w ≤ r, h a w := by
  rw [← Finset.sum_product' _ _ h]
  refine Finset.sum_bij (fun x _ => ((x : Trit d),decode x r)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    have hh := decode_mem x r
    rw [(mem_filter.mp hx).2] at hh
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨hh,decode_total _ _⟩⟩
  · intro x hx y hy he
    exact decode_unique (mem_range.mp (mem_filter.mp hx).1)
      (mem_range.mp (mem_filter.mp hy).1) (congrArg Prod.snd he) (congrArg Prod.fst he)
  · rintro ⟨a,w⟩ hw
    obtain ⟨hb,ht⟩ := mem_filter.mp (mem_product.mp hw).2
    obtain ⟨x,hx,h₁,h₂⟩ := decode_exists ht a
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩,Prod.ext h₂ h₁⟩
    rw [← decode_length,h₁]
    exact (mem_prefixBox.mp hb).1

theorem period_progression (x r d j : ℕ) :
    decode (x+period r d*j) r = decode x r ∧
    T^[r] (x+period r d*j) = T^[r] x + 3^(oddCount x r+d)*j := by
  apply affine_forces (decode_total x r)
  rw [← decode_length,mul_add,decode_affine,period,pow_add]
  ring

theorem numerator_bound (w : List ℕ) :
    numerator w < 2^total w * 3^w.length := by
  induction w with
  | nil => simp [numerator,total]
  | cons e w ih =>
    rw [numerator,total,List.length_cons,pow_add _ (total w),pow_succ (3:ℕ)]
    have hh := Nat.mul_lt_mul_of_pos_left ih (show 0 < 2^(e+1) by positivity)
    have hu : 3^w.length ≤ 2^total w * 2^(e+1)*3^w.length :=
      Nat.le_mul_of_pos_left _ (by positivity)
    rw [show 2^(e+1) * (2^total w * 3^w.length) =
      2^total w * 2^(e+1)*3^w.length by ring] at hh
    rw [← Nat.mul_assoc (2^total w * 2^(e+1))]
    omega

theorem image_lt_twice {x r d : ℕ} (hx : x < period r d) :
    T^[r] x < 2 * 3^(oddCount x r+d) := by
  let w := decode x r
  have hu := Nat.mul_lt_mul_of_pos_left (numerator_bound w)
    (show 0 < 2^(r-total w) by positivity)
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (decode_total x r)] at hu
  have hv := Nat.mul_lt_mul_of_pos_left hx (show 0 < 3^w.length by positivity)
  have hz : 2^r * 3^w.length ≤ 2^r * 3^(w.length+d) := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  apply Nat.lt_of_mul_lt_mul_left (a:=2^r)
  rw [decode_affine,← decode_length]
  unfold period at hv
  change 3^w.length*x + 2^(r-total w)*numerator w < 2^r * (2*3^(w.length+d))
  rw [pow_add] at hz ⊢
  linarith

end
end IntegerRoots.Gap.Mix
