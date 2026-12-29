import MixHigh

/-!
Terra Mathematica, 29 December 2026.
Arbitrarily strong polynomial control of the unconditioned digit densities.
The offset bound and cylinder identities are both in the RL formalization.
Extensive use of OpenAI's ChatGPT 6.3.
-/
namespace IntegerRoots.Gap.Mix
open Finset Filter RL Cuts Powers
open scoped Classical Topology
noncomputable section

/-- All terminal heights may be paid at unit weight. -/
theorem front_block (A : ℕ) {C : ℝ} (hc : 0 ≤ C) (ht : taoPower (2*A+2) C)
    (n r j : ℕ) (hn : n = r+2*j) (hj : j = n/20) (hp : 0 < j) (y : ℝ)
    (S : Finset (List ℕ)) (box : Finset (Fin j → ℕ))
    (hlen : ∀ w ∈ S, w.length = r) :
    contrast n (RL.block (fun _ => 1) 0 y n r S box (pairMasks y n r j))
      ≤ rowBound A C j := by
  subst n
  let mask := pairMasks y (r+2*j) r j
  let payRow := pay (j:=j) (fun _ => 1) 0 y (r+2*j)
  let ν := fun d => killedLaw box (phaseX (r+2*j) r d) (mask d) (payRow d)
  have payRow_bound d s : |payRow d s| ≤ (1 : ℝ) := by simp [payRow, pay]
  have hν (d : ℕ) : ∑ x, |ν d x| ≤ 1 :=
    killedLaw_l1_le _ _ _ _ zero_le_one (fun _ _ => payRow_bound _ _) (pairWt_sum_le box)
  have pos : ∀ u ∈ S, 0 ≤ weight u := fun u _ => by unfold weight; positivity
  obtain ⟨hm,h₁,h₂,h₃⟩ := prefix_moments S (j := j) (r := r) (by omega) (by omega) hlen
  refine mixture_high_power (A+1) S total numerator weight (offset (r+2*j)) ν _
    zero_le_one (by positivity) (Nat.pow_le_pow_right (by decide) (by omega)) pos
    (fun _ _ => le_rfl) hm ?_ (fun i _ => clear_offset _ i)
    (short_bad_mass _ S total numerator weight pos h₁ h₂ h₃) hν ?_
  · intro i hi u hu hd hb
    exact spacing ((hlen i hi).trans (hlen u hu).symm) hd hb
  · intro d a hprim
    simpa only [one_mul] using killedLaw_coeff_le box _
      (mask d) (payRow d) a zero_le_one (fun _ _ => payRow_bound _ _)
      (ht j r d hp box a hprim)

theorem syracuse_power (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 20 ≤ n →
      contrast n (syracuse n) ≤ C/((n:ℝ)+1)^A := by
  obtain ⟨C,D,hC,hD,ht,h⟩ := powers A
  refine ⟨D,hD,?_⟩
  intro n hn
  let j := n/20
  let r := n-2*j
  have hj : j = n/20 := rfl
  have hp : 0 < j := by omega
  have he : n = r+2*j := by unfold r; omega
  have hl : Tendsto (fun y => contrast n (atoms (fun _ => 1) 0 y n))
      (𝓝[>] (0:ℝ)) (𝓝 (contrast n (syracuse n))) := by
    refine tendsto_finsetSum _ fun z _ => ?_
    exact ((fixed_word_limit n z).sub ((tendsto_finsetSum _ fun i _ =>
      fixed_word_limit n (z - (i.val : Trit n)*3^(n-1))).div_const _)).abs
  refine le_trans (le_of_tendsto hl (Eventually.of_forall fun y => ?_)) (h n j hj)
  have hs (z : Trit n) : Summable (fun w : List ℕ =>
      if w.length = n then wordMass (fun _ => 1) 0 y n w z else 0) := by
    refine Summable.of_norm_bounded (wordSum n) ?_
    intro w
    have hw : 0 ≤ weight w := by unfold weight; positivity
    simp only [wordMass,wordProb,Real.norm_eq_abs, sub_zero,mul_one]
    split
    · split <;> simp [abs_of_nonneg hw,hw]
    simp
  obtain ⟨seq, boxes, hlen, hl'⟩ := wordMass_limit (fun _ => 1) 0 y n r j he hs
  let f := fun k => RL.block (fun _ => 1) 0 y n r (seq k) (boxes k) (pairMasks y n r j)
  exact le_of_tendsto (contrast_limit f _ hl') (Eventually.of_forall fun k =>
    front_block A hC ht n r j he hj hp y _ _ (hlen k))

/-- Projection of the full offset law, obtained from the positive front. -/
theorem syracuse_cast (n : ℕ) (u : Trit n) :
    (∑ x : Trit (n+1) with x.cast = u, syracuse (n+1) x) = syracuse n u := by
  have he := tendsto_finsetSum (Finset.univ.filter fun x : Trit (n+1) =>
    (x.cast : Trit n) = u) (fun x _ => front_limit (n+1) x)
  apply tendsto_nhds_unique he
  refine (front_limit n u).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (cylinderMass_refine m3 res3 (R y) (measurable_cylinder res3_generate)
    res3_refine (front_integrable (show 0 < y from hy)) n u).symm

theorem syracuse_average (n : ℕ) (x : Trit (n+1)) :
    trAverage 3 (3^n) (syracuse (n+1)) x = syracuse n x.cast / 3 := by
  have hn : 3 * 3^n = (3:ℕ)^(n+1) := (pow_succ' _ _).symm
  have ht := sum_on_fibre hn (syracuse (n+1)) x
  rw [syracuse_cast] at ht
  push_cast at ht
  simp only [trAverage,ht,Nat.cast_ofNat]



/-- Replace a sum over an exact integer period by the sum over residues. -/
theorem sum_whole (n : ℕ) (g : Trit n → ℝ) :
    (∑ x ∈ range (3^n), g (x : Trit n)) = ∑ z, g z := by
  refine sum_bij' (fun x _ => (x : Trit n)) (fun z _ => z.val)
    (fun z _ => mem_univ _) (fun z _ => mem_range.mpr (ZMod.val_lt z))
    (fun x hx => ZMod.val_natCast_of_lt (mem_range.mp hx))
    (fun z _ => ZMod.natCast_zmod_val z) (fun _ _ => rfl)

/-- Absolute discrepancy of the digit martingale in one period. -/
theorem digit_identity (n : ℕ) :
    (∑ x ∈ range (3^(n+1)), |digit (x:ℤ_[3]) (n+1) - digit x n|) =
      3^(n+1) * contrast (n+1) (syracuse (n+1)) := by
  rw [contrast,Nat.add_sub_cancel,mul_sum, ← sum_whole]
  apply sum_congr rfl
  intro x _
  rw [digit, digit, syracuse_average, res3, res3, map_natCast, map_natCast,
    ZMod.cast_natCast (pow_dvd_pow 3 (by omega : n ≤ n+1)) x]
  conv_rhs => rw [← abs_of_nonneg (by positivity : 0 ≤ (3:ℝ)^(n+1)), ← abs_mul]
  congr 1
  rw [pow_succ]
  ring

/-- Average variation of each adjacent pair of digit densities. -/
theorem digit_power (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 20 ≤ n →
      (∑ x ∈ range (3^(n+1)), |digit (x:ℤ_[3]) (n+1) - digit x n|) ≤
        3^(n+1) * (C/((n:ℝ)+1)^A) := by
  obtain ⟨C,hC,h⟩ := syracuse_power A
  refine ⟨C,hC,?_⟩
  intro n hn
  rw [digit_identity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (h (n+1) (by omega)).trans ?_
  apply div_le_div_of_nonneg_left hC (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  push_cast
  linarith



/-- The same identity integrated over any whole number of periods with
power-of-three length. -/
theorem digit_period {n m : ℕ} (hm : n+1 ≤ m) :
    (∑ x ∈ range (3^m), |digit (x:ℤ_[3]) (n+1) - digit x n|) =
      3^m * contrast (n+1) (syracuse (n+1)) := by
  let g : Trit (n+1) → ℝ := fun z =>
    |(3:ℝ)^(n+1) * syracuse (n+1) z - (3:ℝ)^n * syracuse n z.cast|
  have hg (x : ℕ) : g (x:Trit (n+1)) = |digit (x:ℤ_[3]) (n+1) - digit x n| := by
    unfold g digit res3
    rw [map_natCast, map_natCast, ZMod.cast_natCast (pow_dvd_pow _ (by omega)) x]
  have hs : (∑ z, g z) = 3^(n+1) * contrast (n+1) (syracuse (n+1)) := by
    rw [← sum_whole, ← digit_identity]
    exact sum_congr rfl fun x _ => hg x
  have hd : (3:ℕ)^(m-(n+1)) * 3^(n+1) = 3^m := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have hu (x : ℕ) : |digit (x:ℤ_[3]) (n+1) - digit x n| = g (x:Trit m).cast := by
    rw [ZMod.cast_natCast (pow_dvd_pow _ hm), hg]
  simp_rw [hu]
  rw [sum_whole m (fun z => g z.cast), sum_cast_fibre hd, hs]
  push_cast
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hm]


/-- Variation over any window. The averaging period may be kept fixed
as the upper digit index is advanced. -/
theorem digit_span (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 20 ≤ n → ∀ m k : ℕ, n+k ≤ m →
      (∑ x ∈ range (3^m), |digit (x:ℤ_[3]) (n+k) - digit x n|) ≤
        3^m * (k * (C/((n:ℝ)+1)^A)) := by
  obtain ⟨C,hC,h⟩ := syracuse_power A
  refine ⟨C,hC,?_⟩
  intro n hn m k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hm
    have hu : contrast (n+k+1) (syracuse (n+k+1)) ≤ C/((n:ℝ)+1)^A := by
      refine (h (n+k+1) (by omega)).trans ?_
      apply div_le_div_of_nonneg_left hC (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ ∑ x ∈ range (3^m), (|digit (x:ℤ_[3]) (n+k+1) - digit x (n+k)| +
          |digit x (n+k) - digit x n|) := by
            refine sum_le_sum (fun x _ => ?_)
            exact abs_sub_le _ _ _
      _ ≤ 3^m * (C/((n:ℝ)+1)^A) + 3^m * (k * (C/((n:ℝ)+1)^A)) := by
            rw [sum_add_distrib, digit_period (show n+k+1 ≤ m by omega)]
            exact add_le_add (mul_le_mul_of_nonneg_left hu (by positivity)) (ih (by omega))
      _ = _ := by push_cast; ring

/-- The window required for the uniform digit lower bound. -/
theorem digit_window :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 20 ≤ n →
      (∑ x ∈ range (3^(2*n+2)), |digit (x:ℤ_[3]) (2*n+2) - digit x n|) ≤
        3^(2*n+2) * (C/((n:ℝ)+1)^5) := by
  obtain ⟨C,hC,h⟩ := digit_span 6
  refine ⟨2*C,by positivity,?_⟩
  intro n hn
  have hh := h n hn (2*n+2) (n+2) (by omega)
  rw [show n+(n+2) = 2*n+2 by omega] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  push_cast
  field_simp
  nlinarith [mul_nonneg hC (Nat.cast_nonneg (α := ℝ) n)]

end
end IntegerRoots.Gap.Mix

