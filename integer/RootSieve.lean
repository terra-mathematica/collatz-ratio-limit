import IntegerRoots

/-! Exact residue reduction for the published RL.M. The gap coded by 0 has length 1. -/
namespace IntegerRoots
open RL
open scoped Classical
noncomputable section

def outside (n : ℕ) := n%27 ≠ 17 ∧ n%27 ≠ 26

theorem single (n : ℕ) : legal3 n [0] ↔ n%3 = 2 := by
  have H := labels3 (n:ℤ_[3])
  rw [H.step 0 [] H.root, Front.admissible, digits (a:=n) (coord3_root _), pow_one]
  omega

theorem double_step (n : ℕ) : legal3 n [0,0] ↔ n%9 = 8 := by
  have H := labels3 (n:ℤ_[3])
  by_cases hn : n%3 = 2
  · have h := (single n).mpr hn
    obtain ⟨b,hb,eq⟩ := next_nat (a:=n) (coord3_root _) h
    rw [H.step 0 [0] h, Front.admissible, digits hb, pow_one]
    norm_num at eq
    omega
  · constructor
    · intro h
      exact (hn ((single n).mp (H.tail 0 [0] h))).elim
    · omega

private theorem close2 (n : ℕ) (hn : outside n) (e : ℕ) :
    ¬ legal3 n [e,0,0] := by
  intro h
  have H := labels3 (n:ℤ_[3])
  have h2 := H.tail e [0,0] h
  obtain ⟨b,hb,eb⟩ := next_nat (a:=n) (coord3_root _) (H.tail 0 [0] h2)
  obtain ⟨a,ha,ea⟩ := next_nat hb h2
  have hz : a%3 = 0 := by
    unfold outside at hn
    norm_num at eb ea
    omega
  have ht := (H.step e [0,0] h2).mp h
  rw [Front.admissible, digits ha, Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9),
    hz, mul_zero] at ht
  contradiction

private theorem h0 : height 1 [] = 1 := by simp [height, Cuts.total]
private theorem h1 : height 1 [0] = 2/3 := by rw [height_cons, h0]; norm_num
private theorem h2 : height 1 [0,0] = 4/9 := by rw [height_cons, h1]; norm_num

theorem short_support (n : ℕ) (hn : outside n) {w : List ℕ}
    (hl : legal3 n w) (hs : survives 1 w) :
    w = [] ∨ w = [0] ∨ w = [0,0] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons e w ih =>
    have h := (survives_cons 1 e w).mp hs
    rcases ih ((labels3 (n:ℤ_[3])).tail e w hl) h.1 with rfl | rfl | rfl
    · have he := (survives_step (by norm_num : (0:ℝ)<1) h.1
          (K := 1) (by rw [h0]; norm_num [RealBand]) e).mp hs
      exact Or.inr (Or.inl (by rw [show e=0 by omega]))
    · have he := (survives_step (by norm_num : (0:ℝ)<1) h.1
          (K := 1) (by rw [h1]; norm_num [RealBand]) e).mp hs
      exact Or.inr (Or.inr (by rw [show e=0 by omega]))
    · exact (close2 n hn e hl).elim

private theorem run_eq {y : ℝ} {k : ℕ} (hy : 0 < y) (hu : y ≤ 1) (hk : RealBand y k) :
    runLength y = k := by
  have ha := (runLength_band hy hu).2
  exact le_antisymm ((admissible_height hy hk _).mp
    (by linarith [ha.2])) ((admissible_height hy ha _).mp (by linarith [hk.2]))

/-- Pointwise evaluation on all but two residue classes modulo 27. -/
theorem ceiling_exact (n : ℕ) (hn : outside n) :
    M 1 n = 1 + (if n%3=2 then (1:ℝ) else 0) + (if n%9=8 then 2 else 0) := by
  let f (w : List ℕ) := if legal3 n w ∧ survives 1 w then (runLength (height 1 w):ℝ) else 0
  have hM : M 1 n = ∑' w, f w := by
    unfold M
    apply tsum_congr
    intro w
    by_cases h : legal3 n w ∧ survives 1 w
    · have h₀ : res3 w.length (n:ℤ_[3]) = offset w.length w ∧ survives 1 w := h
      exact (ite_eq_left h₀).trans (ite_eq_left h).symm
    · have h₀ : ¬(res3 w.length (n:ℤ_[3]) = offset w.length w ∧ survives 1 w) := h
      exact (ite_eq_right h₀).trans (ite_eq_right h).symm
  have hs0 : survives 1 [] := by trivial
  have hs1 : survives 1 [0] := (survives_cons _ _ _).mpr ⟨hs0,h1.le⟩
  have hs2 : survives 1 [0,0] := (survives_cons _ _ _).mpr ⟨hs1, by rw [h2]; norm_num⟩
  have r0 : runLength 1=1 := run_eq (by norm_num) le_rfl (by norm_num [RealBand])
  have r1 : runLength (2/3)=1 := run_eq (by norm_num) (by norm_num) (by norm_num [RealBand])
  have r2 : runLength (4/9)=2 := run_eq (by norm_num) (by norm_num) (by norm_num [RealBand])
  rw [hM, tsum_eq_sum (s := {[],[0],[0,0]})]
  · simp [f, (labels3 (n:ℤ_[3])).root, single, double_step, hs0, hs1, hs2, h0,h1,h2,r0,r1,r2]
    ring
  · intro w hw
    apply ite_eq_right
    intro h
    exact hw (by simpa using short_support n hn h.1 h.2)

theorem ceiling_bound (n : ℕ) (hn : outside n) : M 1 n ≤ 4 := by
  rw [ceiling_exact n hn]
  split <;> split <;> norm_num

theorem exit_bound (n : ℕ) (hn : outside n) : R 1 n ≤ 8 := by
  by_cases h : n%3 = 0
  · have hu : (n:ℤ_[3]) ∉ units3 := by
      change ¬res3 1 (n:ℤ_[3]) ≠ 0
      apply not_not.mpr
      rw [res3, map_natCast, ZMod.natCast_eq_zero_iff, pow_one]
      exact Nat.dvd_of_mod_eq_zero h
    rw [(nonunit_tree 1 hu).2]
    norm_num
  · linarith [(comparison n h (by norm_num) le_rfl).2.2.1, ceiling_bound n hn]

end
end IntegerRoots

