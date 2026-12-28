import RatioLimit.Tree
import RatioLimit.Base

namespace RL
open Front
noncomputable section

/-- Admissibility repeats at distance two. -/
theorem admissible_two (z e : ℕ) : admissible z (e+2) ↔ admissible z e := by
  unfold admissible
  rw [Nat.pow_add, Nat.mul_comm (2^e) (2^2), Nat.mul_assoc]
  change (4*(2^e*z))%3 = 1 ↔ (2^e*z)%3 = 1
  omega

/-- Enumerate every rejected legal letter, with no truncation of overshoots. -/
theorem rejected_iff {Y : ℝ} {z K : ℕ} (r : TreeNode Y z K) (e : ℕ) :
    K < e ∧ admissible z e ↔ ∃ j : ℕ, e = r.cut+2*j := by
  have hp : ∀ j : ℕ, admissible z (r.cut+2*j) ∧ ¬admissible z (r.cut+2*j+1) := by
    intro j
    induction j with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      refine ⟨r.valid, ?_⟩
      have h := r.valid
      unfold admissible at h ⊢
      rw [Nat.pow_succ, Nat.mul_comm (2^r.cut) 2, Nat.mul_assoc]
      omega
    | succ j ih =>
      rw [show r.cut+2*(j+1) = r.cut+2*j+2 by omega,
          show r.cut+2*j+2+1 = r.cut+2*j+1+2 by omega,
          admissible_two, admissible_two]
      exact ih
  constructor
  · rintro ⟨he,ha⟩
    have le : r.cut ≤ e := Nat.le_of_not_gt fun h => r.first e he h ha
    let j := (e-r.cut)/2
    have hne : e ≠ r.cut+2*j+1 := fun h => (hp j).2 (h ▸ ha)
    exact ⟨j,by unfold j at *; omega⟩
  · rintro ⟨j,rfl⟩
    exact ⟨lt_of_lt_of_le r.lo (Nat.le_add_right _ _),(hp j).1⟩

/-- The normalized local term in LiveTree is the full rejected geometric
    sum over all exponents. The integrand is zero for illegal letters. -/
theorem rejected_hasSum {Y : ℝ} {z K : ℕ} (r : TreeNode Y z K) :
    HasSum (fun e : ℕ => if K < e ∧ (2^e*z)%3 = 1 then 3/(2^e*Y) else 0)
      (4 / (2^r.cut*Y)) := by
  have hinj : Function.Injective (fun j : ℕ => r.cut+2*j) := by
    intro i j h
    dsimp at h
    omega
  apply (hinj.hasSum_iff ?_).mp
  · have h := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num)
        (by norm_num)).mul_left (3/(2^r.cut*Y))
    have ht : 3/(2^r.cut*Y)*(1-1/4)⁻¹ = 4/(2^r.cut*Y) := by ring
    rw [ht] at h
    apply h.congr_fun
    intro j
    have ha := (rejected_iff r (r.cut+2*j)).mpr ⟨j,rfl⟩
    unfold admissible at ha
    dsimp
    rw [ite_eq_left ha, pow_add, pow_mul, div_pow]
    norm_num
    ring
  · intro e he
    have h : ¬(K < e ∧ (2^e*z)%3 = 1) := by
      intro h
      obtain ⟨j,hj⟩ := (rejected_iff r e).mp h
      exact he ⟨j,hj.symm⟩
    exact ite_eq_right h

/-- Pointwise weighted comparison for every real exponent at least one.
    This includes the endpoint p = 1, even if the discrepancy vanishes. -/
theorem unitTree_weight_rpow {y Φ R c p : ℝ} (h : UnitTree y Φ R) (hp : 1 ≤ p) :
    |Φ-c*R|^p / R^(p-1) ≤ (40+|c|)^(p-1)*|Φ-c*R| := by
  obtain ⟨hr,hφ,_,hc⟩ := unitTree_bounds h
  have ht : |Φ-c*R|/R ≤ 40+|c| := by
    rw [div_le_iff₀ hr]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul, abs_of_pos hφ, abs_of_pos hr]
    linarith
  have h₀ : 0 ≤ p-1 := sub_nonneg.mpr hp
  have hb := Real.rpow_le_rpow (by positivity) ht h₀
  calc
    _ = (|Φ-c*R|/R)^(p-1)*|Φ-c*R| := by
      rw [Real.div_rpow (abs_nonneg _) hr.le, div_mul_eq_mul_div]
      congr 1
      calc
        _ = |Φ-c*R|^((p-1)+1) := by rw [sub_add_cancel]
        _ = _ := by
          rw [Real.rpow_add_of_nonneg (abs_nonneg _) h₀ zero_le_one, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (abs_nonneg _)

end
end RL
