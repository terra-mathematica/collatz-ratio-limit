import SingleTree

/-!
Terra Mathematica, 29 December 2026.
Independent statement checks: the ordinary unaccelerated map, the number
of odd departures as a finite sum, the count at height one, and two
boundedness criteria phrased over the ordinary orbits. This file does
not change the definitions in the underlying proof.
-/
namespace IntegerRoots.OrbitAudit
open RL Finset Filter Gap Gap.Mix Gap.Uniform
open scoped Classical Topology
noncomputable section

def C (n : ℕ) := if n%2 = 0 then n/2 else 3*n+1

def OrdinaryBounded : Prop := ∀ n : ℕ, 0 < n → ∃ b : ℕ, ∀ k : ℕ, C^[k] n ≤ b

theorem skip (n : ℕ) : T n = C n ∨ T n = C (C n) := by
  by_cases h : n%2 = 0
  · left
    rw [C,T,ite_eq_left h,ite_eq_right (by omega : ¬ n%2 = 1)]
  right
  have hh : n%2=1 := by omega
  rw [T,ite_eq_left hh,show C n = 3*n+1 by rw [C,ite_eq_right h],C,ite_eq_left (by omega : (3*n+1)%2=0)]

theorem shortcut_subsequence (x k : ℕ) : ∃ j : ℕ, T^[k] x = C^[j] x := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨j,hj⟩ := ih
    rw [Function.iterate_succ_apply',hj]
    rcases skip (C^[j] x) with h|h
    · exact ⟨j+1,by rw [Function.iterate_succ_apply',h]⟩
    exact ⟨j+1+1,by rw [Function.iterate_succ_apply',Function.iterate_succ_apply',h]⟩

theorem ordinary_covered (x j : ℕ) : ∃ k : ℕ,
    C^[j] x = T^[k] x ∨ C^[j] x = 2*T^[k] x := by
  induction j with
  | zero => exact ⟨0,Or.inl rfl⟩
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨k,hk|hk⟩ := ih
    · refine ⟨k+1,?_⟩
      rw [hk,Function.iterate_succ_apply',C,T]
      split <;> split <;> omega
    exact ⟨k,Or.inl (by rw [hk,C]; simp)⟩

theorem same_boundedness : OrdinaryBounded ↔ BoundedOrbits := by
  constructor
  · intro h n hn
    obtain ⟨b,hb⟩ := h n hn
    refine ⟨b,fun k => ?_⟩
    obtain ⟨j,hj⟩ := shortcut_subsequence n k
    exact hj.symm ▸ hb j
  intro h n hn
  obtain ⟨b,hb⟩ := h n hn
  refine ⟨2*b,fun j => ?_⟩
  obtain ⟨k,hk⟩ := ordinary_covered n j
  have := hb k
  omega

def p (x t : ℕ) : ℕ := ∑ i ∈ range t, (T^[i] x)%2

theorem p_eq (x t : ℕ) : p x t = oddCount x t := by
  induction t with
  | zero => simp [p,oddCount]
  | succ t ih =>
    unfold p at *
    rw [sum_range_succ,ih,odd_add,oddCount,oddCount]
    split <;> omega

/-- Literal natural-number record selector, with no bound on the date. -/
def visits (x n : ℕ) : Prop :=
  ∃ t : ℕ, T^[t] x = n ∧ ∀ i ≤ t, 3^p x i * 2^t ≤ (3:ℕ)^p x t * 2^i

theorem visits_iff (x n : ℕ) : x ∈ starts n ↔ 0 < x ∧ visits x n := by
  rw [mem_starts_record]
  simp only [← record_iff,recordAt,visits,p_eq]

theorem literal_count {n : ℕ} (hn : 0 < n) :
    M 1 n = (((Icc 1 n).filter (fun x => visits x n)).card : ℝ) := by
  have h : starts n = (Icc 1 n).filter (fun x => visits x n) := by
    ext x
    refine ⟨fun hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,((visits_iff x n).mp hx).2⟩,?_⟩
    intro hx
    obtain ⟨hi,hv⟩ := mem_filter.mp hx
    exact (visits_iff x n).mpr ⟨(mem_Icc.mp hi).1,hv⟩
  rw [count_starts hn,h]

theorem ordinary_iff_mass :
    OrdinaryBounded ↔ Tendsto (fun n : ℕ => M 1 n / (n:ℝ)) atTop (𝓝 0) :=
  same_boundedness.trans bounded_iff

theorem ordinary_iff_exit :
    OrdinaryBounded ↔ Tendsto (fun n : ℕ => R 1 n / (n:ℝ)) atTop (𝓝 0) := by
  rw [same_boundedness]
  refine ⟨exit_tiny_of_bounded,fun h => bounded_iff_watch_exit.mpr ?_⟩
  intro ε he
  filter_upwards [h.eventually (gt_mem_nhds he),eventually_gt_atTop 0] with n hn hp
  exact fun _ => (div_lt_iff₀ (by exact_mod_cast hp : (0:ℝ) < n)).mp hn

theorem ordinary_iff_one_tree :
    OrdinaryBounded ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      k*(starts (pickRoot Y)).card < pickRoot Y :=
  same_boundedness.trans bounded_iff_pick_integer

theorem ordinary_iff_pairs :
    OrdinaryBounded ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      k * (commonPairs Y).card < Y^2 :=
  same_boundedness.trans bounded_iff_commonPairs

end
end IntegerRoots.OrbitAudit
