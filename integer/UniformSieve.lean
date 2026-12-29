import UniformSmall
import UniformInsert
import RootSieve

/-!
Large relative counts are localized on a finite test at each root.
The witness has just ceil(log₂ n) shortcut steps and begins at a positive integer.
-/
namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

def pair (n : ℕ) := n%27=17 ∨ n%27=26

def watch (n : ℕ) := pair n ∧ ∃ x : ℕ, 0 < x ∧
  T^[Nat.clog 2 n] x = n ∧ within x (Nat.clog 2 n) 1

theorem cube_time (x t : ℕ) :
    (T^[t] x+1)^3 ≤ (2^t)^2 * (x+1)^3 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',pow_succ 2 t,mul_pow]
    have h : 2*(T (T^[t] x)+1) ≤ 3*(T^[t] x + 1) := by
      generalize T^[t] x = y
      rw [T]
      split <;> omega
    have h' := Nat.pow_le_pow_left h 3
    rw [mul_pow,mul_pow] at h'
    linarith [Nat.zero_le ((T^[t] x+1)^3)]

theorem long_time {x n t : ℕ} (he : T^[t] x = n) (hl : (x+1)^3 ≤ n) :
    Nat.clog 2 n ≤ t := by
  have hn : 0 < n := lt_of_lt_of_le (by positivity) hl
  have h := cube_time x t
  rw [he] at h
  apply Nat.clog_le_of_le_pow
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right _ hn
  calc
    n^2*n = n^3 := by ring
    _ ≤ (n+1)^3 := Nat.pow_le_pow_left (by omega) 3
    _ ≤ _ := h
    _ ≤ _ := Nat.mul_le_mul_left _ hl

theorem within_tail {x t k : ℕ} (hx : 0 < x) (h : within x t 1) (hk : k ≤ t) :
    ∃ z : ℕ, 0 < z ∧ T^[k] z = T^[t] x ∧ within z k 1 := by
  have pos (i : ℕ) : 0 < T^[i] x := by
    induction i with
    | zero => exact hx
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      rw [T]
      split <;> omega
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
  refine ⟨T^[i] x,pos i,(Function.iterate_add_apply _ _ _ _).symm,?_⟩
  intro j hj
  have hi := h (i+j) (by omega)
  rw [Nat.add_comm k i, G_add,G_add,one_mul] at hi
  rw [one_mul]
  exact (mul_le_mul_iff_right₀ (G_pos x i)).mp hi

theorem large_implies_watch {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ε*n ≤ M 1 n → watch n := by
  obtain ⟨H,h⟩ := bounded_visitor he
  filter_upwards [eventually_ge_atTop ((H+1)^3),eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (4/ε))] with n hn hp hg
  intro hm
  obtain ⟨x,hx,hb,t,ht,hc⟩ := h n hp hm
  refine ⟨?_,?_⟩
  · by_contra hn'
    have ho : outside n := by unfold pair at hn'; unfold outside; omega
    have := ceiling_bound n ho
    have hh := (div_lt_iff₀ he).mp hg
    nlinarith
  · have hi := long_time ht ((Nat.pow_le_pow_left (Nat.succ_le_succ hb) 3).trans hn)
    have hh := within_tail hx hc hi
    rwa [ht] at hh

/-- A restricted sublinear estimate, with the normalization left explicit. -/
def SmallOn (P : ℕ → Prop) (F : ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, P n → F n < ε*n

theorem tiny_of_watch (hs : SmallOn watch (fun n => M 1 n)) :
    Tendsto (fun n : ℕ => M 1 n / (n:ℝ)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [large_implies_watch he,hs ε he,eventually_gt_atTop 0] with n hh h hn
  have hp : 0 ≤ M 1 n := by
    rw [count_runs n zero_lt_one le_rfl]
    positivity
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    abs_of_nonneg hp,div_lt_iff₀ (by positivity)]
  exact lt_of_not_ge fun hl => (h (hh hl)).not_ge hl

theorem tiny_of_watch_exit (hs : SmallOn watch (fun n => R 1 n)) :
    Tendsto (fun n : ℕ => M 1 n / (n:ℝ)) atTop (𝓝 0) := by
  apply tiny_of_watch
  intro ε he
  filter_upwards [hs (ε/40) (by positivity)] with n hn
  intro h
  have h' := h.1
  unfold pair at h'
  have hu : n%3 ≠ 0 := by omega
  have hm := (comparison n hu zero_lt_one le_rfl).2.2.2
  linarith [hn h]

end
end IntegerRoots.Gap.Uniform
#print axioms IntegerRoots.Gap.Uniform.large_implies_watch
#print axioms IntegerRoots.Gap.Uniform.tiny_of_watch
#print axioms IntegerRoots.Gap.Uniform.tiny_of_watch_exit
