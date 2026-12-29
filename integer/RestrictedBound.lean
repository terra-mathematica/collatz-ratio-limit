import UniformRecords
import UniformSieve
import UniformError

/-! Equivalent local tests and a consequence of a hypothetical escape. -/
namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

theorem bounded_iff_count (P : ℕ → Prop) (hp : ∀ n, watch n → P n) :
    BoundedOrbits ↔ SmallOn P (fun n => M 1 n) := by
  constructor
  · intro hb ε he
    filter_upwards [no_large_roots hb he] with n hh _
    exact (le_abs_self _).trans_lt ((le_max_left _ _).trans_lt hh)
  intro h
  apply bounded_iff.mpr
  apply tiny_of_watch
  intro ε he
  filter_upwards [h ε he] with n hh hw
  exact hh (hp n hw)

theorem bounded_iff_exit (P : ℕ → Prop) (hp : ∀ n, watch n → P n) :
    BoundedOrbits ↔ SmallOn P (fun n => R 1 n) := by
  constructor
  · intro hb ε he
    filter_upwards [no_large_roots hb he] with n hh _
    exact (le_abs_self _).trans_lt ((le_max_right _ _).trans_lt hh)
  intro h
  apply bounded_iff.mpr
  apply tiny_of_watch_exit
  intro ε he
  filter_upwards [h ε he] with n hh hw
  exact hh (hp n hw)

theorem bounded_iff_pair :
    BoundedOrbits ↔ SmallOn (fun n => n%27=17 ∨ n%27=26) (fun n => M 1 n) :=
  bounded_iff_count pair (fun _ hw => hw.1)

theorem bounded_iff_watch :
    BoundedOrbits ↔ SmallOn watch (fun n => M 1 n) :=
  bounded_iff_count watch (fun _ hw => hw)

theorem bounded_iff_watch_exit :
    BoundedOrbits ↔ SmallOn watch (fun n => R 1 n) :=
  bounded_iff_exit watch (fun _ hw => hw)

theorem large_ratio {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, c*n ≤ M 1 n → |M 1 n / R 1 n - cStar| < ε := by
  filter_upwards [uniform_error (show 0 < ε*c/40 by positivity),large_implies_watch hc]
    with n H hw
  intro h
  have ha := (hw h).1
  unfold pair at ha
  have hu : n%3 ≠ 0 := by omega
  obtain ⟨hp,_,_,hm⟩ := comparison n hu zero_lt_one le_rfl
  have hl := H 1 zero_lt_one le_rfl single_one
  rw [one_mul] at hm hl
  rw [div_sub' hp.ne',mul_comm (R 1 n) cStar,abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_left (h.trans hm) he.le]

theorem escape_witness (h : ¬BoundedOrbits) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ B : ℕ,
      ∃ n : ℕ, B < n ∧ watch n ∧ c*n < M 1 n ∧ |M 1 n / R 1 n - cStar| < ε := by
  obtain ⟨c,hc,F⟩ := frequent_positive h
  refine ⟨c,hc,?_⟩
  intro ε he B
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((large_implies_watch hc).and (large_ratio hc he))
  obtain ⟨n,hn,hh⟩ := F (max B N)
  have hp : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [lt_div_iff₀ hp] at hh
  have H := hN n (by omega)
  exact ⟨n,by omega,H.1 hh.le,hh,H.2 hh.le⟩

end
end IntegerRoots.Gap.Uniform
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_pair
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_watch
#print axioms IntegerRoots.Gap.Uniform.bounded_iff_watch_exit
#print axioms IntegerRoots.Gap.Uniform.large_ratio
#print axioms IntegerRoots.Gap.Uniform.escape_witness
