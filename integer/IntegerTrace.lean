import GapConclusion
import TraceVariation
import FloorHaar

/-!
Terra Mathematica, 29 December 2026.
Pointwise theorem for the actual observables in the public ratio-limit
formalization. The root is fixed throughout each limit. No Haar exception
and no cycle hypothesis. No statement about all orbits being bounded.
-/
namespace IntegerRoots
open RL Cuts Filter Gap
open scoped Topology
noncomputable section

/-- Canonical trace of the ternary cylinder densities, at integer roots. -/
def trace (n : ℕ) := limUnder atTop (Gap.digit n)

theorem integer_limits {n : ℕ} (hn : 0 < n) :
    Tendsto (Gap.digit n) atTop (𝓝 (trace n)) ∧
    Tendsto (fun y => R y n) (𝓝[>] (0:ℝ)) (𝓝 (trace n)) ∧
    Tendsto (fun y => y*M y n) (𝓝[>] (0:ℝ)) (𝓝 (cStar * trace n)) := by
  obtain ⟨B,hB,hR,hM⟩ := Gap.limits_unconditional hn
  rw [trace,hB.limUnder_eq]
  exact ⟨hB,hR,hM⟩

theorem integer_trace_floor :
    ∃ b : ℝ, 0 < b ∧ ∀ n : ℕ, n%3 ≠ 0 → b ≤ trace n := by
  obtain ⟨b,hb,h⟩ := Gap.Floor.uniform_digit_floor
  refine ⟨b,hb,?_⟩
  intro n hn
  exact ge_of_tendsto (integer_limits (by omega : 0 < n)).1 (h.mono fun _ hk => hk n hn)

theorem integer_trace_pos {n : ℕ} (hn : n%3 ≠ 0) : 0 < trace n := by
  obtain ⟨_,hb,h⟩ := integer_trace_floor
  exact hb.trans_le (h n hn)

theorem integer_nonunit {n : ℕ} (hp : 0 < n) (hn : n%3 = 0) :
    trace n = 0 ∧ ∀ y : ℝ, M y n = (runLength y:ℝ) ∧ R y n = 0 := by
  have hh : (n : ℤ_[3]) ∉ units3 := by
    intro h
    apply h
    rw [res3,map_natCast,pow_one]
    exact (ZMod.natCast_eq_zero_iff n 3).mpr (Nat.dvd_of_mod_eq_zero hn)
  refine ⟨?_,fun y => nonunit_tree y hh⟩
  exact tendsto_nhds_unique (integer_limits hp).2.1
    (tendsto_const_nhds.congr fun y => (nonunit_tree y hh).2.symm)

theorem integer_trace_variation {n : ℕ} (hn : 0 < n) :
    Summable fun k : ℕ => |Gap.digit n (k+1) - Gap.digit n k| :=
  Gap.trace_variation_of_octaves hn (Gap.octaves_unconditional hn)

/-- The integer-root ratio limit. In particular this applies at n = 1. -/
theorem integer_ratio_limit {n : ℕ} (hn : n%3 ≠ 0) :
    Tendsto (fun y => y * M y n / R y n) (𝓝[>] (0:ℝ)) (𝓝 cStar) :=
  Gap.Floor.ratio_from_octaves hn (Gap.octaves_unconditional (by omega))

theorem integer_equivalent {n : ℕ} (hn : n%3 ≠ 0) :
    Asymptotics.IsEquivalent (𝓝[>] (0:ℝ)) (fun y => M y n)
      (fun y => cStar * trace n / y) := by
  have hp := mul_pos cStar_pos (integer_trace_pos hn)
  refine (Asymptotics.isEquivalent_iff_tendsto_one ?_).mpr ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (div_pos hp (show 0 < y from hy)).ne'
  have ht := (integer_limits (by omega : 0 < n)).2.2.div_const (cStar * trace n)
  rw [div_self hp.ne'] at ht
  exact ht.congr (fun y => by simp only [Pi.div_apply]; rw [div_div_eq_mul_div,mul_comm y])

/-- Regular variation for an arbitrary positive limiting scale multiplier. -/
theorem integer_changing_scale {n : ℕ} (hn : n%3 ≠ 0)
    {u : ℝ → ℝ} {l : ℝ} (hl : 0 < l) (hu : Tendsto u (𝓝[>]0) (𝓝 l)) :
    Tendsto (fun y => M (u y * y) n / M y n) (𝓝[>]0) (𝓝 (1/l)) := by
  have hz := (integer_limits (by omega : 0 < n)).2.2
  have hh : ∀ᶠ y : ℝ in 𝓝[>]0, 0 < u y * y := by
    filter_upwards [(tendsto_order.mp hu).1 0 hl,self_mem_nhdsWithin] with y h h'
    exact mul_pos h (show 0 < y from h')
  have ht : Tendsto (fun y => u y * y) (𝓝[>]0) (𝓝[>]0) := by
    have h : Tendsto (fun y : ℝ => y) (𝓝[>]0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa only [mul_zero] using hu.mul h,hh⟩
  have hp := mul_pos cStar_pos (integer_trace_pos hn)
  have H := (hz.comp ht).div (hu.mul hz) (mul_pos hl hp).ne'
  have he : cStar*trace n / (l*(cStar*trace n)) = 1/l := by
    simpa only [one_mul] using mul_div_mul_right (1:ℝ) l hp.ne'
  rw [he] at H
  refine H.congr' ?_
  filter_upwards [hh] with y hy
  simp only [Pi.div_apply,Function.comp_apply]
  rw [← mul_assoc, mul_div_mul_left _ _ hy.ne']

theorem ratio_at_one :
    Tendsto (fun y => y * M y (1:ℕ) / R y (1:ℕ)) (𝓝[>] (0:ℝ)) (𝓝 cStar) :=
  integer_ratio_limit (n:=1) (by decide)
end
end IntegerRoots
