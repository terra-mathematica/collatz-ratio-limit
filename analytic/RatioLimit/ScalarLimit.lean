import RatioLimit.NearOne
import RatioLimit.Base
import Mathlib.Analysis.Real.Sqrt

/-!
Scalar convergence from the two child multipliers.

At a sequence realizing the upper limit, both child values must approach
the same limit. Products of the multipliers provide an arbitrarily fine
geometric grid. The monotonicity of the unscaled count fills in the grid.
A weighted maximum principle then extends the lower bound on one dyadic
interval to every smaller positive scale.
-/
namespace RL
open Filter
open scoped Topology
noncomputable section

namespace ScalarLimit

variable {F : ℝ → ℝ} {a b U r c y : ℝ}

private theorem rescale {x : ℕ → ℝ} (hx : Tendsto x atTop (𝓝[>] 0)) (ha : 0 < a) :
    Tendsto (fun n => a * x n) atTop (𝓝[>] 0) := by
  obtain ⟨ht,hp⟩ := tendsto_nhdsWithin_iff.mp hx
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero] using ht.const_mul a
  · exact hp.mono fun _ h => mul_pos ha h

/-- Multiplication by this factor preserves sequences realizing the upper limit. -/
private def Preserves (F : ℝ → ℝ) (U a : ℝ) : Prop :=
  ∀ x : ℕ → ℝ, Tendsto x atTop (𝓝[>] 0) → Tendsto (F ∘ x) atTop (𝓝 U) →
    Tendsto (fun n => F (a * x n)) atTop (𝓝 U)

private theorem child (ha : 0 < a) (hb : 0 < b)
    (hu : ∀ t > U, ∀ᶠ u in 𝓝[>] (0:ℝ), F u < t)
    (hr : ∀ u : ℝ, 0 < u → u ≤ 1/2 → F u = u + F (a*u)/2 + F (b*u)/2) :
    Preserves F U a := by
  intro x hx hf
  refine tendsto_order.mpr ⟨?_,fun t ht => (rescale hx ha).eventually (hu t ht)⟩
  intro t ht
  let d := (U-t)/6
  have hd : 0 < d := by unfold d; linarith
  filter_upwards [hx.eventually (Ioo_mem_nhdsGT (lt_min hd (by norm_num : (0:ℝ) < 1/2))),
    (tendsto_order.mp hf).1 (U-d) (by linarith),
    (rescale hx hb).eventually (hu (U+d) (by linarith))] with n hn h₁ h₂
  have h₃ := hr (x n) hn.1 (hn.2.trans_le (min_le_right _ _)).le
  have h₄ := hn.2.trans_le (min_le_left _ _)
  change U-d < F (x n) at h₁
  unfold d at h₁ h₂ h₄
  linarith

private theorem product (ha : Preserves F U a) (hb : Preserves F U b) (h : 0 < b) :
    Preserves F U (a*b) := by
  intro x hx hf
  simpa only [mul_assoc] using ha _ (rescale hx h) (hb x hx hf)

private theorem power (ha : Preserves F U a) (h : 0 < a) (k : ℕ) :
    Preserves F U (a^k) := by
  induction k with
  | zero =>
    intro x _ hf
    simpa only [pow_zero,one_mul,Function.comp_def] using hf
  | succ k ih =>
    rw [pow_succ]
    exact product ih ha h

/-- Interpolate from the next larger grid point. -/
private theorem interpolate
    (hm : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → u * F v ≤ v * F u)
    (hc : 0 < c) (hy : 0 < y) (hr : 1 < r)
    {K : ℕ} (htop : r^K * y ≤ 1) (hg : ∀ j ≤ K, r*c < F (r^j * y))
    {v : ℝ} (hv : y ≤ v) (hv' : v ≤ r^K * y) : c ≤ F v := by
  have h : ∃ j : ℕ, v ≤ r^j * y := ⟨K,hv'⟩
  let j := Nat.find h
  have hj : j ≤ K := Nat.find_min' h hv'
  have h₁ : v ≤ r^j * y := Nat.find_spec h
  have h₂ : r^j * y ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.le hj) hy.le).trans htop
  have h₃ : r^j * y ≤ v*r := by
    by_cases hz : j = 0
    · rw [hz,pow_zero,one_mul]
      exact hv.trans (le_mul_of_one_le_right (hy.trans_le hv).le hr.le)
    · have hlt : j-1 < j := by omega
      have hh := lt_of_not_ge (Nat.find_min h hlt)
      calc
        r^j * y = r^(j-1) * y * r := by
          conv => lhs; rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz), pow_succ]
          ring
        _ ≤ v*r := mul_le_mul_of_nonneg_right hh.le (by linarith)
  have hvp := hy.trans_le hv
  apply le_of_mul_le_mul_left _ (hvp.trans_le h₁)
  calc
    r^j * y * c ≤ v*r*c := mul_le_mul_of_nonneg_right h₃ hc.le
    _ = v * (r*c) := mul_assoc _ _ _
    _ ≤ v * F (r^j*y) := mul_le_mul_of_nonneg_left (hg j hj).le hvp.le
    _ ≤ r^j*y * F v := hm _ _ hvp h₁ h₂

/-- If the lower bound holds on a dyadic interval, it holds down to zero.
Adjoining zero to the set of weighted deficits accounts for their positive parts. -/
private theorem extend_down
    (hb : ∀ u : ℝ, 0 < u → u ≤ 1 → 1/2 ≤ F u ∧ F u ≤ 42)
    (hr : ∀ u : ℝ, 0 < u → u ≤ 1/2 → F u = u + F (2*u)/2 + F (2*u/3)/2)
    (hc : 0 < c) (hy : 2*y ≤ 1) (hg : ∀ v : ℝ, y ≤ v → v ≤ 2*y → c ≤ F v) :
    ∀ u : ℝ, 0 < u → u ≤ 2*y → c ≤ F u := by
  let S := {t : ℝ | t = 0 ∨ ∃ u : ℝ, 0 < u ∧ u ≤ 2*y ∧ t = Real.sqrt u * (c-F u)}
  let B := sSup S
  have h0 : (0 : ℝ) ∈ S := Or.inl rfl
  have hbd : BddAbove S := by
    refine ⟨c,?_⟩
    rintro t (rfl | ⟨u,hu,hu',rfl⟩)
    · exact hc.le
    · have h₁ := (hb _ hu (hu'.trans hy)).1
      have h₂ : Real.sqrt u ≤ 1 := by
        simpa using Real.sqrt_le_sqrt (hu'.trans hy)
      exact (mul_le_mul_of_nonneg_left (show c-F u ≤ c by linarith)
        (Real.sqrt_nonneg _)).trans (mul_le_of_le_one_left hc.le h₂)
  have hB : 0 ≤ B := le_csSup hbd h0
  have hsup (u : ℝ) (hu : 0 < u) (hu' : u ≤ 2*y) :
      Real.sqrt u * (c-F u) ≤ B := le_csSup hbd (Or.inr ⟨u,hu,hu',rfl⟩)
  have hscale (u v t : ℝ) (ht : 0 < t) (hv : 0 < v) (hv' : v ≤ 2*y) (he : u = t*v) :
      Real.sqrt u * (c-F v) ≤ Real.sqrt t * B := by
    rw [he, Real.sqrt_mul ht.le, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hsup v hv hv') (Real.sqrt_nonneg _)
  let q := (Real.sqrt (1/2) + Real.sqrt (3/2))/2
  have hq : q < 1 := by
    have h₁ : Real.sqrt (1/2) < 3/4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]
    have h₂ : Real.sqrt (3/2) < 5/4 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]
    unfold q
    linarith
  have hqB : B ≤ q*B := by
    apply csSup_le (show S.Nonempty from ⟨0,h0⟩)
    have hnn : 0 ≤ q*B := by unfold q; positivity
    rintro t (rfl | ⟨u,hu,hu',rfl⟩)
    · exact hnn
    rcases le_or_gt y u with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) (sub_nonpos.mpr
        (hg u h hu'))).trans hnn
    · have h₁ := hscale u (2*u) (1/2) (by norm_num) (by positivity) (by linarith) (by ring)
      have h₂ := hscale u (2*u/3) (3/2) (by norm_num) (by positivity) (by linarith) (by ring)
      rw [hr u hu (by linarith)]
      unfold q
      linarith only [h₁,h₂,mul_nonneg (Real.sqrt_nonneg u) hu.le]
  have hzero : B ≤ 0 := le_of_not_gt fun h => (not_lt.mpr hqB) (mul_lt_of_lt_one_left h hq)
  intro u hu hu'
  have h := (hsup u hu hu').trans hzero
  by_contra ht
  exact (not_lt.mpr h) (mul_pos (Real.sqrt_pos.mpr hu) (sub_pos.mpr (lt_of_not_ge ht)))

end ScalarLimit
open ScalarLimit

/-- A bounded mean obeying the two-child recursion converges provided its
unscaled count is nonincreasing. No regularity of the mean is required. -/
theorem scalar_converges
    (F : ℝ → ℝ)
    (hb : ∀ y : ℝ, 0 < y → y ≤ 1 → 1/2 ≤ F y ∧ F y ≤ 42)
    (hm : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 1 → u * F v ≤ v * F u)
    (hr : ∀ y : ℝ, 0 < y → y ≤ 1/2 → F y = y + F (2*y)/2 + F (2*y/3)/2) :
    ∃ c : ℝ, Tendsto F (𝓝[>] 0) (𝓝 c) := by
  let U := limsup F (𝓝[>] 0)
  have he : ∀ᶠ y in 𝓝[>] (0:ℝ), 1/2 ≤ F y ∧ F y ≤ 42 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with y hy
    exact hb y hy.1 hy.2.le
  have hlo : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) F :=
    isBoundedUnder_of_eventually_ge (he.mono fun _ h => h.1)
  have hhi : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) F :=
    isBoundedUnder_of_eventually_le (he.mono fun _ h => h.2)
  have hu : ∀ t > U, ∀ᶠ y in 𝓝[>] (0:ℝ), F y < t :=
    fun _ ht => eventually_lt_of_limsup_lt ht hhi
  obtain ⟨x,hfx,hx⟩ := exists_seq_tendsto_limsup hlo.isCoboundedUnder_le hhi
  have hu₀ : 0 < U := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2)
    (ge_of_tendsto hfx ((hx.eventually he).mono fun _ h => h.1))
  have p₂ : Preserves F U 2 := by
    apply child (b := 2/3) (by norm_num) (by norm_num) hu
    intro u h h'
    rw [hr u h h', show 2/3*u = 2*u/3 by ring]
  have p₃ : Preserves F U (2/3) := by
    apply child (b := 2) (by norm_num) (by norm_num) hu
    intro u h h'
    rw [hr u h h', show 2/3*u = 2*u/3 by ring]
    ring
  refine ⟨U,tendsto_order.mpr ⟨?_,hu⟩⟩
  intro t ht
  obtain ⟨c,hc,hcU⟩ := exists_between (max_lt hu₀ ht)
  obtain ⟨hc₀,htc⟩ := max_lt_iff.mp hc
  obtain ⟨k,l,hr₁,hr₂⟩ := near_one (U/c) ((one_lt_div hc₀).mpr hcU)
  let r := (2:ℝ)^k * (2/3:ℝ)^l
  have hr₀ : 0 < r := zero_lt_one.trans hr₁
  have hrc : r*c < U := (lt_div_iff₀ hc₀).mp hr₂
  have hp : Preserves F U r :=
    product (power p₂ (by norm_num) k) (power p₃ (by norm_num) l) (by positivity)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt 2 (show 1 < r from hr₁)
  have hgrid : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (K+1), r*c < F (r^j * x n) := by
    refine (eventually_all_finset _).mpr fun j _ => ?_
    exact (tendsto_order.mp (power hp hr₀ j x hx hfx)).1 (r*c) hrc
  have htop := (rescale hx (show 0 < r^K by positivity)).eventually
    (Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1))
  obtain ⟨n,hg,h₁,h₂⟩ := (hgrid.and (htop.and (hx.eventually self_mem_nhdsWithin))).exists
  have hy : 0 < x n := h₂
  have htopy : r^K * x n ≤ 1 := h₁.2.le
  have hdy : 2*x n ≤ r^K * x n := mul_le_mul_of_nonneg_right hK.le hy.le
  have hs : ∀ v : ℝ, x n ≤ v → v ≤ 2*x n → c ≤ F v :=
    fun v hv hv' => interpolate hm hc₀ hy hr₁ htopy
      (fun j hj => hg j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hv (hv'.trans hdy)
  have hh := extend_down hb hr hc₀ (hdy.trans htopy) hs
  filter_upwards [Ioo_mem_nhdsGT (show 0 < 2*x n by positivity)] with u h
  exact htc.trans_le (hh u h.1 h.2.le)

end
end RL
