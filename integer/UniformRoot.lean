import UniformTransfer

/-!
For any positive fraction threshold there is a bounded label in every
large relative tree at height one. The cutoff is independent of the
target. The argument also covers lower heights without repeated labels.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

theorem octave_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → y ≤ 1 → Single n y →
      variation n (block n a y) ≤ (n:ℝ) * (C/((a:ℝ)+1)^2) := by
  obtain ⟨C,hc,N,H⟩ := marked_square_uniform
  refine ⟨C+C,by positivity,N,?_⟩
  intro a ha n hn y hy hu hs
  let S := block n a y
  let e (u : ℕ → ℝ) := fun p => dual (mass n S u p)
  have he (u) (p) : |e u p| ≤ 1 := dual_le _
  have H' := H a ha n hn y hy hu hs
  have h₁ := H' (e τ) (he τ) trit₁ trit₁_zero (fun z => τ_abs z.val)
  have h₂ := H' (e δ) (he δ) trit₂ trit₂_zero (fun z => δ_abs z.val)
  rw [← mass_reindex hn a hy hu τ trit₁ trit₁_eq] at h₁
  rw [← mass_reindex hn a hy hu δ trit₂ trit₂_eq] at h₂
  rw [variation,Finset.sum_add_distrib,sign_reindex,sign_reindex,add_div,mul_add]
  exact add_le_add (le_abs_self _ |>.trans h₁) (le_abs_self _ |>.trans h₂)

theorem high_uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → y ≤ 1 → Single n y →
      variation n (high n (2^m-1) y) ≤ (n:ℝ) * ε := by
  obtain ⟨C,hc,N,H⟩ := octave_uniform
  let f (a : ℕ) := C / ((a:ℝ)+1)^2
  have hf : Summable f := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using h.mul_left C
  filter_upwards [eventually_ge_atTop N, (tendsto_sum_nat_add f).eventually
    (gt_mem_nhds he)] with m hm ht
  intro n hn y hy hu hs
  have hb (a) (ha : m ≤ a) : variation n (block n a y) ≤ (n:ℝ) * f a :=
    H a (hm.trans ha) n hn y hy hu hs
  refine (octave_sum hn hy hu m (hf.mul_left (n:ℝ)) (fun a => by unfold f;positivity)
    hb).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ht.le (Nat.cast_nonneg _)

/-- The absolute real-scale errors are controlled solely by grouped
variation. This assertion makes no assumption on multiplicities. -/
theorem observable_bound (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    max |y*M y n| |R y n| ≤ 42 + 102 * variation n (words n y) := by
  let V := variation n (words n y)
  have hn : 0 ≤ V := variation_nonneg _ _
  have hr : |R y n-1| ≤ V := by
    rw [exit_balance n hy hu,add_sub_cancel_left]
    exact IntegerRoots.Gap.charge_bound _ _
  have hm : |(y*M y n - cStar * R y n)-(meanΦ y-cStar)| ≤ 96*V := by
    rw [signed_error n hy hu,add_sub_cancel_left]
    exact response_bound _ _ _
  have hh := abs_le.mp hr
  have hl := abs_le.mp hm
  obtain ⟨ha,hb⟩ := meanΦ_bound y hy hu
  have hp := mul_le_mul_of_nonneg_left hh.2 cStar_pos.le
  have hq := mul_le_mul_of_nonneg_left hh.1 cStar_pos.le
  have ht := mul_le_mul_of_nonneg_right cStar_bounds.2 hn
  change max _ _ ≤ 42+102*V
  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- The cutoff depends only on the chosen fraction. -/
theorem bounded_source {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → y ≤ 1 → Single n y →
      ε*n ≤ max |y*M y n| |R y n| →
      ∃ w ∈ words n y, value n w ≤ H := by
  obtain ⟨m,hm,hl⟩ := ((high_uniform (show 0 < ε/204 by positivity)).and
    (eventually_ge_atTop ⌈84/ε⌉₊)).exists
  refine ⟨2^m-1,?_⟩
  intro n hn y hy hu hs hh
  by_contra! h
  have hu' : high n (2^m-1) y = words n y := by
    exact Finset.filter_true_of_mem (fun w hw => not_le_of_gt (h w hw))
  have hv := hm n hn y hy hu hs
  rw [hu'] at hv
  have hr : 2^m-1 < n := h [] (root_mem n hy hu)
  have ha : m < n := by have := Nat.lt_two_pow_self (n:=m); omega
  have hb : 84/ε < (n:ℝ) :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hl.trans_lt ha)
  rw [div_lt_iff₀ he] at hb
  linarith [observable_bound n hy hu]

theorem bounded_source_one {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, ∀ n : ℕ, 0 < n → ε*n ≤ M 1 n →
      ∃ w ∈ words n 1, value n w ≤ H := by
  obtain ⟨H,h⟩ := bounded_source he
  refine ⟨H,fun n hn hh => h n hn 1 zero_lt_one le_rfl single_one ?_⟩
  rw [one_mul]
  exact hh.trans ((le_abs_self _).trans (le_max_left _ _))

/-- The selected source is an actual positive shortcut visitor. -/
theorem bounded_visitor {ε : ℝ} (he : 0 < ε) :
    ∃ H : ℕ, ∀ n : ℕ, 0 < n → ε*n ≤ M 1 n →
      ∃ x : ℕ, 0 < x ∧ x ≤ H ∧ ∃ t : ℕ, T^[t] x = n ∧ within x t 1 := by
  obtain ⟨H,h⟩ := bounded_source_one he
  refine ⟨H,?_⟩
  intro n hn hh
  obtain ⟨w,hw,hv⟩ := h n hn hh
  have hl := ((mem_words zero_lt_one le_rfl).mp hw).1
  exact ⟨value n w,value_pos hn hl,hv,total w,(reaches hl).1,
    word_within zero_lt_one le_rfl hw⟩

end
end IntegerRoots.Gap.Uniform
