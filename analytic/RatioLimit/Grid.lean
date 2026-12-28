import RatioLimit.Base

/-!
Countable geometric grids suffice for the limit through all positive reals.
The count can be squeezed by monotonicity. The front need not be monotone:
its oscillation on each short interval is controlled by the increase in count.
-/
namespace RL
open Filter
open scoped Topology
noncomputable section

private theorem scale_shell {r y : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (N : ℕ) (hy : 0 < y) (hyN : y < r^N) :
    ∃ m : ℕ, N ≤ m ∧ r^m * r ≤ y ∧ y < r^m := by
  obtain ⟨k,hk⟩ := ((tendsto_order.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr1)).2 y hy).exists
  have hex : ∃ k : ℕ, r^k ≤ y := ⟨k,hk.le⟩
  let l := Nat.find hex
  have hl : r^l ≤ y := Nat.find_spec hex
  have hN : N < l := by
    by_contra! h
    exact (not_le.mpr hyN) ((pow_le_pow_of_le_one hr.le hr1.le h).trans hl)
  refine ⟨l-1, by omega, ?_, ?_⟩
  · rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l)]
    exact hl
  · exact lt_of_not_ge (Nat.find_min hex (show l-1 < l by omega))

private theorem scale_bracket {t r y δ : ℝ} (ht : 0 < t)
    (hy : 0 < y) (hlo : t*r ≤ y) (hhi : y < t) (hd : 0 < δ)
    {L : ℕ} (hL : 0 < (L:ℝ)) (hsize : 1+1/δ < (L:ℝ)*r) :
    ∃ j : ℕ, 0 < j ∧ j+1 ≤ L ∧
      (j:ℝ)/L * t ≤ y ∧ y ≤ ((j+1:ℕ):ℝ)/L * t ∧
      ((j+1:ℕ):ℝ)/L * t ≤ (1+δ) * ((j:ℝ)/L * t) := by
  let j := ⌊y * L / t⌋₊
  have hj : (j:ℝ) ≤ y*L/t := Nat.floor_le (by positivity)
  have hj' : y*L/t < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have jl : (j:ℝ) < L := by
    apply lt_of_le_of_lt hj
    rw [div_lt_iff₀ ht, mul_comm (L:ℝ)]
    exact mul_lt_mul_of_pos_right hhi hL
  have hh : 1/δ < (j:ℝ) := by
    have H : (L:ℝ)*r ≤ y*L/t := by
      rw [le_div_iff₀ ht, mul_comm (L:ℝ), mul_right_comm, mul_comm r]
      exact mul_le_mul_of_nonneg_right hlo hL.le
    linarith only [hsize,H,hj']
  have jpos : 0 < (j:ℝ) := lt_trans (by positivity) hh
  refine ⟨j, by exact_mod_cast jpos, Nat.succ_le_of_lt (by exact_mod_cast jl), ?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hL]
    exact (le_div_iff₀ ht).mp hj
  · rw [Nat.cast_add, Nat.cast_one, div_mul_eq_mul_div, le_div_iff₀ hL]
    exact ((div_lt_iff₀ ht).mp hj').le
  · rw [← mul_assoc, ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hL.le) ht.le
    push_cast
    linarith only [(div_lt_iff₀ hd).mp hh]

private theorem scale_squeeze {M R : ℝ → ℝ} {a b K δ u v y : ℝ}
    (hk : 0 ≤ K) (hcomp : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 2*u → v ≤ 1 →
      0 ≤ M v ∧ M v ≤ M u ∧ |R u - R v| ≤ K*v*(M u - M v))
    (hd : 0 < δ) (hd1 : δ ≤ 1) (hu : 0 < u) (huy : u ≤ y) (hyv : y ≤ v)
    (hv : v ≤ 1) (hvu : v ≤ (1+δ)*u) (ha : |u * M u - a| ≤ δ)
    (ha' : |v * M v - a| ≤ δ) (hb : |R v - b| ≤ δ) :
    |y * M y - a| ≤ (1+(1+K)*(|a|+3))*δ ∧ |R y - b| ≤ (1+(1+K)*(|a|+3))*δ := by
  have h2 : v ≤ 2*u := hvu.trans (mul_le_mul_of_nonneg_right (by linarith) hu.le)
  obtain ⟨myp,mu,_⟩ := hcomp u y hu huy (hyv.trans h2) (hyv.trans hv)
  obtain ⟨mvp,mv,hR⟩ := hcomp y v (hu.trans_le huy) hyv
    (h2.trans (by linarith)) hv
  obtain ⟨ha1,ha2⟩ := abs_sub_le_iff.mp ha
  have ha3 := (abs_sub_le_iff.mp ha').2
  have grow : v * M u ≤ u * M u + (|a|+1)*δ := by
    have h1 := mul_le_mul_of_nonneg_right hvu (myp.trans mu)
    have h : u*M u ≤ |a|+1 := by linarith [le_abs_self a]
    linarith only [h1,mul_le_mul_of_nonneg_right h hd.le]
  have drop : v * (M u - M v) ≤ (|a|+3)*δ := by
    linarith only [grow,ha1,ha3]
  have hvp : 0 < v := hu.trans_le (huy.trans hyv)
  have hδ : 0 ≤ (|a|+3)*δ := by positivity
  have z : 0 ≤ K*((|a|+3)*δ) := mul_nonneg hk hδ
  constructor
  · apply abs_sub_le_iff.mpr
    constructor
    · have hyy := mul_le_mul hyv mu myp hvp.le
      linarith only [grow,ha1,hyy,z,hd]
    · have huu := mul_le_mul_of_nonneg_right huy myp
      have huu' := mul_le_mul (huy.trans hyv)
        (sub_le_sub_left mv (M u)) (sub_nonneg.mpr mu) hvp.le
      linarith only [ha2,huu,huu',drop,z]
  · have hm : v * (M y - M v) ≤ (|a|+3)*δ :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_right mu _) hvp.le).trans drop
    rw [mul_assoc] at hR
    have h := hR.trans (mul_le_mul_of_nonneg_left hm hk)
    exact (abs_sub_le _ (R v) _).trans (by linarith only [h,hb,hδ])

/-- A fixed contraction ratio and all positive rational offsets up to one
give a countable test family. There is no uniformity assumption in the offset. -/
theorem grid_interpolate {M R : ℝ → ℝ} {a b K r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hk : 0 ≤ K) (hcomp : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ 2*u → v ≤ 1 →
      0 ≤ M v ∧ M v ≤ M u ∧ |R u - R v| ≤ K*v*(M u - M v))
    (hgrid : ∀ j L : ℕ, 0 < j → j ≤ L →
      Tendsto (fun m : ℕ => ((j:ℝ)/L * r^m) * M ((j:ℝ)/L * r^m)) atTop (𝓝 a) ∧
      Tendsto (fun m : ℕ => R ((j:ℝ)/L * r^m)) atTop (𝓝 b)) :
    Tendsto (fun y => y * M y) (𝓝[>] 0) (𝓝 a) ∧ Tendsto R (𝓝[>] 0) (𝓝 b) := by
  have limit (ε : ℝ) (he : 0 < ε) : ∀ᶠ y : ℝ in 𝓝[>] 0,
      dist (y * M y) a < ε ∧ dist (R y) b < ε := by
    let C := 1 + (1+K) * (|a|+3)
    have hc : 0 < C := by unfold C; positivity
    let δ := min 1 (ε/(C+1))
    have hd : 0 < δ := by unfold δ; positivity
    have hd1 : δ ≤ 1 := min_le_left _ _
    have hsmall : C*δ < ε := by
      have hh := (le_div_iff₀ (by positivity : 0 < C+1)).mp
        (show δ ≤ ε/(C+1) from min_le_right _ _)
      linarith only [hd,hh]
    obtain ⟨L,hL⟩ := exists_nat_gt ((1+1/δ)/r)
    have hl : 0 < (L:ℝ) := lt_trans (by positivity) hL
    have hlarge := (div_lt_iff₀ hr).mp hL
    have hfinite : ∀ᶠ m : ℕ in atTop, ∀ j ∈ Finset.Icc 1 L,
        |((j:ℝ)/L * r^m) * M ((j:ℝ)/L * r^m) - a| ≤ δ ∧
        |R ((j:ℝ)/L * r^m) - b| ≤ δ := by
      apply (Finset.eventually_all _).mpr
      intro j hj
      obtain ⟨hj1,hj2⟩ := Finset.mem_Icc.mp hj
      obtain ⟨ht1,ht2⟩ := hgrid j L hj1 hj2
      filter_upwards [Metric.tendsto_nhds.mp ht1 δ hd,
        Metric.tendsto_nhds.mp ht2 δ hd] with m hm1 hm2
      rw [Real.dist_eq] at hm1 hm2
      exact ⟨hm1.le,hm2.le⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp hfinite
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r^N)] with y hy
    obtain ⟨m,hm,hm1,hm2⟩ := scale_shell hr hr1 N hy.1 hy.2
    have ht : 0 < r^m := by positivity
    obtain ⟨j,hj,hjl,huy,hyv,hvu⟩ := scale_bracket ht hy.1 hm1 hm2 hd hl hlarge
    have hmlo := hN m hm j (Finset.mem_Icc.mpr ⟨hj,by omega⟩)
    have hmhi := hN m hm (j+1) (Finset.mem_Icc.mpr ⟨by omega,hjl⟩)
    have hv : ((j+1:ℕ):ℝ)/L * r^m ≤ 1 := by
      have h := (div_le_one hl).mpr (show ((j+1:ℕ):ℝ) ≤ L by exact_mod_cast hjl)
      exact (mul_le_of_le_one_left ht.le h).trans (pow_le_one₀ hr.le hr1.le)
    obtain ⟨ha,hb⟩ := scale_squeeze hk hcomp hd hd1 (by positivity) huy hyv hv hvu
      hmlo.1 hmhi.1 hmhi.2
    rw [Real.dist_eq,Real.dist_eq]
    exact ⟨ha.trans_lt hsmall,hb.trans_lt hsmall⟩
  exact ⟨Metric.tendsto_nhds.mpr fun ε he => (limit ε he).mono fun _ h => h.1,
    Metric.tendsto_nhds.mpr fun ε he => (limit ε he).mono fun _ h => h.2⟩

end
end RL
