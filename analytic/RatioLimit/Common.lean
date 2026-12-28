import RatioLimit.Fixed
import RatioLimit.Probability

namespace RL
open Filter MeasureTheory Finset
open scoped Topology
noncomputable section

def twoScales := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))

def distanceLevel (p : ℝ × ℝ) (n : ℕ) :=
  levelError (cylinderMass m3 res3 (fun z => R p.1 z - R p.2 z)) n

theorem front_diff (p : ℝ × ℝ) (hp : 0 < p.1 ∧ 0 < p.2)
    (n : ℕ) (x : ZMod (3^n)) :
    cylinderMass m3 res3 (fun z => R p.1 z - R p.2 z) n x =
      cylinderMass m3 res3 (R p.1) n x - cylinderMass m3 res3 (R p.2) n x :=
  integral_sub (front_integrable hp.1).integrableOn (front_integrable hp.2).integrableOn

theorem positive_scales : ∀ᶠ p in twoScales, 0 < p.1 ∧ 0 < p.2 := by
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact hh.prod_mk hh

theorem fixed_diff_limit (n : ℕ) (x : ZMod (3^n)) :
    Tendsto (fun p : ℝ × ℝ => cylinderMass m3 res3 (fun z => R p.1 z - R p.2 z) n x)
      twoScales (𝓝 0) := by
  have h := front_limit n x
  have hh : Tendsto (fun p : ℝ × ℝ =>
      cylinderMass m3 res3 (R p.1) n x - cylinderMass m3 res3 (R p.2) n x)
      twoScales (𝓝 (syracuse n x - syracuse n x)) :=
    (h.comp tendsto_fst).sub (h.comp tendsto_snd)
  rw [sub_self] at hh
  exact hh.congr' (positive_scales.mono fun p hp => (front_diff p hp n x).symm)

theorem distance_limit (n : ℕ) : Tendsto (fun p => distanceLevel p n) twoScales (𝓝 0) := by
  have h (x : ZMod (3^(n+1))) :
      Tendsto (fun p : ℝ × ℝ => trAverage 3 (3^n)
        (cylinderMass m3 res3 (fun z => R p.1 z - R p.2 z) (n+1)) x) twoScales (𝓝 0) := by
    simpa only [sum_const_zero,zero_div,trAverage] using
      (tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
        fixed_diff_limit (n+1) (x - (i.val : ZMod (3^(n+1))) * 3^n))).div_const ((3:ℕ):ℝ)
  simpa only [distanceLevel,levelError, sub_self,abs_zero,sum_const_zero] using
    (tendsto_finsetSum univ (fun x _ => ((fixed_diff_limit (n+1) x).sub (h x)).abs))

theorem distance_bound {C : ℝ} (hc : 0 ≤ C) (ht : TaoBound C)
    (p : ℝ × ℝ) (hp : 0 < p.1 ∧ 0 < p.2) (n : ℕ) :
    distanceLevel p n ≤ 2 * cost 1 C ((n+1)/20) := by
  rw [two_mul]
  refine le_trans ?_ (add_le_add (front_level_le hc ht hp.1 n) (front_level_le hc ht hp.2 n))
  unfold distanceLevel levelError
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  simp only [trAverage,front_diff p hp, sum_sub_distrib,sub_div]
  rw [sub_sub_sub_comm]
  exact abs_sub _ _

theorem distance_series {C : ℝ} (hc : 0 ≤ C) (ht : TaoBound C) :
    Tendsto (fun p => ∑' n, distanceLevel p n) twoScales (𝓝 0) := by
  have hs := (levelCost_summable zero_le_one hc).mul_left 2
  have hb : ∀ᶠ p in twoScales, ∀ n, ‖distanceLevel p n‖ ≤ 2 * cost 1 C ((n+1)/20) := by
    filter_upwards [positive_scales] with p hp n
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ distanceLevel p n from levelError_nonneg _ n)]
    exact distance_bound hc ht p hp n
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := distanceLevel) (g := fun _ => 0) hs distance_limit hb

theorem front_Cauchy (ht : TaoInput) :
    Tendsto (fun p : ℝ × ℝ => ∫ z, |R p.1 z - R p.2 z| ∂m3) twoScales (𝓝 0) := by
  obtain ⟨C,hc,h⟩ := ht
  have hm := taoBound_of_marks h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (distance_series hc hm)
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _)) ?_
  filter_upwards [positive_scales] with p hp
  have hs : Summable (distanceLevel p) := Summable.of_nonneg_of_le (levelError_nonneg _)
    (distance_bound hc hm p hp) ((levelCost_summable zero_le_one hc).mul_left 2)
  have he := integral_le_levels_of_generate m3 res3 (fun z => R p.1 z - R p.2 z) res3_generate res3_refine
    ((front_integrable hp.1).sub (front_integrable hp.2)) hs
  rw [integral_sub (front_integrable hp.1) (front_integrable hp.2),front_integral hp.1,
    front_integral hp.2, sub_self,abs_zero,zero_add] at he
  exact he

def SyracuseDensity (ρ : ℤ_[3] → ℝ) : Prop :=
  Integrable ρ m3 ∧ (∀ᵐ z ∂m3, 0 ≤ ρ z) ∧ (∫ z, ρ z ∂m3) = 1 ∧
  ∀ n x, cylinderMass m3 res3 ρ n x = syracuse n x

theorem syracuse_unique {ρ σ : ℤ_[3] → ℝ} (h : SyracuseDensity ρ) (k : SyracuseDensity σ) :
    ρ =ᵐ[m3] σ := density_unique h.1 k.1 (fun n x => (h.2.2.2 n x).trans (k.2.2.2 n x).symm)

/-- No scalar input is needed for the front. -/
theorem front_L1 (ht : TaoInput) : ∃ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ ∧
    Tendsto (fun y => ∫ z, |R y z - ρ z| ∂m3) (𝓝[>] 0) (𝓝 0) := by
  have hi : ∀ y, 0 < y → Integrable (R y) m3 := fun _ h => front_integrable h
  have hc : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ,
      0 < u → u < δ → 0 < v → v < δ → (∫ z, |R u z - R v z| ∂m3) < ε := by
    intro ε hε
    obtain ⟨_,ha,_,hb,h⟩ := eventually_prod_iff.mp ((tendsto_order.mp (front_Cauchy ht)).2 ε hε)
    obtain ⟨a,ha',ha''⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ha
    obtain ⟨b,hb',hb''⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hb
    refine ⟨min a b,lt_min ha' hb',fun u v hu ha0 hv hb0 => ?_⟩
    exact h (ha'' ⟨hu,lt_of_lt_of_le ha0 (min_le_left _ _)⟩)
      (hb'' ⟨hv,lt_of_lt_of_le hb0 (min_le_right _ _)⟩)
  obtain ⟨ρ,hρ,hl⟩ := exists_density_limit R hi hc
  refine ⟨ρ,⟨hρ,density_limit_nonneg R hi ρ hρ hl ?_,density_limit_integral R hi ρ hρ hl
    (fun _ hy => front_integral hy),fun n x => tendsto_nhds_unique
      (cylinder_limit R hi ρ hρ hl n x) (front_limit n x)⟩,hl⟩
  intro y _ z
  apply tsum_nonneg
  intro w
  split
  · exact mul_nonneg (exit_nonneg _ _) (by positivity)
  · exact le_rfl

end
end RL
