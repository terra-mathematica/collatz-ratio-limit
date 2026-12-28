import RatioLimit.HighAE
import RatioLimit.FirstMoment

/-!
Tap the same level estimate for the limiting density, using only
convergence of each fixed cylinder probability. In particular no
pointwise information about the front is required here.
-/
namespace RL
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section

theorem project_dom (f : ℕ → ℤ_[3] → ℝ) (hi : ∀ m, Integrable (f m) m3)
    (b : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable (fun k : ℕ => ((k:ℝ)+1) * b k))
    (h : ∀ m k, levelError (cylinderMass m3 res3 (f m)) k ≤ b k) :
    ∃ g : ℤ_[3] → ℝ, Integrable g m3 ∧ ∀ᵐ z ∂m3, ∀ n : ℕ, |f n z - project (f n) n z| ≤ g z := by
  let G := fun n z => |f n z - project (f n) n z|
  have hg (n : ℕ) : Integrable (G n) m3 := ((hi n).sub (project_integrable (f n) n)).abs
  have hs : Summable (fun n => ∫ z, |G n z| ∂m3) := by
    simpa only [G, abs_abs] using project_l1_sum f hi b hb0 hb h
  obtain ⟨g,hg',hh⟩ := ae_hasSum_of_norm_sum G hg hs
  refine ⟨g,hg',?_⟩
  filter_upwards [hh] with z hz n
  exact (hz.summable.le_tsum n (fun _ _ => abs_nonneg _)).trans_eq hz.tsum_eq

theorem rho_level_le {ρ : ℤ_[3] → ℝ} {C : ℝ} (hc : 0 ≤ C) (ht : TaoBound C)
    (hr : SyracuseDensity ρ) (n : ℕ) :
    levelError (cylinderMass m3 res3 ρ) n ≤ cost 1 C ((n+1)/20) := by
  have h (x : ZMod (3^(n+1))) :
      Tendsto (fun y => cylinderMass m3 res3 (R y) (n+1) x)
        (𝓝[>] 0) (𝓝 (cylinderMass m3 res3 ρ (n+1) x)) := by
    rw [hr.2.2.2]
    exact front_limit _ x
  have hav (x : ZMod (3^(n+1))) :
      Tendsto (fun y => trAverage 3 (3^n) (cylinderMass m3 res3 (R y) (n+1)) x)
        (𝓝[>] 0) (𝓝 (trAverage 3 (3^n) (cylinderMass m3 res3 ρ (n+1)) x)) :=
    (tendsto_finsetSum univ (fun i (_ : i ∈ (univ : Finset (Fin 3))) =>
       h (x - (i.val : ZMod (3^(n+1))) * 3^n))).div_const ((3:ℕ):ℝ)
  have he : Tendsto (fun y => levelError (cylinderMass m3 res3 (R y)) n)
      (𝓝[>] 0) (𝓝 (levelError (cylinderMass m3 res3 ρ) n)) :=
    tendsto_finsetSum univ (fun x _ => ((h x).sub (hav x)).abs)
  refine le_of_tendsto he ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using front_level_le hc ht (show 0 < y from hy) n

theorem project_rho {ρ : ℤ_[3] → ℝ} (ht : TaoInput) (hr : SyracuseDensity ρ) :
    ∀ᵐ z ∂m3, Tendsto (fun n => project ρ n z) atTop (𝓝 (ρ z)) := by
  obtain ⟨C,hc,hm⟩ := ht
  have h := project_ae (fun _ => ρ) (fun _ => hr.1) (fun k => cost 1 C ((k+1)/20))
    (fun _ => cost_nonneg zero_le_one hc _) (levelCost_moment zero_le_one hc)
    (fun _ => rho_level_le hc (taoBound_of_marks hm) hr)
  filter_upwards [h] with z hz
  simpa only [sub_sub_cancel, sub_zero] using hz.const_sub (ρ z)

theorem rho_dom {ρ : ℤ_[3] → ℝ} (ht : TaoInput) (hr : SyracuseDensity ρ) :
    ∃ g : ℤ_[3] → ℝ, Integrable g m3 ∧ ∀ᵐ z ∂m3, ∀ n : ℕ, |project ρ n z| ≤ g z := by
  obtain ⟨C,hc,hm⟩ := ht
  obtain ⟨g,hg,hh⟩ := project_dom (fun _ => ρ) (fun _ => hr.1) (fun k => cost 1 C ((k+1)/20))
    (fun _ => cost_nonneg zero_le_one hc _) (levelCost_moment zero_le_one hc)
    (fun _ => rho_level_le hc (taoBound_of_marks hm) hr)
  refine ⟨fun z => |ρ z| + g z, hr.1.abs.add hg, ?_⟩
  filter_upwards [hh] with z hz n
  exact (show |project ρ n z| ≤ |ρ z| + |ρ z - project ρ n z| by
    simpa only [sub_sub_cancel] using abs_sub (ρ z) (ρ z - project ρ n z)).trans
    (add_le_add le_rfl (hz n))

end
end RL
