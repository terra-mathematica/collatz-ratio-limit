import RatioLimit.Project

/-!
A finite first moment in the level bound controls a whole sequence
of diagonal projection remainders. There are exactly k+1 occurrences
of level k in the family of tails, one per antidiagonal element.
-/
namespace RL
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section

theorem tails_product_sum (b : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable (fun k : ℕ => ((k:ℝ)+1) * b k)) :
    Summable (fun p : ℕ × ℕ => b (p.1+p.2)) := by
  refine summable_of_sum_le (c := ∑' k : ℕ, ((k:ℝ)+1) * b k) (fun p => hb0 _) ?_
  intro S
  let d := fun p : ℕ × ℕ => p.1 + p.2
  have hs : ∀ p ∈ S, d p ∈ S.image d := fun p hp => mem_image_of_mem d hp
  rw [← sum_fiberwise_of_maps_to hs]
  refine le_trans ?_ (hb.sum_le_tsum (S.image d) (fun k _ => mul_nonneg (by positivity) (hb0 _)))
  refine sum_le_sum fun k _ => ?_
  have hi : S.filter (fun p => d p = k) ⊆ antidiagonal k :=
    fun p hp => mem_antidiagonal.mpr (mem_filter.mp hp).2
  refine le_trans (sum_le_sum_of_subset_of_nonneg hi (fun p _ _ => hb0 _)) ?_
  have eq : ∑ p ∈ antidiagonal k, b (p.1 + p.2) = ∑ _p ∈ antidiagonal k, b k :=
    sum_congr rfl fun p hp => congrArg b (mem_antidiagonal.mp hp)
  rw [eq,sum_const,Nat.card_antidiagonal,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem summable_tails (b : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable (fun k : ℕ => ((k:ℝ)+1) * b k)) :
    Summable (fun n : ℕ => ∑' k : ℕ, b (n+k)) :=
  ((summable_prod_of_nonneg (fun _ => hb0 _)).mp (tails_product_sum b hb0 hb)).2

theorem ae_hasSum_of_norm_sum (g : ℕ → ℤ_[3] → ℝ) (hg : ∀ m, Integrable (g m) m3)
    (hgs : Summable (fun m => ∫ z, |g m z| ∂m3)) :
    ∃ v : ℤ_[3] → ℝ, Integrable v m3 ∧ ∀ᵐ z ∂m3, HasSum (fun m => g m z) (v z) := by
  let G (m : ℕ) := (hg m).toL1 _
  have hs : Summable (fun m => ‖G m‖) := by
    refine hgs.congr fun m => ?_
    rw [L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [(hg m).coeFn_toL1] with z hz
    rw [Real.norm_eq_abs]
    exact congrArg abs hz.symm
  have hc : ∀ᵐ z ∂m3, ∀ m, G m z = g m z := ae_all_iff.mpr fun m => (hg m).coeFn_toL1
  refine ⟨_, L1.integrable_coeFn (∑' m, G m), ?_⟩
  filter_upwards [Lp.hasSum_coeFn_tsum (tsum_eNorm_ne_top_iff_summable_norm.mpr hs), hc]
    with z hz hz'
  exact hz.congr_fun fun m => (hz' m).symm

theorem ae_sum_of_norm_sum (g : ℕ → ℤ_[3] → ℝ) (hg : ∀ m, Integrable (g m) m3)
    (hgs : Summable (fun m => ∫ z, |g m z| ∂m3)) :
    ∀ᵐ z ∂m3, Summable (fun m => g m z) := by
  obtain ⟨_,_,hh⟩ := ae_hasSum_of_norm_sum g hg hgs
  exact hh.mono fun _ hz => hz.summable

theorem project_l1_sum (f : ℕ → ℤ_[3] → ℝ) (hi : ∀ m, Integrable (f m) m3)
    (b : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable (fun k : ℕ => ((k:ℝ)+1) * b k))
    (h : ∀ m k, levelError (cylinderMass m3 res3 (f m)) k ≤ b k) :
    Summable (fun m => ∫ z, |f m z - project (f m) m z| ∂m3) := by
  have hbs : Summable b := Summable.of_nonneg_of_le hb0 (fun k =>
    le_mul_of_one_le_left (hb0 k) (by linarith [Nat.cast_nonneg (α := ℝ) k])) hb
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (fun m => ?_) (summable_tails b hb0 hb)
  have he := Summable.of_nonneg_of_le (levelError_nonneg _) (h m) hbs
  refine (project_l1 (hi m) he m).trans ?_
  have hinj : Function.Injective (fun k => m + k) := fun _ _ e => Nat.add_left_cancel e
  exact (he.comp_injective hinj).tsum_le_tsum (fun k => h m (m+k)) (hbs.comp_injective hinj)

theorem project_sum_ae (f : ℕ → ℤ_[3] → ℝ) (hi : ∀ m, Integrable (f m) m3)
    (b : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable (fun k : ℕ => ((k:ℝ)+1) * b k))
    (h : ∀ m k, levelError (cylinderMass m3 res3 (f m)) k ≤ b k) :
    ∀ᵐ z ∂m3, Summable (fun m => f m z - project (f m) m z) :=
  ae_sum_of_norm_sum (fun m z => f m z - project (f m) m z)
    (fun m => (hi m).sub (project_integrable (f m) m)) (project_l1_sum f hi b hb0 hb h)

theorem project_ae (f : ℕ → ℤ_[3] → ℝ) (hi : ∀ m, Integrable (f m) m3)
    (b : ℕ → ℝ) (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable (fun k : ℕ => ((k:ℝ)+1) * b k))
    (h : ∀ m k, levelError (cylinderMass m3 res3 (f m)) k ≤ b k) :
    ∀ᵐ z ∂m3, Tendsto (fun m => f m z - project (f m) m z) atTop (𝓝 0) :=
  (project_sum_ae f hi b hb0 hb h).mono fun _ hz => hz.tendsto_atTop_zero

end
end RL
