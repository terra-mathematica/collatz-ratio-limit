import FloorUniform

/-!
Terra Mathematica. The lower bound on deep integer residues implies
a common bound at every level on the 3-adic units and almost everywhere
for every representative of the Syracuse density.
-/
namespace IntegerRoots.Gap.Floor
open RL Cuts Filter MeasureTheory
open scoped Topology
noncomputable section

private theorem residue_unit {k : ℕ} (hk : 1 ≤ k) {z : ℤ_[3]} (hz : z ∈ units3) :
    (res3 k z).val % 3 ≠ 0 := by
  change res3 1 z ≠ 0 at hz
  rw [← res3_cast hk, ZMod.cast_eq_val, Ne, ZMod.natCast_eq_zero_iff, pow_one] at hz
  exact fun h => hz (Nat.dvd_of_mod_eq_zero h)

theorem eventual_haar_digit_floor :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ z ∈ units3, b ≤ digit z k := by
  obtain ⟨b,hb,h⟩ := uniform_digit_floor
  refine ⟨b,hb,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with k hd hk
  intro z hz
  have hh := hd _ (residue_unit hk hz)
  have he : res3 k (↑(res3 k z).val) = res3 k z := by
    unfold res3
    rw [map_natCast, ZMod.natCast_zmod_val]
  unfold digit at hh ⊢
  rwa [he] at hh

theorem density_floor :
    ∃ b : ℝ, 0 < b ∧ ∀ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ →
      ∀ᵐ z ∂m3.restrict units3, b ≤ ρ z := by
  obtain ⟨b,hb,h⟩ := eventual_haar_digit_floor
  refine ⟨b,hb,fun ρ hρ => ?_⟩
  filter_upwards [ae_restrict_of_ae (project_rho tao_input hρ),
    ae_restrict_mem units_measurable] with z hp hz
  apply ge_of_tendsto hp
  filter_upwards [h] with k hk
  unfold project
  rw [hρ.2.2.2]
  exact hk _ hz

private theorem digit_zero (z : ℤ_[3]) : digit z 0 = 1 := by
  obtain ⟨ρ,hρ,_⟩ := common_limit
  have h : {x | res3 0 x = res3 0 z} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    change (res3 0 x : ZMod 1) = res3 0 z
    apply ZMod.val_injective
    have hx : (res3 0 x).val < 1 := ZMod.val_lt _
    have hz : (res3 0 z).val < 1 := ZMod.val_lt _
    omega
  rw [digit, ← hρ.2.2.2, cylinderMass, h, setIntegral_univ, hρ.2.2.1, pow_zero, one_mul]

theorem digit_density_floor :
    ∃ b : ℝ, 0 < b ∧ (∀ k : ℕ, ∀ z ∈ units3, b ≤ digit z k) ∧
      (∀ ρ : ℤ_[3] → ℝ, SyracuseDensity ρ → ∀ᵐ z ∂m3.restrict units3, b ≤ ρ z) := by
  obtain ⟨b,hb,h⟩ := density_floor
  refine ⟨min 1 b,lt_min zero_lt_one hb,?_,fun ρ hρ =>
    (h _ hρ).mono fun _ hz => (min_le_right _ _).trans hz⟩
  intro k z hz
  by_cases hk : k = 0
  · rw [hk,digit_zero]
    exact min_le_left _ _
  obtain ⟨ρ,hρ,_⟩ := common_limit
  let S := {w | res3 k w = res3 k z}
  have hs : S ⊆ units3 := by
    intro w hw
    change res3 1 w ≠ 0
    rw [← res3_cast (by omega : 1 ≤ k), show res3 k w = res3 k z from hw,
      res3_cast (by omega : 1 ≤ k)]
    exact hz
  have hp : ∀ᵐ w ∂m3.restrict S, b ≤ ρ w := by
    have hu := (ae_restrict_iff' units_measurable).mp (h _ hρ)
    filter_upwards [ae_restrict_of_ae hu, ae_restrict_mem
      (measurable_cylinder res3_generate k (res3 k z))] with w hw hm
    exact hw (hs hm)
  have hi : (∫ _ in S, b ∂m3) ≤ ∫ w in S, ρ w ∂m3 :=
    integral_mono_ae (integrable_const _) hρ.1.integrableOn hp
  rw [setIntegral_const, smul_eq_mul, show S = {w | res3 k w = res3 k z} from rfl,
    m3_cylinder] at hi
  rw [digit, ← hρ.2.2.2, cylinderMass]
  apply (min_le_right 1 b).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (3:ℝ)^k))
  apply le_of_eq
  field_simp

end
end IntegerRoots.Gap.Floor
