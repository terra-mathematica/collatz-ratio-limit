import RatioLimit.Results

/-!
Project integrable densities onto the first n digits. The remainder has
zero cylinder masses up to depth n and the original increments thereafter.
-/

namespace RL
open MeasureTheory Filter Finset
open scoped Topology
noncomputable section

def project (f : ℤ_[3] → ℝ) (n : ℕ) (z : ℤ_[3]) :=
  (3:ℝ)^n * cylinderMass m3 res3 f n (res3 n z)

theorem project_integrable (f : ℤ_[3] → ℝ) (n : ℕ) : Integrable (project f n) m3 :=
  integrable_res3 n (fun x => (3:ℝ)^n * cylinderMass m3 res3 f n x)

theorem project_mass (f : ℤ_[3] → ℝ) {n k : ℕ} (h : n ≤ k) (x : ZMod (3^k)) :
    cylinderMass m3 res3 (project f n) k x =
      (1 / (3:ℝ)^k) * ((3:ℝ)^n * cylinderMass m3 res3 f n x.cast) := by
  let c := (3:ℝ)^n * cylinderMass m3 res3 f n x.cast
  calc
    _ = ∫ _ in {z | res3 k z = x}, c ∂m3 := by
      apply setIntegral_congr_fun (measurable_cylinder res3_generate k x)
      intro z hz
      have hh : res3 n z = (x.cast : ZMod (3^n)) := by
        rw [← res3_cast h, show res3 k z = x from hz]
      unfold project
      rw [hh]
    _ = _ := by rw [setIntegral_const, smul_eq_mul, m3_cylinder]


theorem remainder_zero {f : ℤ_[3] → ℝ} (hf : Integrable f m3) (n k : ℕ) (h : k ≤ n) :
    ∀ x, cylinderMass m3 res3 (fun z => f z - project f n z) k x = 0 := by
  induction h using Nat.decreasingInduction with
  | self =>
    intro x
    have hc : cylinderMass m3 res3 (fun z => f z - project f n z) n x =
        cylinderMass m3 res3 f n x - cylinderMass m3 res3 (project f n) n x :=
      integral_sub hf.integrableOn (project_integrable f n).integrableOn
    rw [hc, project_mass f le_rfl, ZMod.cast_id]
    field_simp
    ring
  | of_succ k _ ih =>
    intro x
    rw [← cylinderMass_refine m3 res3 (fun z => f z - project f n z) (measurable_cylinder res3_generate)
      res3_refine (hf.sub (project_integrable f n)) k x]
    simp [ih]

theorem remainder_error_low {f : ℤ_[3] → ℝ} (hf : Integrable f m3) (n k : ℕ) (h : k < n) :
    levelError (cylinderMass m3 res3 (fun z => f z - project f n z)) k = 0 := by
  simp [levelError, trAverage, remainder_zero hf n (k+1) h]

theorem project_fine_translate (f : ℤ_[3] → ℝ) (n k : ℕ) (h : n ≤ k)
    (x : ZMod (3^(k+1))) (i : Fin 3) :
    cylinderMass m3 res3 (project f n) (k+1) (x - (i.val : ZMod (3^(k+1))) * 3^k) =
      cylinderMass m3 res3 (project f n) (k+1) x := by
  have hn : n ≤ k+1 := by omega
  let ψ := ZMod.castHom (pow_dvd_pow 3 hn) (ZMod (3^n))
  have hz : (3:ZMod (3^n))^k = 0 := by
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le h
    have hm := ZMod.natCast_self (3^n)
    push_cast at hm
    rw [hl,pow_add,hm,zero_mul]
  have he : ψ (x - i.val * 3^k) = ψ x := by
    rw [map_sub,map_mul,map_pow,map_ofNat,hz,mul_zero,sub_zero]
  simp only [ψ,ZMod.castHom_apply] at he
  rw [project_mass f hn, project_mass f hn, he]

theorem remainder_error_high {f : ℤ_[3] → ℝ} (hf : Integrable f m3) (n k : ℕ) (h : n ≤ k) :
    levelError (cylinderMass m3 res3 (fun z => f z - project f n z)) k =
      levelError (cylinderMass m3 res3 f) k := by
  have hc (x : ZMod (3^(k+1))) :
      cylinderMass m3 res3 (fun z => f z - project f n z) (k+1) x =
        cylinderMass m3 res3 f (k+1) x - cylinderMass m3 res3 (project f n) (k+1) x :=
    integral_sub hf.integrableOn (project_integrable f n).integrableOn
  unfold levelError
  refine sum_congr rfl ?_
  intro x _
  simp only [trAverage, hc,project_fine_translate f n k h,sum_sub_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  congr 1
  ring

theorem project_l1 {f : ℤ_[3] → ℝ} (hf : Integrable f m3)
    (hs : Summable (levelError (cylinderMass m3 res3 f))) (n : ℕ) :
    (∫ z, |f z - project f n z| ∂m3) ≤ ∑' k, levelError (cylinderMass m3 res3 f) (n+k) := by
  let g := fun z => f z - project f n z
  have hg : Integrable g m3 := hf.sub (project_integrable f n)
  have hg0 : ∫ z, g z ∂m3 = 0 := by
    have hc : {z | res3 0 z = (0 : ZMod (3^0))} = Set.univ :=
      Set.eq_univ_of_forall (fun z => @Subsingleton.elim (ZMod 1) _ _ _)
    have h := remainder_zero hf n 0 n.zero_le 0
    rw [cylinderMass,hc,Measure.restrict_univ] at h
    exact h
  have hgs : Summable (levelError (cylinderMass m3 res3 g)) := by
    refine (summable_nat_add_iff n).mp ?_
    exact ((summable_nat_add_iff n).mpr hs).congr fun k =>
      (remainder_error_high hf n (k+n) (by omega)).symm
  have h := integral_le_levels_of_generate m3 res3 g res3_generate res3_refine hg hgs
  have hz : (∑ k ∈ range n, levelError (cylinderMass m3 res3 g) k) = 0 :=
    sum_eq_zero fun k hk => remainder_error_low hf n k (mem_range.mp hk)
  rw [hg0,abs_zero,zero_add,← hgs.sum_add_tsum_nat_add n,hz,zero_add] at h
  refine h.trans_eq (tsum_congr fun k => ?_)
  rw [Nat.add_comm n k]
  exact remainder_error_high hf n (k+n) (by omega)

end
end RL
