import GapOctaves

/-!
Terra Mathematica. Compare Collatz Collective claim 25 for a different
route to finite variation. Tightness controls independent signs in all
odd layers beyond a fixed cutoff. Pass to the limit at finite endpoints.
-/
namespace IntegerRoots.Gap
open RL Cuts Finset Filter
open scoped Classical Topology
noncomputable section

def approxTrace (n k : ℕ) (y : ℝ) :=
  1 + ∑ w ∈ early n y k, gain w * δ (label3 n w)

theorem approx_diff {k l : ℕ} (hk : k ≤ l) (n : ℕ) (y : ℝ) :
    approxTrace n (l+1) y - approxTrace n l y =
      ∑ p ∈ (late n y k).image clock,
        if p.2 = l then mass n (late n y k) δ p else 0 := by
  let f := fun w : List ℕ => gain w * δ (label3 n w)
  let S := late n y k
  have he : (∑ p ∈ S.image clock, if p.2 = l then mass n S δ p else 0)
          = ∑ w ∈ S, if w.length = l then f w else 0 := by
    apply Finset.sum_image'
    intro w _
    by_cases hw : w.length = l
    · simp only [clock,hw,ite_true,mass]
      apply Finset.sum_congr (by rfl)
      intro u hu
      have hh := (mem_filter.mp hu).2
      have hs : u.length = l := congrArg Prod.snd hh
      simp only [hs,ite_true,f]
    · rw [ite_eq_right (by exact hw)]
      symm
      apply Finset.sum_eq_zero
      intro u hu
      have hs : u.length = w.length := congrArg Prod.snd (mem_filter.mp hu).2
      simp [hs,hw]
  rw [he,approxTrace,approxTrace,add_sub_add_left_eq_sub,early,early]
  unfold S late
  rw [sum_filter,sum_filter,sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro w _
  unfold f
  split_ifs <;> first | ring1 | omega

theorem finite_variation (n k m : ℕ) (y : ℝ) :
    ∑ i ∈ range m, |approxTrace n (i+k+1) y - approxTrace n (i+k) y| ≤
      variation n (late n y k) := by
  let S := late n y k
  have hf (i : ℕ) :
      |approxTrace n (i+k+1) y - approxTrace n (i+k) y| ≤
      ∑ p ∈ S.image clock, if p.2 = i+k then |mass n S δ p| else 0 := by
    rw [approx_diff (show k ≤ i+k by omega)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro p _
    unfold S; split <;> simp
  apply (Finset.sum_le_sum (s:=range m) (fun i _ => hf i)).trans
  rw [Finset.sum_comm]
  apply sum_le_sum
  intro p _
  apply le_add_of_nonneg_of_le (abs_nonneg _)
  by_cases hk : k ≤ p.2
  · have hh (i : ℕ) : p.2 = i+k ↔ p.2-k = i := by omega
    simp only [hh,Finset.sum_ite_eq]
    split <;> first | exact le_rfl | exact abs_nonneg _
  · have hh (i : ℕ) : p.2 ≠ i+k := by omega
    simp [hh]

theorem trace_variation_of_tight {n : ℕ} (ht : Tight n) :
    Summable fun k : ℕ => |digit n (k+1) - digit n k| := by
  obtain ⟨k,hk⟩ := (ht 1 (by norm_num)).exists
  apply (summable_nat_add_iff k).mp
  apply summable_of_sum_range_le (c:=1) (fun i => abs_nonneg _)
  intro m
  have h (i : ℕ) : Tendsto (fun y =>
      |approxTrace n (i+k+1) y - approxTrace n (i+k) y|) (𝓝[>] 0)
      (𝓝 |digit n (i+k+1)-digit n (i+k)|) :=
    ((early_exit_limit n _).sub (early_exit_limit n _)).abs
  exact le_of_tendsto (tendsto_finsetSum (range m) (fun i _ => h i))
    (hk.mono fun y hy => (finite_variation n k m y).trans hy)

theorem trace_variation_of_octaves {n : ℕ} (hn : 0 < n) (ho : Octaves n) :
    Summable fun k : ℕ => |digit n (k+1) - digit n k| :=
  trace_variation_of_tight (tight_of_localized hn (localized_of_octaves hn ho))

end
end IntegerRoots.Gap
