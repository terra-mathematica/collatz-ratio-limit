import GapChoice

/-!
Applying the arithmetic estimate to the two centered trit weights yields
joint convergence at every positive integer, including possible periodic
roots. No integer-root or mixing hypothesis remains in the limits.
-/

namespace IntegerRoots.Gap
open RL Cuts Finset Filter
open scoped Classical Topology
noncomputable section

namespace Mix

def dual (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

theorem dual_le (v : ℝ) : |dual v| ≤ 1 := by unfold dual; split <;> norm_num

theorem dual_mul (v : ℝ) : v * dual v = |v| := by
  unfold dual
  split
  · rename_i h
    rw [abs_of_nonneg h,mul_one]
  rename_i h
  rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]

theorem sign_reindex (n : ℕ) (S : Finset (List ℕ)) (u : ℕ → ℝ) :
    (∑ p ∈ S.image clock, |mass n S u p|) =
      ∑ w ∈ S, u (label3 n w) *
        (gain w * dual (mass n S u (clock w))) := by
  apply Finset.sum_image'
  intro w _
  rw [← dual_mul]
  let c := dual (mass n S u (clock w))
  change (∑ v ∈ S with clock v = clock w, gain v * u (label3 n v))*c = _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v hv
  rw [(mem_filter.mp hv).2]
  unfold c
  ring

theorem mass_reindex {n : ℕ} (hn : 0 < n) (a : ℕ)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) (u : ℕ → ℝ)
    (b : Trit 1 → ℝ) (hb : ∀ x : ℕ, u (x%9) = b x) (e : ℕ × ℕ → ℝ) :
    (∑ w ∈ block n a y, u (label3 n w)*(gain w*e (clock w))) =
      markedTotal a n y e b := by
  let f := fun w => value n w - 2^a
  have hm : ∀ w ∈ block n a y, f w ∈ range (2^a) := by
    intro w hw
    obtain ⟨_,hl,hh⟩ := (mem_block hn hy hu _ _).mp hw
    rw [pow_succ] at hh
    unfold f
    apply mem_range.mpr
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have hS : ((block n a y).filter (fun w => f w = i)) = bag n y (2^a+i) := by
    ext w
    rw [mem_filter,mem_block hn hy hu,bag,mem_filter,pow_succ]
    unfold f
    constructor
    · rintro ⟨⟨hw,hl,hh⟩,he⟩
      exact ⟨hw,by omega⟩
    rintro ⟨hw,he⟩
    exact ⟨⟨hw,by omega⟩,by omega⟩
  rw [hS,charge,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  obtain ⟨hw',hv⟩ := mem_filter.mp hw
  rw [label_value ((mem_words hy hu).mp hw').1,hb,hv]

def trit₁ (z : Trit 1) := τ z.val
def trit₂ (z : Trit 1) := δ z.val

theorem trit₁_eq (x : ℕ) : τ (x%9) = trit₁ x := by
  simp only [trit₁,τ,ZMod.val_natCast,pow_one,Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9),
    Nat.mod_mod]

theorem trit₂_eq (x : ℕ) : δ (x%9) = trit₂ x := by
  simp only [trit₂,δ,ZMod.val_natCast,pow_one,Nat.mod_mod_of_dvd x (by decide : 3 ∣ 9),
    Nat.mod_mod]

private theorem trit_values (f : Trit 1 → ℝ) :
    (∑ z, f z) = f 0 + (f 1 + f 2) := by
  change (∑ z : ZMod 3, f z) = _
  have he : (Finset.univ : Finset (ZMod 3)) = {0,1,2} := by decide
  rw [he,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]

theorem trit₁_zero : ∑ z, trit₁ z = 0 := by
  rw [trit_values]
  have h₀ : (0:Trit 1).val = 0 := by decide
  have h₁ : (1:Trit 1).val = 1 := by decide
  have h₂ : (2:Trit 1).val = 2 := by decide
  norm_num [trit₁,h₀,h₁,h₂,τ]

theorem trit₂_zero : ∑ z, trit₂ z = 0 := by
  rw [trit_values]
  have h₀ : (0:Trit 1).val = 0 := by decide
  have h₁ : (1:Trit 1).val = 1 := by decide
  have h₂ : (2:Trit 1).val = 2 := by decide
  norm_num [trit₂,h₀,h₁,h₂,δ]

/-- Uniform in the height and valid with all returns. The implied
constant may depend on the target n. -/
theorem octave_square {n : ℕ} (hn : 0 < n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ a : ℕ, N ≤ a → ∀ y : ℝ, 0 < y → y ≤ 1 →
      variation n (block n a y) ≤ C/((a:ℝ)+1)^2 := by
  obtain ⟨C,hc,N,H⟩ := marked_square hn
  refine ⟨C+C,by positivity,N,?_⟩
  intro a ha y hy hu
  let S := block n a y
  let e (u : ℕ → ℝ) := fun p => dual (mass n S u p)
  have he (u) (p) : |e u p| ≤ 1 := dual_le _
  have H' := H a ha y hy hu
  have h₁ := H' (e τ) (he τ) trit₁ trit₁_zero (fun z => τ_abs z.val)
  have h₂ := H' (e δ) (he δ) trit₂ trit₂_zero (fun z => δ_abs z.val)
  rw [← mass_reindex hn a hy hu τ trit₁ trit₁_eq] at h₁
  rw [← mass_reindex hn a hy hu δ trit₂ trit₂_eq] at h₂
  rw [variation,Finset.sum_add_distrib,sign_reindex,sign_reindex,add_div]
  exact add_le_add (le_abs_self _ |>.trans h₁) (le_abs_self _ |>.trans h₂)

end Mix

theorem octaves_unconditional {n : ℕ} (hn : 0 < n) : Octaves n := by
  obtain ⟨C,hc,N,H⟩ := Mix.octave_square hn
  apply octaves_of_square (N:=N) hc
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with y hy hu
  exact fun a ha => H a ha y hy hu.le

theorem limits_unconditional {n : ℕ} (hn : 0 < n) :
    ∃ B, Tendsto (digit n) atTop (𝓝 B) ∧
      Tendsto (fun y => R y n) (𝓝[>] (0:ℝ)) (𝓝 B) ∧
      Tendsto (fun y => y*M y n) (𝓝[>] (0:ℝ)) (𝓝 (cStar * B)) :=
  limits_of_octaves hn (octaves_unconditional hn)

theorem error_unconditional {n : ℕ} (hn : 0 < n) :
    Tendsto (fun y => y*M y n - cStar * R y n) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  error_limit (tight_of_localized hn (localized_of_octaves hn (octaves_unconditional hn)))

end
end IntegerRoots.Gap
