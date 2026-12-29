import GapLocalization

/-!
A summable bound per octave is sufficient. The bound is uniform for all
sufficiently small heights, and absolute values are taken only after
grouping equal clocks. No restriction is imposed on the order of growth
of the number of admissible times or heights.
-/

namespace IntegerRoots.Gap
open RL Cuts Filter
open scoped Topology Classical
noncomputable section

/-- Subadditivity under arbitrary partitions of the finite word set. -/
theorem variation_fiber (n : ℕ) (S : Finset (List ℕ)) (f : List ℕ → ℕ) :
    variation n S ≤ ∑ a ∈ S.image f, variation n (S.filter fun w => f w = a) := by
  let piece := fun a => S.filter fun w => f w = a
  have hh (p : ℕ × ℕ) (b : ℕ → ℝ) :
      |mass n S b p| ≤ ∑ a ∈ S.image f, |mass n (piece a) b p| := by
    have hm : (∑ a ∈ S.image f, mass n (piece a) b p) = mass n S b p := by
      unfold mass piece
      simp only [Finset.sum_filter]
      apply Finset.sum_image'
      intro i _
      simp only [Finset.sum_filter]
    rw [← hm]
    exact Finset.abs_sum_le_sum_abs _ _
  have he (a : ℕ) : variation n (piece a) =
      ∑ p ∈ S.image clock, (|mass n (piece a) τ p| + |mass n (piece a) δ p|) :=
    variation_ambient n (Finset.filter_subset _ _)
  change variation n S ≤ ∑ a ∈ S.image f, variation n (piece a)
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  rw [Finset.sum_add_distrib]
  exact add_le_add (hh p τ) (hh p δ)

def octave (n : ℕ) (w : List ℕ) := Nat.log 2 (value n w)
def block (n a : ℕ) (y : ℝ) := (words n y).filter (fun w => octave n w = a)

theorem mem_block {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y)
    (hu : y ≤ 1) (w : List ℕ) (a : ℕ) :
    w ∈ block n a y ↔
      w ∈ words n y ∧ 2^a ≤ value n w ∧ value n w < 2^(a+1) := by
  rw [block,Finset.mem_filter]
  refine and_congr_right fun hw => ?_
  have hp := value_pos hn ((mem_words hy hu).mp hw).1
  exact Nat.log_eq_iff (Or.inr ⟨by decide,hp.ne'⟩)

theorem octave_sum {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (m : ℕ) {f : ℕ → ℝ} (hs : Summable f) (hf : ∀ a, 0 ≤ f a)
    (hb : ∀ a, m ≤ a → variation n (block n a y) ≤ f a) :
    variation n (high n (2^m-1) y) ≤ ∑' a, f (a+m) := by
  let S := high n (2^m-1) y
  have he (a) (ha : a ∈ S.image (octave n)) : m ≤ a := by
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
    have hh := (Finset.mem_filter.mp hw).2
    exact Nat.le_log_of_pow_le (by decide) (by omega)
  have he' (a) (ha : a ∈ S.image (octave n)) :
      (S.filter fun w => octave n w = a) = block n a y := by
    ext w
    unfold S high block
    simp only [Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    have hp := value_pos hn ((mem_words hy hu).mp h.1).1
    have hx : 2^a ≤ value n w := by
      rw [← h.2]
      exact Nat.pow_log_le_self _ hp.ne'
    have hm : (2:ℕ)^m ≤ 2^a := Nat.pow_le_pow_right (by decide) (he a ha)
    omega
  let g := fun a => a-m
  have hi : Set.InjOn g (↑(S.image (octave n)) : Set ℕ) := by
    intro i hi j hj h
    have := he i hi
    have := he j hj
    unfold g at h
    omega
  have ht : Summable (fun a => f (a+m)) := (summable_nat_add_iff m).mpr hs
  have ht' := ht.sum_le_tsum ((S.image (octave n)).image g) (fun _ _ => hf _)
  rw [Finset.sum_image hi] at ht'
  refine (variation_fiber n S (octave n)).trans (le_trans ?_ ht')
  apply Finset.sum_le_sum
  intro a ha
  have hh : g a + m = a := Nat.sub_add_cancel (he a ha)
  rw [hh,he' a ha]
  exact hb a (he a ha)

/-- Summable majorant for the signed groups at all large octaves. -/
def Octaves (n : ℕ) : Prop :=
  ∃ f : ℕ → ℝ, Summable f ∧ (∀ a, 0 ≤ f a) ∧ ∃ N : ℕ,
    ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ a, N ≤ a → variation n (block n a y) ≤ f a

theorem localized_of_octaves {n : ℕ} (hn : 0 < n) (ho : Octaves n) : Localized n := by
  obtain ⟨f,hs,hf,N,hN⟩ := ho
  intro ε he
  obtain ⟨m,hm,hl⟩ := ((eventually_ge_atTop N).and
    ((tendsto_sum_nat_add f).eventually (gt_mem_nhds he))).exists
  refine ⟨2^m-1,?_⟩
  filter_upwards [hN,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with y hb hy hu
  exact (octave_sum hn (show 0 < y from hy) hu.le m hs hf
    (fun a ha => hb a (hm.trans ha))).trans hl.le

theorem octaves_of_square {n N : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (ho : ∀ᶠ y : ℝ in 𝓝[>] 0, ∀ a, N ≤ a →
      variation n (block n a y) ≤ C / ((a:ℝ)+1)^2) : Octaves n := by
  refine ⟨fun a => C / ((a:ℝ)+1)^2, ?_, fun _ => by positivity, N,ho⟩
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa only [Nat.cast_add,Nat.cast_one,mul_one_div] using h.mul_left C

theorem limits_of_octaves {n : ℕ} (hn : 0 < n) (ht : Octaves n) :
    ∃ B, Tendsto (digit n) atTop (𝓝 B) ∧
      Tendsto (fun y => R y n) (𝓝[>] (0:ℝ)) (𝓝 B) ∧
      Tendsto (fun y => y*M y n) (𝓝[>] (0:ℝ)) (𝓝 (cStar * B)) :=
  limits_of_localized hn (localized_of_octaves hn ht)

theorem ratio_of_octaves {n : ℕ} (hn : 0 < n) (ht : Octaves n)
    {b : ℝ} (hb : 0 < b) (hl : ∀ᶠ k in atTop, b ≤ digit n k) :
    Tendsto (fun y => y*M y n / R y n) (𝓝[>] (0:ℝ)) (𝓝 cStar) :=
  ratio_of_localized hn (localized_of_octaves hn ht) hb hl

end
end IntegerRoots.Gap
