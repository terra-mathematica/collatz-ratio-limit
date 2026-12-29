import UniformRoot
import FloorBase

/-! A record of the forward gain inserts a full capped subtree. -/
namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

theorem count_runs (n : ℕ) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    M y n = ∑ w ∈ words n y, (runLength (height y w):ℝ) := by
  apply mul_left_cancel₀ hy.ne'
  rw [volume_words n hy hu, Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ => by rw [← mul_assoc, gain, normalized_weight]

theorem insert_count {x t : ℕ} (_hx : 0 < x) (ht : 0 < t) (ho : x%2=1)
    (hc : Mix.within x t 1) : M (1 / Mix.G x t) x ≤ M 1 (T^[t] x) := by
  obtain ⟨hm,hf,hv⟩ := word_realized (x:=x) (t:=t) rfl ht ho zero_lt_one le_rfl hc
  obtain ⟨hl,ha⟩ := (mem_words zero_lt_one le_rfl).mp hm
  have hp := one_div_pos.mpr (G_pos x t)
  have hu : 1 / G x t ≤ 1 := div_le_self zero_le_one ((cap_exact x t 1).mp hc).2
  rw [count_runs x hp hu, count_runs _ zero_lt_one le_rfl]
  let f := fun w : List ℕ => w ++ decode x t
  have ih : Set.InjOn f (↑(words x (1/G x t))) :=
    fun _ _ _ _ h => List.append_cancel_right h
  have sub : (words x (1/G x t)).image f ⊆ words (T^[t] x) 1 := by
    intro w hw
    obtain ⟨v,hv',rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨h₁,h₂⟩ := (mem_words hp hu).mp hv'
    rw [mem_words zero_lt_one le_rfl,show f v = v ++ decode x t from rfl,Floor.legal_app,
      survives_cat,hv,decode_height hf]
    exact ⟨⟨hl,h₁⟩,ha,h₂⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg sub
    (f:=fun w => (runLength (height 1 w):ℝ)) (by intros; positivity))
  rw [Finset.sum_image ih]
  exact le_of_eq (Finset.sum_congr rfl fun v _ => by simp only [f,height_cat,decode_height hf])

end
end IntegerRoots.Gap.Uniform
#print axioms IntegerRoots.Gap.Uniform.insert_count
