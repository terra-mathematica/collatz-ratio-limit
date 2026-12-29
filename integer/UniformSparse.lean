import UniformSieve
import UniformPacking

/-!
For targets in the half-open octave (2^(a-1), 2^a] the required
depth is exactly a. Every accepted path of this length begins below
2^a and has gain strictly above one. The count follows from the
exact fair-bit moment on a full input period.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

theorem gain_strict {a x : ℕ} (ha : 0 < a) (hc : within x a 1) : 1 < G x a := by
  have hh := hc 0 (Nat.zero_le _)
  rw [G_zero,one_mul] at hh
  refine lt_of_le_of_ne hh ?_
  intro he
  rw [G,eq_div_iff (by positivity),one_mul] at he
  have hv : (2:ℕ)^a = 3^(oddCount x a) := by exact_mod_cast he
  have ht : 2 ∣ 3^(oddCount x a) := hv ▸ dvd_pow_self 2 ha.ne'
  have hu := Nat.mod_eq_zero_of_dvd ht
  rw [Nat.pow_mod,show 3%2=1 by decide,one_pow] at hu
  contradiction

theorem watch_depth {a n : ℕ} (hn : n ∈ Ioc (2^(a-1)) (2^a)) : Nat.clog 2 n = a := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
  have ha := Nat.clog_le_of_le_pow hu
  by_contra he
  exact (not_le_of_gt hl) ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (by omega))

theorem watch_witness {a n : ℕ} (hn : n ∈ Ioc (2^(a-1)) (2^a)) (hw : watch n) :
    ∃ x ∈ range (2^a), 1 < G x a ∧ T^[a] x = n := by
  obtain ⟨_,x,hx,ht,hc⟩ := hw
  rw [watch_depth hn] at ht hc
  obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hn
  have ha : 0 < a := by
    by_contra! h
    rw [show a = 0 by omega] at hl hu
    norm_num at hl hu
    omega
  have hg := gain_strict ha hc
  have hv := orbit_identity hx a
  rw [ht] at hv
  have hs : (x:ℝ) < n := calc
    _ < (x:ℝ)*G x a := lt_mul_of_one_lt_right (by positivity) hg
    _ = _ := hv
    _ ≤ _ := mul_le_of_le_one_right (Nat.cast_nonneg _) (factor_le _ _)
  exact ⟨x,Finset.mem_range.mpr ((by exact_mod_cast hs : x < n).trans_le hu),hg,ht⟩

theorem watch_sparse (a : ℕ) :
    (((Ioc (2^(a-1)) (2^a)).filter watch).card:ℝ) ≤ 2^a*(31/32:ℝ)^a := by
  let S := (range (2^a)).filter (fun x => 1 < G x a)
  have he : Set.SurjOn (T^[a]) (↑S : Set ℕ)
      (↑((Ioc (2^(a-1)) (2^a)).filter watch) : Set ℕ) := by
    intro n hn
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hn
    obtain ⟨x,hx,hg,ht⟩ := watch_witness ha hb
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,hg⟩,ht⟩
  have hu (x : ℕ) : G (2^a+x) a = G x a := by
    have hh := odd_stride x a 1
    rw [Nat.mul_one,Nat.add_comm] at hh
    unfold G
    rw [hh]
  have hh := rare_gain (le_refl a)
  simp_rw [hu] at hh
  rw [Finset.sum_boole] at hh
  exact le_trans (by exact_mod_cast Finset.card_le_card_of_surjOn _ he) hh

end
end IntegerRoots.Gap.Uniform

#print axioms IntegerRoots.Gap.Uniform.watch_sparse
