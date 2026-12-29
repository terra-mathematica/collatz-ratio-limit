import OctaveLimit

/-!
Terra Mathematica, 29 December 2026.
Maximal gain records and a finite pair criterion for orbit boundedness.
The records are maximal among all roots in (Y, 2Y], before any depth test.
The quadratic criterion also works with no residue or depth test at all.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

/-- No larger label through 2Y is reached from n at a gain record.
Membership in starts includes time zero, so the left endpoint is open. -/
def lastRecord (Y n : ℕ) : Prop := ∀ m ∈ Ioc n (2*Y), n ∉ starts m

/-- Last records up to the upper endpoint of this interval. -/
def maxRoots (Y : ℕ) : Finset ℕ :=
  (Ioc Y (2*Y)).filter (lastRecord Y)

/-- Apply the threefold cutoff only after determining maximality. -/
def deepRoots (Y : ℕ) : Finset ℕ := (maxRoots Y).filter candidate3

/-- The intrinsic record criterion does not need the explicit date cutoff. -/
theorem mem_starts_record {x n : ℕ} :
    x ∈ starts n ↔ 0 < x ∧ ∃ t : ℕ, T^[t] x = n ∧ within x t 1 := by
  constructor
  · intro hm
    obtain ⟨hi,t,_,ht,hg⟩ := mem_filter.mp hm
    exact ⟨(mem_Icc.mp hi).1,t,ht,(record_iff x t).mp hg⟩
  rintro ⟨hx,t,ht,hg⟩
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hx,record_range hx ht hg⟩,
    t,record_time hx ht hg,ht,(record_iff x t).mpr hg⟩

theorem starts_self {n : ℕ} (hn : 0 < n) : n ∈ starts n := by
  refine mem_starts_record.mpr ⟨hn,0,rfl,?_⟩
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi,one_mul]

/-- A record followed by a record is a record. -/
theorem starts_nested {n m : ℕ} (hn : n ∈ starts m) : starts n ⊆ starts m := by
  obtain ⟨_,s,hs,hb⟩ := mem_starts_record.mp hn
  intro x hx
  obtain ⟨hp,t,ht,ha⟩ := mem_starts_record.mp hx
  refine mem_starts_record.mpr ⟨hp,t+s,?_,?_⟩
  · rw [Nat.add_comm,Function.iterate_add_apply,ht,hs]
  intro j hj
  rw [one_mul,G_add,ht]
  by_cases h : j ≤ t
  · have H := ha j h
    have H' := hb 0 (Nat.zero_le _)
    rw [one_mul] at H
    rw [G_zero,one_mul] at H'
    exact H.trans (le_mul_of_one_le_right (G_pos _ _).le H')
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ j by omega)
  rw [G_add,ht]
  have H := hb k (by omega)
  rw [one_mul] at H
  exact mul_le_mul_of_nonneg_left H (G_pos _ _).le

/-- The suffix of the later record shows that the earlier root is a start. -/
theorem starts_meet {x n m : ℕ} (hx : x ∈ starts n) (hy : x ∈ starts m) :
    n ∈ starts m ∨ m ∈ starts n := by
  obtain ⟨hp,t,ht,ha⟩ := mem_starts_record.mp hx
  obtain ⟨_,s,hs,hb⟩ := mem_starts_record.mp hy
  subst n
  subst m
  rcases le_total t s with h|h
  · left
    refine mem_starts_record.mpr ⟨iterate_pos hp _,s-t,?_,suffix_record hb h⟩
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel h]
  right
  refine mem_starts_record.mpr ⟨iterate_pos hp _,t-s,?_,suffix_record ha h⟩
  rw [← Function.iterate_add_apply,Nat.sub_add_cancel h]

theorem maxRoots_range {Y n : ℕ} (hn : n ∈ maxRoots Y) : Y < n ∧ n ≤ 2*Y :=
  mem_Ioc.mp (mem_filter.mp hn).1

/-- Distinct maximal roots cannot share a start, even at different dates. -/
theorem maxRoots_disjoint (Y : ℕ) : (maxRoots Y : Set ℕ).PairwiseDisjoint starts := by
  intro n hn m hm hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases starts_meet hx hy with h|h
  · have hle := (mem_Icc.mp (mem_filter.mp h).1).2
    exact (mem_filter.mp hn).2 m (mem_Ioc.mpr ⟨lt_of_le_of_ne hle hne,
      (maxRoots_range hm).2⟩) h
  have hle := (mem_Icc.mp (mem_filter.mp h).1).2
  exact (mem_filter.mp hm).2 n (mem_Ioc.mpr ⟨lt_of_le_of_ne hle hne.symm,
    (maxRoots_range hn).2⟩) h

/-- Ascend an arbitrary tree to a maximal tree in the same interval. -/
theorem maxRoots_cover {n Y : ℕ} (hl : Y < n) (hr : n ≤ 2*Y) :
    ∃ m ∈ maxRoots Y, n ∈ starts m := by
  let S := (Ioc Y (2*Y)).filter fun m => n ∈ starts m
  have hs : S.Nonempty :=
    ⟨n, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hr⟩,starts_self (by omega)⟩⟩
  let m := S.max' hs
  obtain ⟨hi,hj⟩ := mem_filter.mp (show m ∈ S from S.max'_mem hs)
  refine ⟨m,mem_filter.mpr ⟨hi,?_⟩,hj⟩
  intro p hq hh
  obtain ⟨hp,hp'⟩ := mem_Ioc.mp hq
  have he : p ∈ S := mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨lt_trans (mem_Ioc.mp hi).1 hp,hp'⟩,starts_nested hh hj⟩
  exact hp.not_ge (S.le_max' p he)

/-- Every start belongs to the interval [1, 2Y] and occurs at most once. -/
theorem maximal_packing {Y : ℕ} {S : Finset ℕ} (hs : S ⊆ maxRoots Y) :
    ∑ n ∈ S, (starts n).card ≤ 2*Y := by
  have hd : (S : Set ℕ).PairwiseDisjoint starts :=
    fun _ hi _ hj hne => maxRoots_disjoint Y (hs hi) (hs hj) hne
  have hu : S.biUnion starts ⊆ Icc 1 (2*Y) := by
    intro x h
    obtain ⟨n,hn,hx⟩ := mem_biUnion.mp h
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_filter.mp hx).1
    exact mem_Icc.mpr ⟨ha,hb.trans (maxRoots_range (hs hn)).2⟩
  rw [← card_biUnion hd]
  simpa [Nat.card_Icc] using card_le_card hu


/-- Every sufficiently high interval has a deep maximal root of uniformly
positive relative size if some positive orbit is unbounded. -/
theorem escape_maximal (he : ¬ BoundedOrbits) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop, ∃ m ∈ deepRoots Y, c*m < M 1 m := by
  obtain ⟨a,ha,H⟩ := escape_octaves he
  have hc : 0 < a/2 := by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (tiny_off_candidate3 hc)
  refine ⟨a/2,hc,?_⟩
  filter_upwards [H,eventually_ge_atTop N] with Y hY hB
  obtain ⟨n,hl,hr,_,h⟩ := hY
  obtain ⟨m,hm,hn⟩ := maxRoots_cover hl hr
  obtain ⟨hm₁,hm₂⟩ := maxRoots_range hm
  have hnm : M 1 n ≤ M 1 m := by
    rw [count_starts (show 0 < n by omega),count_starts (show 0 < m by omega)]
    exact Nat.cast_le.mpr (card_le_card (starts_nested hn))
  have hmn : (m:ℝ) ≤ 2*n := by exact_mod_cast (show m ≤ 2*n by omega)
  have he' : a/2*m < M 1 m := by
    have hh := mul_le_mul_of_nonneg_left hmn hc.le
    linarith
  refine ⟨m,mem_filter.mpr ⟨hm,?_⟩,he'⟩
  by_contra hf
  exact he'.not_ge (hN m (by omega) hf).le

/-- It suffices to check only maximal trees with the threefold cutoff
along some unbounded sequence of intervals. -/
theorem bounded_iff_maximal :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      ∀ m ∈ deepRoots Y, k*(starts m).card < m := by
  constructor
  · intro h k hk B
    obtain ⟨Y,hY,hy⟩ := bounded_iff_integer_octaves.mp h k hk B
    refine ⟨Y,hY,?_⟩
    intro m hm
    obtain ⟨hp,hq⟩ := mem_filter.mp hm
    exact hy m (maxRoots_range hp).1 (maxRoots_range hp).2 hq
  intro h
  by_contra he
  obtain ⟨c,hc,H⟩ := escape_maximal he
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  have hk' : (0:ℝ) < k := (one_div_pos.mpr hc).trans hk
  obtain ⟨Y,hY,hy⟩ := h k (by exact_mod_cast hk') N
  obtain ⟨m,hm,he'⟩ := hN Y hY
  have hpm := (maxRoots_range (mem_filter.mp hm).1).1
  have hu : (k:ℝ)*((starts m).card:ℝ) < m := by exact_mod_cast hy m hm
  rw [← count_starts (show 0 < m by omega),mul_comm,← lt_div_iff₀ hk',
    ← inv_mul_eq_div,← one_div] at hu
  have hkc : 1/(k:ℝ) < c := by
    rw [div_lt_iff₀ hk',mul_comm]
    exact (div_lt_iff₀ hc).mp hk
  exact he'.not_ge (hu.le.trans (mul_le_mul_of_nonneg_right hkc.le (Nat.cast_nonneg _)))

/-- Ordered pairs, including the diagonal, with multiplicity over roots. -/
def pairCount (S : Finset ℕ) : ℕ := ∑ m ∈ S, (starts m).card ^ 2

theorem deep_subset_max (Y : ℕ) : deepRoots Y ⊆ maxRoots Y := filter_subset _ _

/-- Packing controls the total pair count by the largest tree size. -/
theorem pairCount_small (h : BoundedOrbits) (k : ℕ) (hk : 0 < k) :
    ∀ᶠ Y : ℕ in atTop, ∀ S ⊆ maxRoots Y, k * pairCount S < Y^2 := by
  obtain ⟨N,hN⟩ := bounded_iff_integer_counts.mp h (8*k) (by omega)
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with Y hY hY'
  intro S hs
  have hle : 8*(k*pairCount S) ≤ 2*Y*(∑ n ∈ S, (starts n).card) := by
    rw [pairCount,mul_sum,mul_sum,mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hl,hr⟩ := maxRoots_range (hs hn)
    calc
      _ = (8*k*(starts n).card)*(starts n).card := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ((hN n (by omega)).le.trans hr)
  apply Nat.lt_of_mul_lt_mul_left (a:=8)
  refine lt_of_le_of_lt (hle.trans (Nat.mul_le_mul_left _ (maximal_packing hs))) ?_
  nlinarith

/-- A lower-limit test for any family obtained from all maximal roots by
deleting some or all of those which fail the threefold test. -/
theorem bounded_iff_pair_dips_on (S : ℕ → Finset ℕ)
    (hl : ∀ Y, deepRoots Y ⊆ S Y) (hr : ∀ Y, S Y ⊆ maxRoots Y) :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      k * pairCount (S Y) < Y^2 := by
  constructor
  · intro h k hk B
    obtain ⟨N,hN⟩ := eventually_atTop.mp (pairCount_small h k hk)
    exact ⟨max B N,le_max_left _ _,hN _ (le_max_right B N) _ (hr _)⟩
  intro h
  apply bounded_iff_maximal.mpr
  intro k hk B
  obtain ⟨Y,hY,hy⟩ := h (k^2) (by positivity) B
  refine ⟨Y,hY,?_⟩
  intro m hm
  have hc : (starts m).card ^ 2 ≤ pairCount (S Y) :=
    Finset.single_le_sum (f:=fun i => (starts i).card ^ 2)
      (fun _ _ => Nat.zero_le _) (hl Y hm)
  have hb : (k*(starts m).card)^2 < Y^2 := by
    rw [mul_pow]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hc) hy
  exact ((sq_lt_sq₀ (Nat.zero_le _) (Nat.zero_le _)).mp hb).trans
    (maxRoots_range (deep_subset_max Y hm)).1

theorem bounded_iff_maximal_pairs :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      k * pairCount (maxRoots Y) < Y^2 :=
  bounded_iff_pair_dips_on maxRoots deep_subset_max (fun _ => Subset.rfl)

theorem bounded_iff_deep_pairs :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      k * pairCount (deepRoots Y) < Y^2 :=
  bounded_iff_pair_dips_on deepRoots (fun _ => Subset.rfl) deep_subset_max


/-- The order on the two starts matters. The times may differ. The union
counts each pair only once regardless of how many endpoints are shared. -/
def commonPairs (Y : ℕ) : Finset (ℕ × ℕ) :=
  (Ioc Y (2*Y)).biUnion fun n => starts n ×ˢ starts n

theorem mem_commonPairs (Y x y : ℕ) :
    (x,y) ∈ commonPairs Y ↔ 0 < x ∧ 0 < y ∧
      ∃ n : ℕ, Y < n ∧ n ≤ 2*Y ∧
        (∃ i < n, T^[i] x = n ∧ recordAt x i) ∧
        (∃ j < n, T^[j] y = n ∧ recordAt y j) := by
  constructor
  · intro h
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨ax,hx'⟩ := mem_filter.mp hx
    obtain ⟨ay,hy'⟩ := mem_filter.mp hy
    exact ⟨(mem_Icc.mp ax).1,(mem_Icc.mp ay).1,n,(mem_Ioc.mp hn).1,
      (mem_Ioc.mp hn).2,hx',hy'⟩
  rintro ⟨hx,hy,n,hl,hr,⟨i,_,hi,ha⟩,j,_,hj,hb⟩
  exact mem_biUnion.mpr ⟨n,mem_Ioc.mpr ⟨hl,hr⟩,mem_product.mpr
    ⟨mem_starts_record.mpr ⟨hx,i,hi,(record_iff _ _).mp ha⟩,
      mem_starts_record.mpr ⟨hy,j,hj,(record_iff _ _).mp hb⟩⟩⟩

/-- Removal of dominated roots loses no pairs. -/
theorem commonPairs_maximal (Y : ℕ) :
    commonPairs Y = (maxRoots Y).biUnion fun n => starts n ×ˢ starts n := by
  ext p
  constructor
  · intro h
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp h
    obtain ⟨hl,hr⟩ := mem_Ioc.mp hn
    obtain ⟨m,hm,hc⟩ := maxRoots_cover hl hr
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_biUnion.mpr ⟨m,hm,mem_product.mpr ⟨starts_nested hc hx,starts_nested hc hy⟩⟩
  intro h
  obtain ⟨n,hn,hp⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨n,(mem_filter.mp hn).1,hp⟩

/-- The union count is exactly the sum of the squares over maximal roots. -/
theorem commonPairs_card (Y : ℕ) :
    (commonPairs Y).card = pairCount (maxRoots Y) := by
  have hd : (maxRoots Y : Set ℕ).PairwiseDisjoint (fun n => starts n ×ˢ starts n) := by
    intro n hn m hm hne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact Finset.disjoint_left.mp (maxRoots_disjoint Y hn hm hne)
      (mem_product.mp hp).1 (mem_product.mp hq).1
  rw [commonPairs_maximal,card_biUnion hd,pairCount]
  simp only [card_product,pow_two]

/-- A criterion using only finite pairs. Neither maximality nor a
residue or depth restriction occurs in the definition of commonPairs. -/
theorem bounded_iff_commonPairs :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      k * (commonPairs Y).card < Y^2 := by
  simp only [commonPairs_card]
  exact bounded_iff_maximal_pairs

/-- Even the full limit vanishes if the lower limit is zero. -/
theorem bounded_iff_pair_limit_on (S : ℕ → Finset ℕ)
    (hl : ∀ Y, deepRoots Y ⊆ S Y) (hr : ∀ Y, S Y ⊆ maxRoots Y) :
    BoundedOrbits ↔ Tendsto (fun Y : ℕ => (pairCount (S Y):ℝ)/(Y:ℝ)^2) atTop (𝓝 0) := by
  constructor
  · intro h
    apply tendsto_order.mpr
    constructor
    · intro a ha
      filter_upwards with Y
      exact ha.trans_le (by positivity)
    intro ε he
    obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
    have hk' : (0:ℝ) < k := (one_div_pos.mpr he).trans hk
    have hc : 1/(k:ℝ) < ε := by
      rw [div_lt_iff₀ hk',mul_comm]
      exact (div_lt_iff₀ he).mp hk
    filter_upwards [pairCount_small h k (by exact_mod_cast hk'),
      eventually_gt_atTop 0] with Y hY hY'
    refine lt_trans ?_ hc
    rw [div_lt_div_iff₀ (by positivity) hk',one_mul,mul_comm]
    exact_mod_cast hY _ (hr Y)
  intro h
  apply (bounded_iff_pair_dips_on S hl hr).mpr
  intro k hk B
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  obtain ⟨Y,hY,hY',hε⟩ := ((eventually_ge_atTop B).and ((eventually_gt_atTop 0).and
    ((tendsto_order.mp h).2 (1/k) (by positivity)))).exists
  refine ⟨Y,hY,?_⟩
  rw [div_lt_div_iff₀ (by positivity) hk',one_mul,mul_comm] at hε
  exact_mod_cast hε

/-- The normalizing square is that of the lower endpoint Y. Dividing by
(2Y)^2 instead gives the probability for two independent uniform starts. -/
theorem bounded_iff_commonPairs_limit :
    BoundedOrbits ↔ Tendsto (fun Y : ℕ => ((commonPairs Y).card:ℝ)/(Y:ℝ)^2)
      atTop (𝓝 0) := by
  simp only [commonPairs_card]
  exact bounded_iff_pair_limit_on maxRoots deep_subset_max (fun _ => Subset.rfl)

theorem bounded_iff_deep_pairs_limit :
    BoundedOrbits ↔ Tendsto (fun Y : ℕ => (pairCount (deepRoots Y):ℝ)/(Y:ℝ)^2)
      atTop (𝓝 0) :=
  bounded_iff_pair_limit_on deepRoots (fun _ => Subset.rfl) deep_subset_max

end
end IntegerRoots.Gap.Uniform

