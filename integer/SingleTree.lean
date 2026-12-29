import MaximalRecords

/-!
Terra Mathematica, 29 December 2026.
From a whole interval to one record tree. Choose the smallest start making a
record in (Y,2Y], then its greatest such endpoint. Neither choice uses the
sizes of the trees. The analytic estimate for an escaping start is applied
at an odd unit in its tail. The start itself need not be a unit.
-/
namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

def destinations (Y x : ℕ) : Finset ℕ :=
  (Ioc Y (2*Y)).filter (fun n => x ∈ starts n)

def eligible (Y : ℕ) : Finset ℕ :=
  (Icc 1 (2*Y)).filter fun x => (destinations Y x).Nonempty

def pickStart (Y : ℕ) : ℕ :=
  if h : (eligible Y).Nonempty then (eligible Y).min' h else 0

def pickRoot (Y : ℕ) : ℕ :=
  let D := destinations Y (pickStart Y)
  if h : D.Nonempty then D.max' h else Y+1

theorem pick_interval (Y : ℕ) : Y < pickRoot Y ∧ pickRoot Y ≤ max (Y+1) (2*Y) := by
  unfold pickRoot
  dsimp only
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp
      ((destinations Y (pickStart Y)).max'_mem h)).1
    exact ⟨hl,le_trans hu (le_max_right _ _)⟩
  omega

theorem eligible_from {Y x n : ℕ} (h : n ∈ destinations Y x) : x ∈ eligible Y := by
  obtain ⟨hn,hx⟩ := mem_filter.mp h
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hx).1
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hl,hr.trans (mem_Ioc.mp hn).2⟩,n,h⟩

/-- Existence even at small positive cutoffs. The initial label counts. -/
theorem pick_exists {Y : ℕ} (hy : 0 < Y) : (eligible Y).Nonempty :=
  ⟨Y+1, eligible_from (n:=Y+1) (mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,starts_self (by omega)⟩)⟩

theorem pick_le {Y x : ℕ} (hx : x ∈ eligible Y) : pickStart Y ≤ x := by
  rw [pickStart,dite_eq_left (show (eligible Y).Nonempty from ⟨x,hx⟩)]
  exact min'_le _ _ hx

theorem pick_spec {Y : ℕ} (hy : 0 < Y) :
    pickRoot Y ∈ maxRoots Y ∧ pickStart Y ∈ starts (pickRoot Y) ∧
    ∀ x ∈ starts (pickRoot Y), pickStart Y ≤ x := by
  have hx : pickStart Y ∈ eligible Y := by
    rw [pickStart,dite_eq_left (pick_exists hy)]
    exact min'_mem _ _
  let D := destinations Y (pickStart Y)
  have hd : D.Nonempty := (mem_filter.mp hx).2
  have ht : pickRoot Y = D.max' hd := by
    unfold pickRoot
    exact dite_eq_left hd
  rw [ht]
  obtain ⟨hi,hj⟩ := mem_filter.mp (D.max'_mem hd)
  refine ⟨mem_filter.mpr ⟨hi,?_⟩,hj,fun x hv =>
    pick_le (eligible_from (n:=D.max' hd) (mem_filter.mpr ⟨hi,hv⟩))⟩
  intro m hm he
  obtain ⟨hl,hr⟩ := mem_Ioc.mp hm
  have hp : m ∈ D := mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1.trans hl,hr⟩,starts_nested he hj⟩
  exact hl.not_ge (D.le_max' m hp)

theorem eligible_eventually {x : ℕ} (hx : 0 < x) (he : Escapes x) :
    ∀ᶠ Y : ℕ in atTop, x ∈ eligible Y := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (record_interval hx he 1 (q:=2) (by norm_num))] with Y hY
  obtain ⟨t,_,hr,_,hl,hb⟩ := hY
  exact eligible_from (n:=T^[t] x) (mem_filter.mpr ⟨mem_Ioc.mpr
    ⟨by exact_mod_cast hl,by exact_mod_cast hb⟩,mem_starts_record.mpr ⟨hx,t,rfl,hr⟩⟩)

theorem eligible_escapes {x : ℕ} (h : ∃ᶠ Y : ℕ in atTop, x ∈ eligible Y) :
    0 < x ∧ Escapes x := by
  obtain ⟨Y,hY⟩ := h.exists
  refine ⟨(mem_Icc.mp (mem_filter.mp hY).1).1,?_⟩
  intro B
  obtain ⟨Z,hZ,hB⟩ := (h.and_eventually (eventually_ge_atTop B)).exists
  obtain ⟨_,n,hn⟩ := mem_filter.mp hZ
  obtain ⟨hI,hh⟩ := mem_filter.mp hn
  obtain ⟨_,t,ht,_⟩ := mem_starts_record.mp hh
  exact ⟨t,by rw [ht]; exact hB.trans_lt (mem_Ioc.mp hI).1⟩

/-- If boundedness fails, the chosen source eventually equals
the least escaping positive integer. -/
theorem pick_stabilizes (h : ¬ BoundedOrbits) :
    ∃ x : ℕ, 0 < x ∧ Escapes x ∧ (∀ y : ℕ, 0 < y → Escapes y → x ≤ y) ∧
      ∀ᶠ Y : ℕ in atTop, pickStart Y = x := by
  have he : ∃ x : ℕ, 0 < x ∧ Escapes x := by
    unfold BoundedOrbits at h
    push Not at h
    exact h
  let x := Nat.find he
  obtain ⟨hx,hx'⟩ := Nat.find_spec he
  have hl (y : ℕ) (hp : 0 < y) (hc : Escapes y) : x ≤ y :=
    Nat.find_min' he ⟨hp,hc⟩
  refine ⟨x,hx,hx',hl,?_⟩
  have hsmall : ∀ᶠ Y : ℕ in atTop, ∀ y ∈ range x, y ∉ eligible Y := by
    refine (eventually_all_finset (range x)).mpr ?_
    intro y hy
    by_contra hf
    obtain ⟨hp,hc⟩ := eligible_escapes (show ∃ᶠ Y : ℕ in atTop, y ∈ eligible Y from hf)
    exact (mem_range.mp hy).not_ge (hl _ hp hc)
  filter_upwards [eligible_eventually hx hx',hsmall] with Y hY hs
  have hy : (eligible Y).Nonempty := ⟨x,hY⟩
  rw [pickStart,dite_eq_left hy]
  exact le_antisymm (min'_le _ _ hY) (le_of_not_gt fun lt =>
    hs _ (mem_range.mpr lt) (min'_mem _ _))

/-- Uniform in the record endpoint along the orbit, without any condition
on the residue or parity of the initial positive integer. -/
theorem all_record_mass {x : ℕ} (hx : 0 < x) (he : Escapes x) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, x ∈ starts n → c*n < M 1 n := by
  obtain ⟨j,hj,hf,ho,hu⟩ := escape_unit_later hx he
  let v := T^[j] x
  obtain ⟨c,hc,L,hL⟩ := record_mass hj ho hu hf
  have hd := factorFloor_pos hj hf
  let K := (range (j+1)).sup (fun i => T^[i] x)
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_gt_atTop K,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop ((v:ℝ)*L/factorFloor v))] with n hn hG
  intro hx'
  obtain ⟨_,t,ht,hr⟩ := mem_starts_record.mp hx'
  have hjt : j < t := by
    by_contra! h
    exact hn.not_ge (ht ▸ (show T^[t] x ≤ K from
      le_sup (f:=fun i => T^[i] x) (mem_range.mpr (by omega : t < j+1))))
  have ht' : T^[t-j] v = n := by
    unfold v
    rw [← Function.iterate_add_apply,Nat.sub_add_cancel hjt.le,ht]
  have hg : L < G v (t-j) := by
    apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) v)
    rw [orbit_identity hj (t-j)]
    change (v:ℝ)*L < ((T^[t-j] v:ℕ):ℝ)*factor v (t-j)
    rw [ht']
    exact ((div_lt_iff₀ hd).mp hG).trans_le
      (mul_le_mul_of_nonneg_left (factorFloor_le _ _) (Nat.cast_nonneg _))
  have hm := hL (t-j) (by omega) (suffix_record hr hjt.le) hg
  change c * ((T^[t-j] v:ℕ):ℝ) < M 1 (T^[t-j] v) at hm
  rwa [ht'] at hm

theorem escape_selected (h : ¬ BoundedOrbits) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℕ in atTop,
      candidate3 (pickRoot Y) ∧ c * pickRoot Y < M 1 (pickRoot Y) := by
  obtain ⟨x,hx,he,_,hs⟩ := pick_stabilizes h
  obtain ⟨c,hc,hm⟩ := all_record_mass hx he
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.and (tiny_off_candidate3 hc))
  refine ⟨c,hc,?_⟩
  filter_upwards [hs,eventually_ge_atTop N,eventually_gt_atTop 0] with Y hY hy hp
  have hi := hN _ (hy.trans (pick_interval Y).1.le)
  have hmem := (pick_spec hp).2.1
  rw [hY] at hmem
  have hh := hi.1 hmem
  exact ⟨by_contra fun hf => hh.not_ge (hi.2 hf).le,hh⟩

theorem bounded_iff_pick :
    BoundedOrbits ↔ Tendsto (fun Y : ℕ =>
      ((starts (pickRoot Y)).card:ℝ) / pickRoot Y) atTop (𝓝 0) := by
  constructor
  · intro h
    exact (bounded_iff_starts.mp h).comp
      (tendsto_atTop.2 fun b => (eventually_ge_atTop b).mono
        fun Y hY => hY.trans (pick_interval Y).1.le)
  intro h
  by_contra hf
  obtain ⟨c,hc,hc'⟩ := escape_selected hf
  obtain ⟨Y,hh,hy⟩ := (hc'.and (h.eventually (gt_mem_nhds hc))).exists
  have hp := (Nat.zero_le Y).trans_lt (pick_interval Y).1
  have hm := hh.2
  rw [count_starts hp] at hm
  exact hm.not_ge ((div_lt_iff₀ (by exact_mod_cast hp : (0:ℝ) < pickRoot Y)).mp hy).le

theorem bounded_iff_pick_integer :
    BoundedOrbits ↔ ∀ k : ℕ, 0 < k → ∀ B : ℕ, ∃ Y : ℕ, B ≤ Y ∧
      k*(starts (pickRoot Y)).card < pickRoot Y := by
  constructor
  · intro h k hk B
    obtain ⟨N,hN⟩ := eventually_atTop.mp (bounded_iff_starts.mp h |>.eventually
      (gt_mem_nhds (show (0:ℝ) < 1/k by positivity)))
    let Y := max B N
    have hp := (Nat.zero_le Y).trans_lt (pick_interval Y).1
    have hv := hN _ ((le_max_right B N).trans (pick_interval Y).1.le)
    refine ⟨Y,le_max_left _ _,?_⟩
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rw [div_lt_div_iff₀ (by exact_mod_cast hp : (0:ℝ) < pickRoot Y) hk',one_mul,mul_comm] at hv
    exact_mod_cast hv
  intro h
  by_contra hf
  obtain ⟨c,hc,H⟩ := escape_selected hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp H
  obtain ⟨k,hk⟩ := exists_nat_gt (1/c)
  have hk' : (0:ℝ) < k := (one_div_pos.mpr hc).trans hk
  obtain ⟨Y,hY,hy⟩ := h k (by exact_mod_cast hk') N
  have hp := (Nat.zero_le Y).trans_lt (pick_interval Y).1
  have hm := (hN Y hY).2
  rw [count_starts hp] at hm
  have hc' : 1 < (k:ℝ)*c := (div_lt_iff₀ hc).mp hk
  have hu : (k:ℝ)*(starts (pickRoot Y)).card < pickRoot Y := by exact_mod_cast hy
  exact (not_lt_of_ge ((le_mul_of_one_le_left (Nat.cast_nonneg (α:=ℝ) (pickRoot Y))
    hc'.le).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hm.le hk'.le))) hu

end
end IntegerRoots.Gap.Uniform
