import UniformPacking
import UniformInsert
import IntegerTrace

/-!
Large records on an escaping orbit support a fixed positive fraction
in the capped tree. Conversely, the uniform localization theorem forces
a bounded visitor whenever a fixed fraction is present. This yields an
equivalence, with no assertion that either side has been proved.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

def Escapes (x : ℕ) : Prop := ∀ B : ℕ, ∃ t : ℕ, B < T^[t] x

theorem escapes_next {x : ℕ} (h : Escapes x) : Escapes (T x) := by
  intro B
  obtain ⟨t,ht⟩ := h (max B x)
  cases t with
  | zero =>
    rw [Function.iterate_zero_apply] at ht
    omega
  | succ t =>
    rw [Function.iterate_succ_apply] at ht
    exact ⟨t,lt_of_le_of_lt (le_max_left _ _) ht⟩

theorem escape_unit (h : ¬ BoundedOrbits) :
    ∃ x : ℕ, 0 < x ∧ x%2=1 ∧ x%3 ≠ 0 ∧ Escapes x := by
  unfold BoundedOrbits at h
  push Not at h
  have ha : ∃ v, 0 < v ∧ Escapes v := h
  have hb : ∃ v, 0 < v ∧ v%3 ≠ 0 ∧ Escapes v := by
    let x := Nat.find ha
    obtain ⟨hp,he⟩ := (show 0 < x ∧ Escapes x from Nat.find_spec ha)
    have ho : x%2=1 := by
      by_contra hh
      have hh' : x ≤ T x := Nat.find_min' ha ⟨T_pos hp,escapes_next he⟩
      rw [T,ite_eq_right hh] at hh'
      omega
    refine ⟨T x,T_pos hp,?_,escapes_next he⟩
    rw [T,ite_eq_left ho]
    omega
  let x := Nat.find hb
  obtain ⟨hp,hu,he⟩ := (show 0 < x ∧ x%3 ≠ 0 ∧ Escapes x from Nat.find_spec hb)
  refine ⟨x,hp,?_,hu,he⟩
  by_contra hh
  have hu' : T x%3 ≠ 0 := by rw [T,ite_eq_right hh];omega
  have hh' : x ≤ T x := Nat.find_min' hb ⟨T_pos hp,hu',escapes_next he⟩
  rw [T,ite_eq_right hh] at hh'
  omega

theorem injective_of_escapes {x : ℕ} (h : Escapes x) : InjectiveOrbit x := by
  have hn {i j : ℕ} (hi : i < j) (he : T^[i] x = T^[j] x) : False := by
    let B := (range j).sup (fun t => T^[t] x)
    have hh (t : ℕ) : T^[t] x ≤ B := by
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        by_cases ht : t < j
        · exact Finset.le_sup (f:=fun a => T^[a] x) (mem_range.mpr ht)
        have hu : T^[t] x = T^[t-j+i] x := by
          rw [Function.iterate_add_apply,he,← Function.iterate_add_apply,
            Nat.sub_add_cancel (le_of_not_gt ht)]
        rw [hu]
        exact ih _ (by omega)
    obtain ⟨t,ht⟩ := h B
    exact (not_lt_of_ge (hh t)) ht
  intro i j he
  rcases lt_trichotomy i j with hi|hi|hi
  · exact (hn hi he).elim
  · exact hi
  exact (hn hi he.symm).elim

theorem arbitrarily_high_gain {x : ℕ} (hx : 0 < x) (he : Escapes x) (L : ℝ) :
    ∃ t : ℕ, L < G x t := by
  have hp := Real.exp_pos (-500/3)
  obtain ⟨B,hB⟩ := exists_nat_gt ((x:ℝ)*L / Real.exp (-500/3))
  obtain ⟨t,ht⟩ := he B
  have hh := (div_lt_iff₀ hp).mp (hB.trans (by exact_mod_cast ht :
    (B:ℝ) < ((T^[t] x:ℕ):ℝ)))
  refine ⟨t,?_⟩
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) x)
  rw [orbit_identity hx]
  exact hh.trans_le (mul_le_mul_of_nonneg_left
    (factor_lower hx (injective_of_escapes he) t) (Nat.cast_nonneg _))

/-- The first crossing of a gain threshold is a valid height-one path. -/
theorem gain_record {x : ℕ} (hx : 0 < x) (he : Escapes x) (L : ℝ) :
    ∃ t : ℕ, 0 < t ∧ within x t 1 ∧ L < G x t := by
  have hh := arbitrarily_high_gain hx he (max 1 L)
  let t := Nat.find hh
  have ht : max 1 L < G x t := Nat.find_spec hh
  refine ⟨t,?_,?_,lt_of_le_of_lt (le_max_right _ _) ht⟩
  · by_contra! h
    rw [show t = 0 by omega,G_zero] at ht
    exact (not_lt_of_ge (le_max_left _ _)) ht
  intro j hj
  rw [one_mul]
  rcases eq_or_lt_of_le hj with h|h
  · rw [h]
  exact le_trans (le_of_not_gt (Nat.find_min hh h)) ht.le

theorem integer_floor {x : ℕ} (hu : x%3 ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ η : ℝ, 0 < η ∧ ∀ y : ℝ, 0 < y → y < η → c < y*M y x := by
  have hp := mul_pos cStar_pos (integer_trace_pos hu)
  let c := cStar * trace x / 2
  have hc : 0 < c := half_pos hp
  have hh := (tendsto_order.mp (integer_limits (by omega : 0 < x)).2.2).1 c
    (half_lt_self hp)
  obtain ⟨η,hη,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  exact ⟨c,hc,η,hη,fun y hy hu' => he (show y ∈ Set.Ioo 0 η from ⟨hy,hu'⟩)⟩

theorem frequent_positive (h : ¬ BoundedOrbits) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : ℕ, ∃ n : ℕ, B < n ∧ ε < M 1 n / (n:ℝ) := by
  obtain ⟨x,hx,ho,hu,he⟩ := escape_unit h
  obtain ⟨c,hc,η,hη,hf⟩ := integer_floor hu
  let d := Real.exp (-500/3)
  have hd : 0 < d := Real.exp_pos _
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  refine ⟨c*d/(x:ℝ),by positivity,?_⟩
  intro B
  obtain ⟨t,ht,hw,hg⟩ := gain_record hx he (max B (1/η))
  let n := T^[t] x
  have hn : (0:ℝ) < n := by exact_mod_cast iterate_pos hx t
  have hid : (x:ℝ) * G x t = n * factor x t := orbit_identity hx t
  have hp := G_pos x t
  have hB : (B:ℝ) < n := calc
    _ < G x t := lt_of_le_of_lt (le_max_left _ _) hg
    _ ≤ (x:ℝ)*G x t := le_mul_of_one_le_left hp.le (by exact_mod_cast hx)
    _ = _ := hid
    _ ≤ _ := mul_le_of_le_one_right hn.le (factor_le _ _)
  have hη' : 1/G x t < η := by
    rw [div_lt_iff₀ hp,mul_comm]
    exact (div_lt_iff₀ hη).mp ((le_max_right _ _).trans_lt hg)
  have hl := hf _ (one_div_pos.mpr hp) hη'
  rw [div_mul_eq_mul_div,one_mul,lt_div_iff₀ hp] at hl
  have hm : c * G x t < M 1 n := hl.trans_le (insert_count hx ht ho hw)
  refine ⟨n,by exact_mod_cast hB,?_⟩
  rw [div_lt_div_iff₀ hx' hn]
  have hu' : d ≤ factor x t := factor_lower hx (injective_of_escapes he) _
  calc
    _ ≤ c * factor x t * n := by gcongr
    _ = c * ((n:ℝ) * factor x t) := by ring
    _ = c * G x t * (x:ℝ) := by rw [← hid];ring
    _ < _ := mul_lt_mul_of_pos_right hm hx'

theorem bounded_iff :
    BoundedOrbits ↔ Tendsto (fun n : ℕ => M 1 n / (n:ℝ)) atTop (𝓝 0) := by
  refine ⟨tiny_of_bounded,?_⟩
  intro h
  by_contra he
  obtain ⟨ε,hε,hp⟩ := frequent_positive he
  obtain ⟨B,hB⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hε))
  obtain ⟨n,hn,hh⟩ := hp B
  exact (not_lt_of_ge hh.le) (hB n hn.le)

end
end IntegerRoots.Gap.Uniform
