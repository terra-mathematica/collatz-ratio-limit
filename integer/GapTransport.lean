import GapCap

/-!
The bounded test after erasure can represent all visits at once. Exact
transport across an erased interval is needed only on the good labels.
-/

namespace IntegerRoots.Gap.Mix
open RL Cuts Finset
open scoped Classical
noncomputable section

def key (s r x : ℕ) := (decode x s,oddCount (T^[s] x) r,T^[s+r] x)

theorem key_mod {s r x v : ℕ} (he : key s r x = key s r v) :
    x%2^s = v%2^s := by
  have hh : decode x s = decode v s := congrArg Prod.fst he
  rw [mod_decode x,mod_decode v] at hh
  have hx : x%2^s < period s 0 := by simpa [period] using Nat.mod_lt x (by positivity : 0 < 2^s)
  have hv : v%2^s < period s 0 := by simpa [period] using Nat.mod_lt v (by positivity : 0 < 2^s)
  exact decode_unique hx hv hh (by exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by simp [Nat.ModEq];omega))

theorem key_parity {s r x v : ℕ} (hs : 0 < s) (he : key s r x = key s r v) :
    x%2 = v%2 := by
  have hd : 2 ∣ 2^s := dvd_pow_self 2 hs.ne'
  rw [← Nat.mod_mod_of_dvd x hd,← Nat.mod_mod_of_dvd v hd,key_mod he]

theorem key_early {s r x v j : ℕ} (he : key s r x = key s r v) (hj : j ≤ s) :
    oddCount x j = oddCount v j := by
  have hd : 2^j ∣ 2^s := pow_dvd_pow _ hj
  rw [← decode_length,← decode_length,mod_decode x,mod_decode v,
    ← Nat.mod_mod_of_dvd x hd,← Nat.mod_mod_of_dvd v hd,key_mod he]

theorem key_late {s r x v j : ℕ} (he : key s r x = key s r v) (hj : s+r ≤ j) :
    oddCount x j = oddCount v j ∧ T^[j] x = T^[j] v := by
  have hp : oddCount (T^[s] x) r = oddCount (T^[s] v) r := congrArg Prod.fst
    (congrArg Prod.snd he)
  have hu : T^[s+r] x = T^[s+r] v := congrArg Prod.snd (congrArg Prod.snd he)
  have hv : oddCount x (s+r) = oddCount v (s+r) := by
    rw [odd_add,odd_add,hp,key_early he le_rfl]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [odd_add x (s+r),odd_add v (s+r),hu,hv, Nat.add_comm (s+r) i,
    Function.iterate_add_apply T i (s+r),Function.iterate_add_apply T i (s+r),hu]
  exact ⟨rfl,rfl⟩

theorem key_within {s r x v t : ℕ} (he : key s r x = key s r v)
    (hv : ¬ crossing s r v) (ht : s+r ≤ t) {y : ℝ} (hy : 0 < y)
    (hc : within x t y) : within v t y := by
  have hg : G x t = G v t := by unfold G; rw [(key_late he ht).1]
  intro j hj
  rw [← hg]
  by_cases he' : j ≤ s ∨ s+r ≤ j
  · have hh : G v j = G x j := by
      unfold G
      rcases he' with h|h
      · rw [key_early he h]
      rw [(key_late he h).1]
    rw [hh]
    exact hc j hj
  have hu : G v j ≤ 1 := by
    by_contra! h
    exact hv ⟨j-s,mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le (by omega : s ≤ j)]⟩
  have hh := hc 0 (Nat.zero_le _)
  rw [G_zero,mul_one] at hh
  exact (mul_le_of_le_one_right hy.le hu).trans hh

def bag (n : ℕ) (y : ℝ) (x : ℕ) := (words n y).filter (fun w => value n w = x)

theorem transport {n s r x v : ℕ} {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (hs : 0 < s) (hx : good n s r x) (hv : good n s r v) (he : key s r x = key s r v)
    {w : List ℕ} (hw : w ∈ bag n y x) :
    decode v (total w) ∈ bag n y v ∧ clock (decode v (total w)) = clock w := by
  obtain ⟨hm,hval⟩ := mem_filter.mp hw
  have hl := ((mem_words hy hu).mp hm).1
  have hr := (reaches hl).1
  rw [hval] at hr
  have ht : s+r < total w := by
    by_contra! h
    exact hx.1 ⟨total w,mem_range.mpr (Nat.lt_succ_of_le h),hr⟩
  have ho : v%2 = 1 := by
    rw [← key_parity hs he,← hval]
    cases w with
    | nil => rw [total] at ht; omega
    | cons e w => exact value_odd hl
  have hc := word_within hy hu hm
  rw [hval] at hc
  obtain ⟨hp,hq⟩ := key_late he ht.le
  obtain ⟨hm',ht',hv'⟩ := word_realized (hq.symm.trans hr) (by omega) ho hy hu
    (key_within he hv.2 ht.le hy hc)
  refine ⟨mem_filter.mpr ⟨hm',hv'⟩,?_⟩
  rw [clock,clock,ht',decode_length,← hp,← decode_length,← hval,decode_value hl]

def charge (n : ℕ) (y : ℝ) (e : ℕ × ℕ → ℝ) (x : ℕ) :=
  ∑ w ∈ bag n y x, gain w * e (clock w)

theorem charge_eq {n s r x v : ℕ} {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (hs : 0 < s) (hx : good n s r x) (hv : good n s r v) (he : key s r x = key s r v)
    (e : ℕ × ℕ → ℝ) : charge n y e x = charge n y e v := by
  have hh (u : ℕ) (w) (hw : w ∈ bag n y u) : decode u (total w) = w := by
    obtain ⟨hm,hval⟩ := mem_filter.mp hw
    rw [← hval]
    exact decode_value ((mem_words hy hu).mp hm).1
  have ht := fun w hw => transport hy hu hs hx hv he (w:=w) hw
  have ht' := fun w hw => transport hy hu hs hv hx he.symm (w:=w) hw
  apply Finset.sum_bij' (fun w _ => decode v (total w)) (fun w _ => decode x (total w))
    (fun w hw => (ht w hw).1) (fun w hw => (ht' w hw).1)
  · intro w hw
    have hu : total (decode v (total w)) = total w := congrArg Prod.fst (ht w hw).2
    rw [hu,hh _ _ hw]
  · intro w hw
    have hu : total (decode x (total w)) = total w := congrArg Prod.fst (ht' w hw).2
    rw [hu,hh _ _ hw]
  intro w hw
  have hu : total (decode v (total w)) = total w := congrArg Prod.fst (ht w hw).2
  have hl : (decode v (total w)).length = w.length := congrArg Prod.snd (ht w hw).2
  rw [(ht w hw).2,gain,gain,weight,weight,hu,hl]

theorem charge_bound {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1) (x : ℕ) :
    (x:ℝ) * |charge n y e x| ≤ n * (3*(n:ℝ)+1) := by
  let S := bag n y x
  have h (w) (hw : w ∈ S) : legal3 n w ∧ value n w = x := by
    obtain ⟨hm,hx⟩ := mem_filter.mp hw
    exact ⟨((mem_words hy hu).mp hm).1,hx⟩
  have hi : Set.InjOn total (↑S : Set (List ℕ)) := by
    intro w hw v hv he
    exact word_unique (h w hw).1 (h v hv).1 ((h w hw).2.trans (h v hv).2.symm) he
  have he' (w) (hw : w ∈ S) : (x:ℝ)*|gain w * e (clock w)| ≤ n * earned n x (total w) := by
    obtain ⟨hl,hx⟩ := h w hw
    obtain ⟨ht,hg⟩ := reaches hl
    rw [← hx,earned,ite_eq_left ht,← hg,abs_mul,abs_of_nonneg (gain_nonneg _)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (gain_nonneg _) (he _))
      (Nat.cast_nonneg _)
  have hh := (visit_summable hn x).sum_le_tsum (S.image total) (fun _ _ => earned_nonneg _ _ _)
  rw [Finset.sum_image hi] at hh
  unfold charge
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum he').trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hh.trans (visit_total hn x)) (Nat.cast_nonneg _)

end
end IntegerRoots.Gap.Mix
