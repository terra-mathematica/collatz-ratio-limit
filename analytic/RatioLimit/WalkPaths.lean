import RatioLimit.ScalarTree

/-!
For each Boolean word the product over its first k letters is 2^(-Sₖ),
where the log₂ walk has increments -1 and log₂(3/2). The empty product
is included, so the minimum is 2^(-max Sₖ) over 0 ≤ k ≤ n. Conditioning
on the final letter gives the recursion for its uniform mean.
-/
namespace RL
open Finset
noncomputable section

def walkFactor (b : Bool) : ℝ := if b then 2 else 2/3

def walkPrefixMin (w : List Bool) : ℝ :=
  (range (w.length + 1)).inf' (by simp) fun k => ((w.take k).map walkFactor).prod

private def walkCap : List Bool → ℝ → ℝ
  | [], x => x
  | b :: w, x => min 1 (walkFactor b * walkCap w x)

private theorem walkCap_append (w : List Bool) (b : Bool) (x : ℝ) :
    walkCap (w ++ [b]) x = walkCap w (min 1 (walkFactor b * x)) := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.cons_append, walkCap, ih, walkCap]

private theorem walkCap_le (w : List Bool) (k : ℕ) :
    walkCap w 1 ≤ ((w.take k).map walkFactor).prod := by
  induction w generalizing k with
  | nil => simp [walkCap]
  | cons b w ih =>
    cases k with
    | zero => simpa only [List.take_zero, List.map_nil, List.prod_nil, walkCap] using
        min_le_left (1 : ℝ) (walkFactor b * walkCap w 1)
    | succ k =>
      rw [List.take_succ_cons, List.map_cons, List.prod_cons, walkCap]
      exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (ih k)
        (by unfold walkFactor; split <;> norm_num))

private theorem walkCap_attained (w : List Bool) :
    ∃ k ≤ w.length, walkCap w 1 = ((w.take k).map walkFactor).prod := by
  induction w with
  | nil => exact ⟨0, le_rfl, rfl⟩
  | cons b w ih =>
    rw [walkCap]
    rcases le_total 1 (walkFactor b * walkCap w 1) with hb|hb
    · exact ⟨0, Nat.zero_le _, min_eq_left hb⟩
    · obtain ⟨k, hk, he⟩ := ih
      refine ⟨k+1, Nat.succ_le_succ hk, ?_⟩
      rw [min_eq_right hb, he, List.take_succ_cons, List.map_cons, List.prod_cons]

private theorem walkCap_one (w : List Bool) : walkCap w 1 = walkPrefixMin w := by
  unfold walkPrefixMin
  apply le_antisymm
  · exact le_inf' _ _ (fun k _ => walkCap_le w k)
  · obtain ⟨k, hk, he⟩ := walkCap_attained w
    rw [he]
    exact inf'_le _ (mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Uniform mean over all words in their original order, including the empty word. -/
theorem walk_paths (W : ℕ → ℝ → ℝ) (h0 : ∀ x, W 0 x = x)
    (hs : ∀ n x, W (n+1) x = (W n (min 1 (2*x)) + W n (min 1 (2*x/3))) / 2)
    (n : ℕ) :
    W n 1 = (∑ w : Fin n → Bool, walkPrefixMin (List.ofFn w)) / 2^n := by
  have aux (m : ℕ) (x : ℝ) :
      W m x = (∑ w : Fin m → Bool, walkCap (List.ofFn w) x) / 2^m := by
    induction m generalizing x with
    | zero => simp [h0, walkCap]
    | succ m ih =>
      let e := Fin.snocEquiv (n := m) (fun _ => Bool)
      have he (b : Bool) (w : Fin m → Bool) :
          List.ofFn (e (b,w)) = List.ofFn w ++ [b] := by
        change List.ofFn (Fin.snoc (α := fun _ => Bool) w b) = _
        rw [List.ofFn_succ']
        simp [List.concat_eq_append]
      rw [hs, ih, ih, ← e.sum_comp (fun w => walkCap (List.ofFn w) x),
        Fintype.sum_prod_type, Fintype.sum_bool, pow_succ]
      simp only [he, walkCap_append, walkFactor, ite_true, Bool.false_eq_true, ite_false,
        show (2/3:ℝ) * x = 2*x/3 by ring]
      ring
  simpa only [walkCap_one] using aux n 1

end
end RL
