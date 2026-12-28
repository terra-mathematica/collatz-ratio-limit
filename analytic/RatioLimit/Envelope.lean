import RatioLimit.Limits
import RatioLimit.Tao

namespace RL
open Finset Filter
open scoped Topology
noncomputable section

/-- All prefix choices and all independent restrictions on the splits within
pairs are allowed. The restrictions can depend on the clock and the entire
vector of pair totals. The supremum includes zero. -/
def values (F : ℝ → ℝ) (c y : ℝ) (n : ℕ) : Set ℝ :=
  insert 0 {t | ∃ (j r : ℕ) (S : Finset (List ℕ)) (box : Finset (Fin j → ℕ))
    (mask : Masks j), (∀ u ∈ S, u.length = r) ∧ n = r+2*j ∧ j = n/20 ∧
    t = contrast n (block F c y n r S box mask)}

def envelope (F : ℝ → ℝ) (c y : ℝ) (n : ℕ) := sSup (values F c y (n+1))

variable {F : ℝ → ℝ} {c A C : ℝ}

theorem values_le (hw : Wren F c A) (hc : 0 ≤ C) (ht : TaoBound C)
    (y : ℝ) (n : ℕ) {t : ℝ} (htv : t ∈ values F c y n) :
    t ≤ cost A C (n/20) ∧ t ≤ lowCost F c (n/20) n (n-2*(n/20)) y := by
  rcases htv with h|⟨j,r,S,box,mask,hlen,hn,hj,rfl⟩
  · subst t
    have hh := high (n := n) (r := n-2*(n/20)) (j := n/20) hw hc ht y ∅ ∅
      (fun _ _ _ _ => True) (by simp) (by omega) rfl
    refine ⟨le_trans (sum_nonneg fun _ _ => abs_nonneg _) hh, ?_⟩
    exact mul_nonneg (by norm_num) (tsum_nonneg fun u => (coarse_bound hw _ _ _ y u).1)
  · subst j
    have hr : n - 2*(n/20) = r := by omega
    rw [hr]
    exact ⟨high hw hc ht y S box mask hlen hn rfl, low hw y S box mask hlen⟩

theorem bounded_values (hw : Wren F c A) (hc : 0 ≤ C) (ht : TaoBound C)
    (y : ℝ) (n : ℕ) : BddAbove (values F c y n) :=
  ⟨_, fun _ h => (values_le hw hc ht y n h).1⟩

theorem envelope_bound (hw : Wren F c A) (hc : 0 ≤ C) (ht : TaoBound C)
    (y : ℝ) (n : ℕ) :
    0 ≤ envelope F c y n ∧ envelope F c y n ≤ cost A C ((n+1)/20) :=
  ⟨le_csSup (bounded_values hw hc ht y _) (Set.mem_insert _ _),
   csSup_le ⟨0,Set.mem_insert _ _⟩ fun _ h => (values_le hw hc ht y _ h).1⟩

theorem envelope_limit (hw : Wren F c A) (hc : 0 ≤ C) (ht : TaoBound C)
    (n : ℕ) : Tendsto (fun y => envelope F c y n) (𝓝[>] 0) (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (low_limit hw ((n+1)/20) (n+1) (n+1-2*((n+1)/20)))
    (fun y => (envelope_bound hw hc ht y n).1)
    (fun y => csSup_le ⟨0,Set.mem_insert _ _⟩ fun _ h => (values_le hw hc ht y _ h).2)

theorem envelope_sum (hw : Wren F c A) (hc : 0 ≤ C) (ht : TaoBound C) (y : ℝ) :
    Summable (envelope F c y) :=
  Summable.of_nonneg_of_le (fun n => (envelope_bound hw hc ht y n).1)
    (fun n => (envelope_bound hw hc ht y n).2) (levelCost_summable hw.nonneg hc)

def budget (F : ℝ → ℝ) (c y : ℝ) := |F y - c| + ∑' n, envelope F c y n

/-- Stronger uniform statement about the whole family of finite prunings. -/
theorem uniform_pruning_limit (hw : Wren F c A) (hc : 0 ≤ C) (ht : TaoMarks C) :
    Tendsto (budget F c) (𝓝[>] 0) (𝓝 0) := by
  have hh := taoBound_of_marks ht
  have lim := sum_zero_limit (envelope F c) _ (levelCost_summable hw.nonneg hc)
    (envelope_bound hw hc hh) (envelope_limit hw hc hh)
  unfold budget
  simpa only [sub_self, abs_zero, zero_add] using (hw.limit.sub_const c).abs.add lim

end
end RL
