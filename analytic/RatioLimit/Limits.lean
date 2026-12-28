import RatioLimit.Blocks

namespace RL
open Finset Filter Cuts
open scoped Topology
noncomputable section

/-- Dominated convergence for series with limit zero. -/
theorem sum_zero_limit {ι : Type*} (v : ℝ → ι → ℝ) (b : ι → ℝ)
    (hs : Summable b) (hb : ∀ y i, 0 ≤ v y i ∧ v y i ≤ b i)
    (ht : ∀ i, Tendsto (fun y => v y i) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun y => ∑' i, v y i) (𝓝[>] 0) (𝓝 0) := by
  simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := v) (g := fun _ => 0) hs ht (Eventually.of_forall fun y i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb y i).1]
      exact (hb y i).2)

def wordProb (r : ℕ) (u : List ℕ) := if u.length = r then weight u else 0
theorem wordPos (r : ℕ) (u : List ℕ) : 0 ≤ wordProb r u := by
  unfold wordProb weight
  split <;> positivity

theorem wordSum (r : ℕ) : Summable (wordProb r) := by
  refine summable_of_sum_le (c := 1) (wordPos r) ?_
  intro S
  unfold wordProb
  rw [← sum_filter]
  exact prefix_mass _ (r := r) (fun _ h => (mem_filter.mp h).2)

variable {F : ℝ → ℝ} {c A C : ℝ}

def single (F : ℝ → ℝ) (c : ℝ) (j n d : ℕ) (y : ℝ) (s : Fin j → ℕ) :=
  pairWt s * |pay F c y n d s|

theorem single_bound (hw : Wren F c A) (j n d : ℕ) (y : ℝ) (s : Fin j → ℕ) :
    0 ≤ single F c j n d y s ∧ single F c j n d y s ≤ pairWt s * A :=
  ⟨mul_nonneg (pairWt_nonneg s) (abs_nonneg _),
   mul_le_mul_of_nonneg_left (hw.bound _) (pairWt_nonneg s)⟩

theorem single_sum (hw : Wren F c A) (j n d : ℕ) (y : ℝ) :
    Summable (single F c j n d y) :=
  Summable.of_nonneg_of_le (fun s => (single_bound hw j n d y s).1)
    (fun s => (single_bound hw j n d y s).2) ((pairWt_summable j).mul_right A)

theorem pay_limit (hw : Wren F c A) {j : ℕ} (n d : ℕ) (s : Fin j → ℕ) :
    Tendsto (fun y => pay F c y n d s) (𝓝[>] 0) (𝓝 0) := by
  let b := (2:ℝ)^(d+pairsD s j) / 3^n
  have hb : 0 < b := by unfold b; positivity
  have hh : Tendsto (fun y : ℝ => y*b) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [zero_mul, id_eq] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const b
    · filter_upwards [self_mem_nhdsWithin] with x hx using (mul_pos (show 0 < x from hx) hb)
  simpa only [pay, b, Function.comp_def, sub_self] using (hw.limit.comp hh).sub_const c

def coarse (F : ℝ → ℝ) (c : ℝ) (j n r : ℕ) (y : ℝ) (u : List ℕ) :=
  wordProb r u * ∑' s, single F c j n (total u) y s

theorem coarse_bound (hw : Wren F c A) (j n r : ℕ) (y : ℝ) (u : List ℕ) :
    0 ≤ coarse F c j n r y u ∧ coarse F c j n r y u ≤ wordProb r u * A := by
  have hh := single_bound hw j n (total u) y
  refine ⟨mul_nonneg (wordPos r u) (tsum_nonneg fun s => (hh s).1),
    mul_le_mul_of_nonneg_left ?_ (wordPos r u)⟩
  apply Real.tsum_le_of_sum_le (fun s => (hh s).1)
  intro box
  refine (sum_le_sum (s := box) fun s _ => (hh s).2).trans ?_
  rw [← sum_mul]
  exact mul_le_of_le_one_left hw.nonneg (pairWt_sum_le box)

def lowCost (F : ℝ → ℝ) (c : ℝ) (j n r : ℕ) (y : ℝ) :=
  2 * ∑' u, coarse F c j n r y u

theorem low_limit (hw : Wren F c A) (j n r : ℕ) :
    Tendsto (lowCost F c j n r) (𝓝[>] 0) (𝓝 0) := by
  have h (u : List ℕ) :
      Tendsto (fun y => coarse F c j n r y u) (𝓝[>] 0) (𝓝 0) := by
    have hh := sum_zero_limit (single F c j n (total u)) _
      ((pairWt_summable j).mul_right A) (single_bound hw j n (total u))
      (fun s => by simpa only [single, abs_zero, mul_zero] using
        (pay_limit hw n (total u) s).abs.const_mul (pairWt s))
    simpa only [coarse, mul_zero] using hh.const_mul (wordProb r u)
  unfold lowCost
  simpa only [lowCost, mul_zero] using (sum_zero_limit (coarse F c j n r) _
    ((wordSum r).mul_right A) (coarse_bound hw j n r) h).const_mul 2

theorem low (hw : Wren F c A) {j n r : ℕ} (y : ℝ)
    (S : Finset (List ℕ)) (box : Finset (Fin j → ℕ)) (mask : Masks j)
    (hlen : ∀ u ∈ S, u.length = r) :
    contrast n (block F c y n r S box mask) ≤ lowCost F c j n r y := by
  refine (diff_le_twice _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  refine (mixture_bound _ _ _ _ _ (fun i _ => by unfold weight; positivity)).trans ?_
  have h := coarse_bound hw j n r y
  have hs : Summable (coarse F c j n r y) := Summable.of_nonneg_of_le
    (fun u => (h u).1) (fun u => (h u).2) ((wordSum r).mul_right A)
  refine le_trans ?_ (hs.sum_le_tsum S (fun u _ => (h u).1))
  refine sum_le_sum ?_
  intro u hu
  rw [coarse, wordProb, ite_eq_left (hlen u hu)]
  apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
  exact (killedLaw_l1 _ _ _ _).trans ((single_sum hw j n (total u) y).sum_le_tsum box
    (fun s _ => (single_bound hw j n (total u) y s).1))
end
end RL
