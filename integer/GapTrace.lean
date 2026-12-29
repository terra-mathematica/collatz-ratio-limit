import GapResponse

/-!
The unrestricted prefix calculation agrees exactly with the digit law
of the published formalization. The fixed-prefix limits below require
no uniform estimate in the number of gaps.
-/

namespace IntegerRoots.Gap
open RL Cuts Filter
open scoped Topology Classical
noncomputable section

/-- At each ternary depth the actual digit density of the RL model. -/
def digit (z : ℤ_[3]) (k : ℕ) : ℝ := 3^k * syracuse k (res3 k z)

def prefixGain (z : ℤ_[3]) (k : ℕ) (w : List ℕ) : ℝ :=
  if legal3 z w ∧ w.length < k then gain w else 0

theorem gain_nonneg (w : List ℕ) : 0 ≤ gain w := by
  unfold gain weight; positivity

theorem prefix_nonneg (z : ℤ_[3]) (k : ℕ) (w : List ℕ) : 0 ≤ prefixGain z k w := by
  unfold prefixGain; split
  · exact gain_nonneg _
  exact le_rfl

theorem prefix_summable (z : ℤ_[3]) (k : ℕ) : Summable (prefixGain z k) := by
  apply Summable.of_nonneg_of_le (prefix_nonneg _ _) ((fun w => ?_))
    ((prior_sum k).mul_left ((3:ℝ)^k))
  have hp : 0 ≤ weight w := by unfold weight; positivity
  unfold prefixGain prior gain
  split_ifs with h
  · exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) h.2.le) hp
  · tauto
  · positivity
  simp

theorem δ_abs (z : ℕ) : |δ z| ≤ 1 := by unfold δ; split_ifs <;> norm_num
theorem τ_abs (z : ℕ) : |τ z| ≤ 1 := by unfold τ; split_ifs <;> norm_num

theorem prefix_charge_summable (z : ℤ_[3]) (k : ℕ) :
    Summable (fun w => prefixGain z k w * δ (label3 z w)) := by
  apply Summable.of_norm_bounded (prefix_summable z k)
  intro w
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (prefix_nonneg _ _ _)]
  exact mul_le_of_le_one_right (prefix_nonneg _ _ _) (δ_abs _)

theorem prefix_pair (z : ℤ_[3]) (k : ℕ) :
    ∑' w, prefixGain z (k+1) w =
       ∑' w, prefixGain z k w + digit z k := by
  have he : ∀ w, prefixGain z (k+1) w =
      prefixGain z k w + 3^k * atomWt k (res3 k z) w := by
    intro w
    by_cases hw : w.length = k
    · subst k; simp [prefixGain,atomWt,legal3,gain,eq_comm]
    have hi : w.length < k+1 ↔ w.length < k := by omega
    simp [prefixGain,hi,atomWt,hw]
  simp_rw [he]
  rw [(prefix_summable z k).tsum_add ((atomWt_sum k (res3 k z)).mul_left (3^k)),
    tsum_mul_left]
  rfl

theorem prefix_children (z : ℤ_[3]) (k : ℕ) (w : List ℕ) :
    ∑' e, prefixGain z (k+1) (e::w) =
      prefixGain z k w + prefixGain z k w * δ (label3 z w) := by
  have he (e : ℕ) : prefixGain z (k+1) (e::w) =
      prefixGain z k w * (gate (label3 z w) e * (prob e * one (childHeight 1 e))) := by
    by_cases hl : legal3 z w
    · simp only [prefixGain, (labels3 z).step e w hl, gate, gain_cons,
        hl, true_and, List.length_cons, Nat.succ_lt_succ_iff, one]
      split_ifs <;> first | ring1 | tauto
    have hm := mt ((labels3 z).tail e w) hl
    simp [prefixGain,hl,hm]
  simp_rw [he, tsum_mul_left]
  change prefixGain z k w * score one (label3 z w) 1 = _
  rw [score_one]; ring

/-- The non-stopped depth-k signed balance at every 3-adic root. -/
theorem digit_balance (z : ℤ_[3]) (k : ℕ) :
    digit z k = 1 + ∑' w, prefixGain z k w * δ (label3 z w) := by
  have hh := split_sum (prefix_summable z (k+1))
  have h0 : prefixGain z (k+1) [] = 1 := by
    simp [prefixGain,(labels3 z).root,gain,weight,total]
  simp_rw [prefix_children z k] at hh
  rw [prefix_pair,h0,(prefix_summable z k).tsum_add (prefix_charge_summable z k)] at hh
  linarith

def early (n : ℕ) (y : ℝ) (k : ℕ) : Finset (List ℕ) :=
  (words n y).filter (fun w => w.length < k)

def late (n : ℕ) (y : ℝ) (k : ℕ) : Finset (List ℕ) :=
  (words n y).filter (fun w => ¬ w.length < k)

theorem partition (n : ℕ) (y : ℝ) (k : ℕ) (f : List ℕ → ℝ) :
    (∑ w ∈ early n y k, f w) + (∑ w ∈ late n y k, f w) = ∑ w ∈ words n y, f w :=
  Finset.sum_filter_add_sum_filter_not _ _ _

theorem early_limit (n k : ℕ) {f : ℝ → List ℕ → ℝ} {a : List ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ y w, |f y w| ≤ B)
    (ht : ∀ w, Tendsto (fun y => f y w) (𝓝[>] 0) (𝓝 (a w))) :
    Tendsto (fun y => ∑ w ∈ early n y k, gain w * f y w) (𝓝[>] 0)
      (𝓝 (∑' w, prefixGain n k w * a w)) := by
  let g := fun y w => if w ∈ early n y k then gain w * f y w else 0
  have hg (y : ℝ) : ∑' w, g y w = ∑ w ∈ early n y k, gain w * f y w := by
    rw [tsum_eq_sum (s:=early n y k) (fun w hw => show g y w = 0 from ite_eq_right hw)]
    exact Finset.sum_congr rfl fun _ hm => ite_eq_left hm
  simp_rw [← hg]
  apply tendsto_tsum_of_dominated_convergence ((prefix_summable n k).mul_right B)
  · intro w
    apply ((ht w).const_mul (prefixGain n k w)).congr'
    filter_upwards [self_mem_nhdsWithin, passes_small w,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
        with y hy hs hu
    have hy' : 0 < y := hy
    simp only [prefixGain,g,early,Finset.mem_filter,mem_words hy' hu.le,hs,and_true]
    split <;> simp
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with y hy hu
  intro w
  have hy' : 0 < y := hy
  by_cases hw : w ∈ early n y k
  · obtain ⟨hl,hd⟩ := Finset.mem_filter.mp hw
    have hp := ((mem_words hy' hu.le).mp hl).1
    rw [show g y w = gain w * f y w from ite_eq_left hw,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (gain_nonneg _),prefixGain,ite_eq_left ⟨hp,hd⟩]
    exact mul_le_mul_of_nonneg_left (hf y w) (gain_nonneg w)
  rw [show g y w = 0 from ite_eq_right hw,norm_zero]
  exact mul_nonneg (prefix_nonneg _ _ _) hB

theorem early_exit_limit (n k : ℕ) :
    Tendsto (fun y => 1 + ∑ w ∈ early n y k, gain w * δ (label3 n w))
      (𝓝[>] 0) (𝓝 (digit n k)) := by
  rw [digit_balance]
  exact (early_limit n k (f:=fun _ w => δ (label3 n w)) (a:=fun w => δ (label3 n w))
    (B:=1) (by norm_num) (fun _ _ => δ_abs _) (fun _ => tendsto_const_nhds)).const_add 1


def response (n : ℕ) (y : ℝ) (w : List ℕ) : ℝ :=
  τ (label3 n w) * noise 1 (height y w) + δ (label3 n w) * noise 2 (height y w)

theorem response_le (n : ℕ) (y : ℝ) (w : List ℕ) : |response n y w| ≤ 96 := by
  rw [response,← noise_split]
  exact noise_bound _ _

theorem response_limit (n : ℕ) (w : List ℕ) :
    Tendsto (fun y => response n y w) (𝓝[>] 0) (𝓝 0) := by
  have hh : Tendsto (fun y => height y w) (𝓝[>] 0) (𝓝[>] 0) :=
    right_scale (a:=((2:ℝ)^total w / 3^w.length)) (by positivity)
  simp_rw [response,← noise_split]
  exact (noise_limit _).comp hh

theorem early_error_limit (n k : ℕ) :
    Tendsto (fun y => meanΦ y - cStar +
        ∑ w ∈ early n y k, gain w * response n y w)
      (𝓝[>] 0) (𝓝 0) := by
  have hm : Tendsto meanΦ (𝓝[>] (0:ℝ)) (𝓝 cStar) := mean_limit
  have he := early_limit n k (f:=response n) (a:=fun _ => 0) (B:=96) (by norm_num)
    (response_le n) (response_limit n)
  simpa using (hm.sub_const cStar).add he

end
end IntegerRoots.Gap

