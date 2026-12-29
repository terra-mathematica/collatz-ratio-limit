import MixPowers
import GapHistogram
import RatioLimit.TaoBridge
import RatioLimit.PairLimit

/-!
Terra Mathematica, 29 December 2026.
One high trit of the Syracuse offset, with the exact total time retained.
The pair estimate uses Trevor Morris's unrestricted renewal theorem,
through the phase identifications of the Ratio Limit development.
Parts adapted from RatioLimit/Blocks.lean, Tao.lean, TaoBridge.lean
and PairWords.lean by Terra Mathematica under Apache License 2.0.
Extensive use of OpenAI's ChatGPT 6.3.
-/
namespace IntegerRoots.Gap.Mix
open Finset Filter RL TaoBridge Cuts TaoCollatz Powers
open scoped Classical
noncomputable section

def taoPower (B : ℕ) (C : ℝ) : Prop :=
  ∀ (j r d : ℕ), 0 < j → ∀ (box : Finset (Fin j → ℕ)) (a : Trit (r+2*j)),
    (3:Trit (r+2*j))^(r+2*j-1) * a ≠ 0 →
    taoSum box (phaseX (r+2*j) r d) a ≤ C / ((j : ℝ) + 1)^B

/-- No condition on the offset or total has been imposed in the positive
renewal estimate. Nonnegative damping bounds every finite subfamily. -/
theorem tao_power (B : ℕ) (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ taoPower B C := by
  obtain ⟨C,hC,H⟩ := renewal_white_encounters B (by positivity)
  refine ⟨C,hC.le,?_⟩
  intro j r d hj box a ha
  have hn : 1 ≤ 2*j := by omega
  let a' := suffixFreq r (2*j) d a
  have hp := suffixFreq_primitive r (2*j) d (by omega) a ha
  have h := H (2*j) (-a').val (primitive hn a' hp) hn
  change (pascal.iid (2*j/2)).expect (damping (2*j) (-a').val) ≤ _ at h
  rw [show 2*j/2 = j by omega] at h
  rw [taoSum_shift]
  refine le_trans ?_ ((finite_box (2*j) (-a').val box).trans (h.trans ?_))
  · apply sum_le_sum
    intro s _
    exact mul_le_mul_of_nonneg_left
      (taoFactor_prod_le q_bounds.1 s _ (marked a' s)) (pairWt_nonneg s)
  · rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv]
    apply div_le_div_of_nonneg_left hC.le (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast (show j+1 ≤ 2*j by omega)

/-- A time row selected before summing over the splits within each pair. -/
def rowMix (n r j k l : ℕ) : Trit n → ℝ :=
  mixture (prefixBox r k) total weight (offset n) fun d =>
    killedLaw (pairGrid j k) (phaseX n r d) (fun _ _ _ => True)
      (fun s => if d + pairsD s j = l then 1 else 0)

theorem row_grid (n r j k l : ℕ) (z : Trit n) :
    rowMix n r j k l z = ∑ w ∈ wordsGrid r j k,
      if total w = l ∧ offset n w = z then weight w else 0 := by
  rw [wordsGrid_sum]
  unfold rowMix mixture
  refine sum_congr rfl ?_
  intro w hw
  rw [← (mem_prefixBox.mp hw).1]
  unfold killedLaw
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro s _
  rw [pairAtom, sum_div, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl ?_
  intro t _
  simp only [pairWord_offset, pairWord_total, ite_eq_left (show ∀ _ : Fin j, True from fun _ => trivial), eq_sub_iff_add_eq']
  by_cases hd : total w + pairsD s j = l
  · rw [ite_eq_left hd, one_mul]
    by_cases hz : offset n w + pairResidue (s := s) (phaseX n w.length (total w) s) t = z
    · simp only [hd, hz, and_self, ite_true, weight, pairWord_total]
      rw [← hd, pow_add, ← pairWt_normalize s]
      ring
    simp [hz]
  simp [hd]

private theorem lt_total {e : ℕ} {w : List ℕ} (he : e ∈ w) : e < total w := by
  induction w with
  | nil => simp at he
  | cons a w ih =>
    rw [total]
    rcases List.mem_cons.mp he with h|h
    · omega
    have := ih h
    omega

/-- At fixed total l the infinite gap law has finite support. Any grid
containing the box of width l suffices. -/
theorem row_hist (r j l : ℕ) :
    ∃ k : ℕ, hist (increment (r+2*j)) (r+2*j) l = rowMix (r+2*j) r j k l := by
  have he : ∀ᶠ k in atTop, ∀ w ∈ prefixBox (r+2*j) l, w ∈ wordsGrid r j k := by
    rw [eventually_all_finset]
    exact fun w hw => wordsGrid_cover r j w (mem_prefixBox.mp hw).1
  obtain ⟨k,hk⟩ := he.exists
  refine ⟨k,?_⟩
  ext z
  rw [row_grid, hist_box _ _ (le_refl l)]
  refine sum_subset (fun w hw => hk w hw) ?_
  intro w hw hx
  split
  · rename_i h
    exact (hx (mem_prefixBox.mpr ⟨wordsGrid_length _ _ _ w hw,
      fun e he' => h.1 ▸ lt_total he'⟩)).elim
  rfl



def rowBound (A : ℕ) (C : ℝ) (j : ℕ) : ℝ :=
  2 * (shortLoss (A+1) j * 1) + ((80*(j+1)+1:ℕ):ℝ) *
    (2 * Real.sqrt (1 + ((j:ℝ)+1)^(A+1)) * (C/((j:ℝ)+1)^(2*A+2)))

/-- The selected time row is a mixture. The prefix moment estimates are
uniform over the finite grid and the Fourier bound is uniform in l. -/
theorem row_contrast (A : ℕ) {C : ℝ} (hc : 0 ≤ C) (ht : taoPower (2*A+2) C)
    (r j k l : ℕ) (hj : j = (r+2*j)/20) (hp : 0 < j) :
    contrast (r+2*j) (rowMix (r+2*j) r j k l) ≤ rowBound A C j := by
  let S := prefixBox r k
  let box := pairGrid j k
  let payRow := fun d (s : Fin j → ℕ) => if d + pairsD s j = l then (1:ℝ) else 0
  let ν := fun d => killedLaw box (phaseX (r+2*j) r d)
    (fun _ _ _ => True) (payRow d)
  have payRow_bound d s : |payRow d s| ≤ (1 : ℝ) := by
    unfold payRow
    split <;> norm_num
  have hν (d : ℕ) : ∑ x, |ν d x| ≤ 1 :=
    killedLaw_l1_le _ _ _ _ zero_le_one (fun _ _ => payRow_bound _ _) (pairWt_sum_le box)
  have pos : ∀ u ∈ S, 0 ≤ weight u := fun u _ => by unfold weight; positivity
  have hlen : ∀ u ∈ S, u.length = r := fun _ h => (mem_prefixBox.mp h).1
  obtain ⟨hm,h₁,h₂,h₃⟩ := prefix_moments S (j := j) (r := r) (by omega) (by omega) hlen
  refine mixture_high_power (A+1) S total numerator weight (offset (r+2*j)) ν _
    zero_le_one (by positivity) (Nat.pow_le_pow_right (by decide) (by omega)) pos
    (fun _ _ => le_rfl) hm ?_ (fun i _ => clear_offset _ i)
    (short_bad_mass _ S total numerator weight pos h₁ h₂ h₃) hν ?_
  · intro i hi u hu hd hb
    exact spacing ((hlen i hi).trans (hlen u hu).symm) hd hb
  · intro d a hprim
    simpa only [one_mul] using killedLaw_coeff_le box _
      (fun _ _ _ => True) (payRow d) a zero_le_one (fun _ _ => payRow_bound _ _)
      (ht j r d hp box a hprim)



private theorem geometric_power (A : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, t^j ≤ C/((j:ℝ)+1)^A := by
  let f := fun n : ℕ => (n:ℝ)^A * t^n
  have hf : Summable f := summable_pow_mul_geometric_of_norm_lt_one A
    (by rw [Real.norm_eq_abs, abs_of_pos ht]; exact ht')
  have hp (n) : 0 ≤ f n := by unfold f; positivity
  refine ⟨(∑' n, f n)/t, div_nonneg (tsum_nonneg hp) ht.le, ?_⟩
  intro j
  rw [le_div_iff₀ (by positivity), le_div_iff₀ ht]
  apply le_trans _ (hf.le_tsum (j+1) (fun n _ => hp n))
  unfold f
  push_cast
  rw [pow_succ]
  exact le_of_eq (by ring)

theorem loss_power (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, shortLoss (A+1) j ≤ C/((j:ℝ)+1)^A := by
  obtain ⟨C,hC,h⟩ := geometric_power A
    (by norm_num : 0 < (10/9:ℝ)^32 * (9/11)^18) (by norm_num)
  obtain ⟨D,hD,g⟩ := geometric_power A
    (by norm_num : 0 < (2:ℝ)^18 * (3/4)^80) (by norm_num)
  refine ⟨(10/9:ℝ)^32*C + 2^36*D + 12, by positivity, ?_⟩
  intro j
  unfold shortLoss
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (h j) (by positivity))
    (mul_le_mul_of_nonneg_left (g j) (by positivity))) ?_
  rw [← div_eq_mul_inv, pow_succ]
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) j]

theorem row_power (A : ℕ) {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ j : ℕ, rowBound A C j ≤ D/((j:ℝ)+1)^A := by
  obtain ⟨D,hD,hd⟩ := loss_power A
  refine ⟨2*D + 324*C, by positivity, ?_⟩
  intro j
  rw [rowBound, add_div, mul_one, mul_div_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left (hd j) (by positivity)) ?_
  have h1 : (1:ℝ) ≤ ((j:ℝ)+1)^(A+1) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hs : Real.sqrt (1 + ((j:ℝ)+1)^(A+1)) ≤ 2*((j:ℝ)+1)^(A+1) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [sq_nonneg (((j:ℝ)+1)^(A+1)-1)]
  have he : ((80*(j+1)+1:ℕ):ℝ) ≤ 81*((j:ℝ)+1) := by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) j]
  calc
    _ ≤ 81*((j:ℝ)+1) * (2*(2*((j:ℝ)+1)^(A+1)) * (C/((j:ℝ)+1)^(2*A+2))) := by gcongr
    _ = _ := by
      rw [show 2*A+2 = A+1+1+A by omega, pow_add _ (A+1+1) A, pow_succ _ (A+1)]
      field_simp
      ring

theorem powers (A : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ taoPower (2*A+2) C ∧
      ∀ n j : ℕ, j = n/20 → rowBound A C j ≤ D/((n:ℝ)+1)^A := by
  obtain ⟨C,hC,ht⟩ := tao_power (2*A+2) (by omega)
  obtain ⟨D,hD,h⟩ := row_power A hC
  refine ⟨C,D*20^A,hC,by positivity,ht,?_⟩
  intro n j hj
  apply (h j).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hD
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast (show n+1 ≤ 20*(j+1) by omega)

/-- Arbitrary polynomial decay with the exact total time held fixed.
The bound is for the unnormalized joint row, for every l including tails. -/
theorem high_power (A : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 20 ≤ n → ∀ l : ℕ,
    RL.contrast n (hist (increment n) n l) ≤ C / ((n:ℝ)+1)^A := by
  obtain ⟨C,D,hC,hD,ht,h⟩ := powers A
  refine ⟨D,hD,?_⟩
  intro n hn l
  let j := n/20
  let r := n-2*j
  have hj : j = n/20 := rfl
  have hp : 0 < j := by omega
  have he : n = r+2*j := by unfold r; omega
  have hr : j = (r+2*j)/20 := by omega
  apply le_trans _ (h n j hj)
  rw [he]
  obtain ⟨k,hk⟩ := row_hist r j l
  rw [hk]
  exact row_contrast A hC ht _ _ _ _ hr hp


end
end IntegerRoots.Gap.Mix

