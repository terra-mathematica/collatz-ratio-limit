import RatioLimit.Mixture

/-!
Terra Mathematica, 29 December 2026.
An arbitrary cutoff exponent for the prefix, keeping all constants explicit.
Adapted from Terra Mathematica, RatioLimit/Prefix.lean and Mixture.lean,
Apache License 2.0. Extensive use of OpenAI's ChatGPT 6.3.
-/
namespace IntegerRoots.Gap.Powers
open Finset RL
noncomputable section

def shortGood (M j d b : ℕ) : Prop :=
  32*(j+1) ≤ d ∧ d ≤ 80*(j+1) ∧ b ≤ 2^d*(j+1)^M

instance (M j d b : ℕ) : Decidable (shortGood M j d b) := by
  unfold shortGood
  infer_instance

noncomputable def shortLoss (M j : ℕ) : ℝ :=
  (10/9:ℝ)^32 * ((10/9:ℝ)^32 * (9/11)^18)^j +
  (2:ℝ)^36 * (2^18 * (3/4)^80)^j + 6*((j:ℝ)+2) * (((j:ℝ)+1)^M)⁻¹

private theorem short_markov (M : ℕ) {j d b : ℕ} :
    (if ¬shortGood M j d b then (1:ℝ) else 0) ≤
    (9/10:ℝ)^d * (10/9)^(32*(j+1)) +
    (4/3:ℝ)^d * (3/4)^(80*(j+1)) + (b / (2:ℝ)^d) * (((j:ℝ)+1)^M)⁻¹ := by
  split
  · rename_i h
    unfold shortGood at h
    by_cases h₁ : 32*(j+1) ≤ d
    · by_cases h₂ : d ≤ 80*(j+1)
      · have hb : (2:ℝ)^d * (j+1)^M ≤ b := by
          exact_mod_cast le_of_not_ge (fun h₃ => h ⟨h₁,h₂,h₃⟩)
        apply le_add_of_nonneg_of_le (by positivity)
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul, le_div_iff₀ (by positivity), mul_comm]
        exact hb
      · apply le_add_of_le_of_nonneg _ (by positivity)
        apply le_add_of_nonneg_of_le (by positivity)
        have h₃ := pow_le_pow_right₀ (show (1:ℝ) ≤ 4/3 by norm_num) (le_of_not_ge h₂)
        calc
          (1:ℝ) = (4/3:ℝ)^(80*(j+1))*(3/4)^(80*(j+1)) := by
            rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
    · apply le_add_of_le_of_nonneg _ (by positivity)
      apply le_add_of_le_of_nonneg _ (by positivity)
      have h₃ := pow_le_pow_of_le_one (show (0:ℝ) ≤ 9/10 by norm_num)
        (by norm_num) (le_of_not_ge h₁)
      calc
        (1:ℝ) = (9/10:ℝ)^(32*(j+1))*(10/9)^(32*(j+1)) := by
          rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
  · positivity

theorem short_bad_mass (M : ℕ) {ι : Type*} (S : Finset ι) (d b : ι → ℕ) (w : ι → ℝ)
    {j : ℕ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hlo : ∑ i ∈ S, w i * (9/10:ℝ)^(d i) ≤ (9/11:ℝ)^(18*j))
    (hhi : ∑ i ∈ S, w i * (4/3:ℝ)^(d i) ≤ (2:ℝ)^(18*(j+2)))
    (hnum : ∑ i ∈ S, w i * ((b i : ℝ)/2^(d i)) ≤ 6*((j:ℝ)+2)) :
    ∑ i ∈ S.filter (fun i => ¬shortGood M j (d i) (b i)), w i ≤ shortLoss M j := by
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ i ∈ S, (w i * (9/10:ℝ)^(d i) * (10/9)^(32*(j+1)) +
            w i * (4/3:ℝ)^(d i) * (3/4)^(80*(j+1)) +
            w i * ((b i:ℝ)/2^(d i)) * (((j:ℝ)+1)^M)⁻¹) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := mul_le_mul_of_nonneg_left (short_markov M (j := j) (d := d i) (b := b i)) (hw i hi)
      simpa only [mul_add, ← mul_assoc, mul_ite, mul_one, mul_zero] using h
    _ ≤ (9/11:ℝ)^(18*j) * (10/9)^(32*(j+1)) +
        (2:ℝ)^(18*(j+2)) * (3/4)^(80*(j+1)) + 6*((j:ℝ)+2) * (((j:ℝ)+1)^M)⁻¹ := by
      simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hlo (by positivity))
        (mul_le_mul_of_nonneg_right hhi (by positivity)))
        (mul_le_mul_of_nonneg_right hnum (by positivity))
    _ ≤ _ := by
      unfold shortLoss
      apply add_le_add
      · apply add_le_add
        · rw [mul_pow, pow_mul, pow_mul, pow_succ]
          exact le_of_eq (by ring)
        · have step := pow_le_pow_of_le_one (show (0:ℝ) ≤ 3/4 by norm_num)
            (by norm_num) (show 80*j ≤ 80*(j+1) by omega)
          refine le_trans (mul_le_mul_of_nonneg_left step
            (show 0 ≤ (2:ℝ)^(18*(j+2)) by positivity)) ?_
          rw [mul_pow, show 18*(j+2) = 18*j+36 by omega, pow_add,
            pow_mul (2:ℝ) 18 j,pow_mul (3/4:ℝ) 80 j]
          exact le_of_eq (by ring)
      · exact le_rfl

private theorem short_spacing {ι : Type*} (S : Finset ι) (b : ι → ℕ)
    {N B : ℕ} (hinj : Set.InjOn b ↑S) (hB : ∀ i ∈ S, b i ≤ B)
    (hz : ∀ i ∈ S, ∀ k ∈ S, b i % N = b k % N) : S.card*N ≤ B + N := by
  have hc : S.card ≤ (Finset.range (B/N+1)).card := by
    apply Finset.card_le_card_of_injOn (fun i => b i/N)
    · intro i hi
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hB i hi)))
    · intro i hi k hk he
      apply hinj hi hk
      have eq := hz i hi k hk
      change b i/N = b k/N at he
      calc
        b i = N * (b i/N) + (b i % N) := (Nat.div_add_mod _ _).symm
        _ = N * (b k/N) + (b k % N) := by rw [he,eq]
        _ = b k := Nat.div_add_mod _ _
  rw [Finset.card_range] at hc
  refine le_trans (Nat.mul_le_mul_right N hc) ?_
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

theorem short_slice (M : ℕ) {ι : Type*} (S : Finset ι) (b : ι → ℕ) (w : ι → ℝ)
    {j d N : ℕ} (hN : N ≤ 3^(20*(j+1))) (x : ZMod N) (hinj : Set.InjOn b ↑S)
    (hgood : ∀ i ∈ S, shortGood M j d (b i)) (hw : ∀ i ∈ S, w i ≤ (1/2:ℝ)^d)
    (hz : ∀ i ∈ S, (b i : ZMod N) = 2^d*x) :
    (∑ i ∈ S, w i) * (N:ℝ) ≤ 1 + ((j:ℝ)+1)^M := by
  rcases S.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h, Finset.sum_empty, zero_mul]
    positivity
  have hd : N ≤ (2:ℕ)^d := by
    refine hN.trans ?_
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) (hgood k hk).1)
    rw [Nat.pow_mul, Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) (j+1)
  have hp := short_spacing S b (N := N) hinj
    (B := 2^d*(j+1)^M) (fun i hi => (hgood i hi).2.2)
    (fun i hi l hl => (ZMod.natCast_eq_natCast_iff' _ _ _).mp ((hz i hi).trans (hz l hl).symm))
  have hc : (S.card:ℝ) * (N:ℝ) ≤ (2:ℝ)^d * ((j:ℝ)+1)^M + (2:ℝ)^d := by
    exact_mod_cast hp.trans (Nat.add_le_add_left hd _)
  have sw := Finset.sum_le_card_nsmul S w ((1/2:ℝ)^d) hw
  rw [nsmul_eq_mul] at sw
  calc
    _ ≤ ((S.card:ℝ) * (1/2:ℝ)^d) * (N:ℝ) :=
      mul_le_mul_of_nonneg_right sw (by positivity)
    _ = ((S.card:ℝ) * (N:ℝ)) * (1/2:ℝ)^d := by ring
    _ ≤ ((2:ℝ)^d * ((j:ℝ)+1)^M + (2:ℝ)^d) * (1/2:ℝ)^d :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = 1 + ((j:ℝ)+1)^M := by
      rw [one_div, inv_pow, ← div_eq_mul_inv]
      field_simp
      ring


variable {N : ℕ} [NeZero N] {ι : Type*}
theorem mixture_high_power (M : ℕ) (S : Finset ι) (d b : ι → ℕ) (w : ι → ℝ) (z : ι → ZMod N)
    (ν : ℕ → ZMod N → ℝ) (t : ZMod N) {j : ℕ} {A ε : ℝ}
    (hA : 0 ≤ A) (he : 0 ≤ ε) (hN : N ≤ 3^(20*(j+1)))
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hc : ∀ i ∈ S, w i ≤ (1/2:ℝ)^(d i))
    (hm : ∑ i ∈ S, w i ≤ 1)
    (hinj : ∀ i ∈ S, ∀ k ∈ S, d i = d k → b i = b k → i = k)
    (hz : ∀ i ∈ S, (b i : ZMod N) = 2^(d i) * z i)
    (hbad : ∑ i ∈ S.filter (fun i => ¬shortGood M j (d i) (b i)), w i ≤ shortLoss M j)
    (hν : ∀ k, ∑ x, |ν k x| ≤ A)
    (hchar : ∀ k, ∀ a : ZMod N, t * a ≠ 0 → ‖coeff (ν k) a‖ ≤ ε) :
    (∑ x, |mixture S d w z ν x - trAverage 3 t (mixture S d w z ν) x|) ≤
      2 * (shortLoss M j * A) + ((80*(j+1)+1:ℕ):ℝ) * (2 * Real.sqrt (1 + ((j:ℝ)+1)^M) * ε) := by
  let G := fun i => shortGood M j (d i) (b i)
  let T := S.filter G
  let R := S.filter (fun i => ¬G i)
  let D := range (80*(j+1)+1)
  have ht : T ⊆ S := filter_subset _ _
  have hr : R ⊆ S := filter_subset _ _
  have hd : ∀ i ∈ T, d i ∈ D := by
    intro i hi
    have hg : shortGood M j (d i) (b i) := (mem_filter.mp hi).2
    exact mem_range.mpr (Nat.lt_succ_of_le hg.2.1)
  rw [← card_range (80*(j+1)+1)]
  refine sum_conv_average 3 (by decide) t D (slice T d w z) ν _ (by positivity) he ?_ ?_ ?_
    (fun k _ => hchar k) ?_
  · intro k _ x
    exact sum_nonneg fun i hi => ite_nonneg (hw i (ht hi)) le_rfl
  · intro k _ x
    unfold slice
    rw [← sum_filter]
    refine short_slice M (d := k) _ b w hN x ?_ ?_ ?_ ?_
    · intro i hi l hl h
      obtain ⟨hit,hik,_⟩ := mem_filter.mp hi
      obtain ⟨hlt,hlk,_⟩ := mem_filter.mp hl
      exact hinj i (ht hit) l (ht hlt) (hik.trans hlk.symm) h
    · intro i hi
      obtain ⟨hit,hik,_⟩ := mem_filter.mp hi
      rw [← hik]
      exact (mem_filter.mp hit).2
    · intro i hi
      obtain ⟨hit,hik,_⟩ := mem_filter.mp hi
      rw [← hik]
      exact hc i (ht hit)
    · intro i hi
      obtain ⟨hit,hik,hix⟩ := mem_filter.mp hi
      rw [← hik, ← hix]
      exact hz i (ht hit)
  · intro k _
    exact (slice_mass T d w z k (fun i h => hw i (ht h))).trans
      ((sum_le_sum_of_subset_of_nonneg ht (fun i h _ => hw i h)).trans hm)
  · have hde (x : ZMod N) : mixture S d w z ν x - ∑ i ∈ D, conv (slice T d w z i) (ν i) x =
        mixture R d w z ν x := by
      rw [← mixture_eq T d w z ν D hd, sub_eq_iff_eq_add', mixture, mixture, mixture]
      exact (sum_filter_add_sum_filter_not S G _).symm
    simp_rw [hde]
    refine (mixture_bound R d w z ν (fun i hi => hw i (hr hi))).trans ?_
    calc
      _ ≤ ∑ i ∈ R, w i * A := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hν _) (hw i (hr hi)))
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hbad hA


end
end IntegerRoots.Gap.Powers


