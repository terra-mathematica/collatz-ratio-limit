import IntegerRoots

/-!
Terra Mathematica. Positive mass and uniform size bounds for growing blocks
of geometric gaps in the notation of the ratio-limit project.
-/

namespace PositiveBlock
open RL Cuts Finset Filter
open scoped Topology
noncomputable section

def good (n : ℕ) : Finset (List ℕ) :=
  (prefixBox n (3*n)).filter (fun w => 15*n ≤ 8*total w ∧ total w ≤ 3*n)

private theorem gap_lt {e : ℕ} {w : List ℕ} (h : e ∈ w) : e < total w := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
    rw [total]
    rcases List.mem_cons.mp h with rfl | he
    · omega
    · have := ih he
      omega

theorem mem_good {n : ℕ} {w : List ℕ} :
    w ∈ good n ↔ w.length = n ∧ 15*n ≤ 8*total w ∧ total w ≤ 3*n := by
  rw [good, mem_filter, mem_prefixBox]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,fun _ he => (gap_lt he).trans_le h.2.2⟩,h.2⟩⟩

private theorem box_exact (n K : ℕ) :
    ∑ w ∈ prefixBox n K, weight w = (1 - (1/2:ℝ)^K)^n := by
  have geo : ∑ e ∈ range K, (1/2:ℝ)^(e+1) = 1 - (1/2:ℝ)^K := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  unfold weight
  induction n with
  | zero => simp [prefixBox, total]
  | succ n ih =>
    rw [prefixBox_succ_sum]
    simp only [total, pow_add (1/2:ℝ) (total _) (_+1), ← sum_mul, ← mul_sum]
    rw [ih, geo, pow_succ]

private theorem low {n : ℕ} {w : List ℕ} (h : 8*total w ≤ 15*n) :
    weight w ≤ ((1/2:ℝ) / (121/120)^8)^total w * ((121/120)^15)^n := by
  rw [weight, div_pow (1/2:ℝ) ((121/120)^8), ← pow_mul, ← pow_mul]
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 121/120) h
  calc
    _ = (1/2:ℝ)^total w / (121/120)^(8 * total w) * (121/120)^(8 * total w) :=
      (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

private theorem high {n : ℕ} {w : List ℕ} (h : 3*n ≤ total w) :
    weight w ≤ (2/3:ℝ)^total w * (27/64)^n := by
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) h
  calc
    _ = (1/2:ℝ)^total w * (4/3)^(3*n) * (27/64)^n := by
      rw [weight, mul_assoc, pow_mul, ← mul_pow]
      norm_num
    _ ≤ (1/2:ℝ)^total w * (4/3)^total w * (27/64)^n :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = _ := by rw [← mul_pow]; norm_num

private theorem paid {x q a : ℝ} (n K : ℕ)
    (hx : 0 ≤ x) (hq : 0 ≤ q) (h : q*x+x ≤ q)
    (ha : 0 ≤ a) (hc : q*a ≤ 999/1000) :
    ∑ w ∈ prefixBox n K, x^total w * a^n ≤ (999/1000:ℝ)^n := by
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (prefix_power_sum n K hx hq h) (pow_nonneg ha n)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hq ha) hc _

theorem mass (n : ℕ) : 1 - 2 * (999/1000:ℝ)^n ≤ ∑ w ∈ good n, weight w := by
  have lim : Tendsto (fun K : ℕ => (1 - (1/2:ℝ)^K)^n) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num))).pow n
  rw [sub_le_iff_le_add]
  apply le_of_tendsto lim
  filter_upwards with K
  let x : ℝ := (1/2) / (121/120)^8
  let a : ℝ := (121/120)^15
  have hL : ∑ w ∈ prefixBox n K, x^total w * a^n ≤ (999/1000:ℝ)^n :=
    paid (q:=22/25) n K (by unfold x; positivity) (by norm_num)
      (by unfold x; norm_num) (by unfold a; positivity) (by unfold a; norm_num)
  have hH : ∑ w ∈ prefixBox n K, (2/3:ℝ)^total w * (27/64)^n ≤ (999/1000:ℝ)^n :=
    paid (q:=2) n K (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hg : (∑ w ∈ prefixBox n K, if w ∈ good n then weight w else 0)
      ≤ ∑ w ∈ good n, weight w := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hw => (mem_filter.mp hw).2)
      (fun _ _ _ => by unfold weight; positivity)
  rw [← box_exact]
  calc
    _ ≤ ∑ w ∈ prefixBox n K, ((if w ∈ good n then weight w else 0)
          + x^total w * a^n + (2/3:ℝ)^total w * (27/64)^n) := by
      refine sum_le_sum fun w hw => ?_
      have hx : 0 ≤ x^total w * a^n := by unfold x a; positivity
      have hy : 0 ≤ (2/3:ℝ)^total w * (27/64)^n := by positivity
      split
      · exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hx) hy
      · rename_i h
        have h1 := (mem_prefixBox.mp hw).1
        rw [mem_good] at h
        rw [zero_add]
        by_cases he : 8*total w ≤ 15*n
        · exact le_add_of_le_of_nonneg (low he) hy
        · exact le_add_of_nonneg_of_le hx (high (by omega))
    _ ≤ _ := by simp only [sum_add_distrib]; linarith


def span : ℕ → ℕ
  | 0 => 0
  | n+1 => span n + (n+1)

def chain : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n+1 => ((chain n) ×ˢ (good (n+1))).image (fun p => p.2 ++ p.1)

theorem chain_step {n : ℕ} {w : List ℕ} :
    w ∈ chain (n+1) ↔ ∃ u ∈ chain n, ∃ v ∈ good (n+1), w = v ++ u := by
  rw [chain]
  constructor
  · intro h
    obtain ⟨⟨u,v⟩, huv, eq⟩ := mem_image.mp h
    exact ⟨u,(mem_product.mp huv).1,v,(mem_product.mp huv).2,eq.symm⟩
  · rintro ⟨u,hu,v,hv,rfl⟩
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩

theorem chain_spec {n : ℕ} {w : List ℕ} (hw : w ∈ chain n) :
    w.length = span n ∧ 15*span n ≤ 8*total w ∧ total w ≤ 3*span n := by
  induction n generalizing w with
  | zero =>
    simp [chain] at hw
    simp [hw, total, span]
  | succ n ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := chain_step.mp hw
    obtain ⟨hu1,hu2,hu3⟩ := ih hu
    obtain ⟨hv1,hv2,hv3⟩ := mem_good.mp hv
    rw [span, List.length_append, total_cat]
    omega

theorem chain_bounds {n : ℕ} {w : List ℕ} (hw : w ∈ chain n) :
    w.length = span n ∧ total w ≤ 3 * span n :=
  ⟨(chain_spec hw).1, (chain_spec hw).2.2⟩


theorem mass_pos (n : ℕ) : 0 < ∑ w ∈ good n, weight w := by
  have ht : total (List.replicate n 1) = 2*n := by
    induction n with
    | zero => simp [total]
    | succ n ih =>
      rw [List.replicate_succ, total, ih]
      omega
  have hw : List.replicate n 1 ∈ good n := by
    rw [mem_good, List.length_replicate, ht]
    omega
  exact lt_of_lt_of_le (by unfold weight; positivity)
    (single_le_sum (f:=weight) (fun _ _ => by unfold weight; positivity) hw)

theorem chain_mul (n : ℕ) : (∑ w ∈ chain (n+1), weight w) =
    (∑ u ∈ chain n, weight u) * (∑ v ∈ good (n+1), weight v) := by
  rw [chain, sum_image, sum_product]
  · simp only [weight_cat, ← mul_sum, ← sum_mul]
  · rintro ⟨u,v⟩ h ⟨u',v'⟩ h' he
    have hl := (mem_good.mp (mem_product.mp h).2).1
    have hl' := (mem_good.mp (mem_product.mp h').2).1
    have ht := List.append_inj he (hl.trans hl'.symm)
    exact Prod.ext ht.2 ht.1

theorem chain_pos (n : ℕ) : 0 < ∑ w ∈ chain n, weight w := by
  induction n with
  | zero => simp [chain, weight, total]
  | succ n ih =>
    rw [chain_mul]
    exact mul_pos ih (mass_pos _)

theorem chain_weight : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ∑ w ∈ chain n, weight w := by
  let P (n : ℕ) : ℝ := ∑ w ∈ chain n, weight w
  let q : ℝ := 999/1000
  have hq : 0 < q := by unfold q; norm_num
  have hp (n) : 0 < P n := chain_pos n
  have hmono : Antitone P := by
    refine antitone_nat_of_succ_le fun n => ?_
    unfold P
    rw [chain_mul]
    exact mul_le_of_le_one_right (hp _).le
      (prefix_mass _ (fun _ hw => (mem_good.mp hw).1))
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le
    (by unfold q; norm_num : q < 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2000)))
  let f (n : ℕ) := 1 - 2000*q^n
  have hsmall (n) : P n * f n ≤ P n :=
    mul_le_of_le_one_right (hp _).le (sub_le_self _ (by positivity))
  have hf (n) (hn : N ≤ n) : 0 < f n := by
    unfold f
    have h : q^n < 1/2000 := hN n hn
    linarith
  refine ⟨P N * f N, mul_pos (hp _) (hf _ le_rfl), ?_⟩
  intro n
  rcases le_total n N with hn | hn
  · exact (hsmall N).trans (hmono hn)
  refine le_trans ?_ (hsmall n)
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    have step : P n * (1 - 2*q^(n+1)) ≤ P (n+1) := by
      unfold P
      rw [chain_mul]
      exact mul_le_mul_of_nonneg_left (mass _) (hp n).le
    have fee : f n ≤ (1 - 2*q^(n+1))*f (n+1) := by
      have hn' : 0 ≤ q^n := by positivity
      have hq' : q^(n+1) = q^n * (999/1000) := pow_succ _ _
      unfold f
      rw [hq']
      nlinarith [sq_nonneg (q^n)]
    refine ih.trans ?_
    refine (mul_le_mul_of_nonneg_left fee (hp _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right step (hf _ (by omega)).le


theorem span_twice (n : ℕ) : 2*span n = n*(n+1) := by
  induction n with
  | zero => simp [span]
  | succ n ih =>
    rw [span, mul_add, ih]
    ring

private theorem powers {s D : ℕ} (h : 5*s ≤ 3*D) : (3:ℝ)^s ≤ 2^D := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [← pow_mul, ← pow_mul, Nat.mul_comm s 3, Nat.mul_comm D 3]
  calc
    (3:ℝ)^(3*s) ≤ (2:ℝ)^(5*s) := by
      rw [pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h

theorem chain_growth {n : ℕ} (hn : 32 ≤ n) {w : List ℕ} (hw : w ∈ chain n) :
    (3:ℝ)^(span n + (2*n+2)) ≤ 2^total w := by
  have large := Nat.mul_le_mul_right (n+1) hn
  rw [← span_twice] at large
  have hs := (chain_spec hw).2.1
  apply powers
  omega

private theorem padded {n : ℕ} {w : List ℕ} (hw : w ∈ chain n) :
    (3:ℝ)^(span n + (2*n+2)) ≤ 3^64 * 2^total w := by
  by_cases hn : 32 ≤ n
  · exact (chain_growth hn hw).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num)))
  have hs := (chain_spec hw).2.1
  rw [pow_add, mul_comm]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) (powers (by omega))
    (by positivity) (by positivity)

theorem numerator_append (v u : List ℕ) :
    numerator (v ++ u) = 2^total v * numerator u + 3^u.length * numerator v := by
  induction v with
  | nil => simp [numerator, total]
  | cons e v ih =>
    rw [List.cons_append, numerator, ih, numerator, total, List.length_append, pow_add, pow_add]
    ring

def ratio (w : List ℕ) : ℝ := numerator w / (2:ℝ)^total w

theorem ratio_append (v u : List ℕ) :
    ratio (v ++ u) = ratio u + 3^u.length / (2:ℝ)^total u * ratio v := by
  unfold ratio
  rw [numerator_append, total_cat, pow_add]
  push_cast
  field_simp

theorem ratio_le (w : List ℕ) : ratio w ≤ 3^w.length := by
  induction w with
  | nil => simp [ratio, numerator, total]
  | cons e w ih =>
    rw [show e :: w = [e] ++ w by rfl, ratio_append]
    have hr : ratio [e] ≤ 1 := by
      simp only [ratio, numerator, total, List.length_nil, pow_zero, mul_zero,
        zero_add, Nat.cast_one, one_div]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have ht : (3:ℝ)^w.length / 2^total w ≤ 3^w.length :=
      div_le_self (by positivity) (one_le_pow₀ (by norm_num))
    have hu := (mul_le_of_le_one_right
      (by positivity : 0 ≤ (3:ℝ)^w.length / 2^total w) hr).trans ht
    rw [List.length_append, List.length_singleton, Nat.add_comm, pow_succ]
    linarith [show 0 ≤ (3:ℝ)^w.length by positivity]


private theorem cost_step {n : ℕ} {u v : List ℕ}
    (hu : u ∈ chain n) (hv : v ∈ good (n+1)) :
    3^u.length / (2:ℝ)^total u * ratio v ≤ 3^64 / 3^(n+1) := by
  refine (mul_le_mul_of_nonneg_left (ratio_le v) (by positivity)).trans ?_
  rw [(chain_bounds hu).1, (mem_good.mp hv).1, div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
  rw [show span n + (n+1) + (n+1) = span n + (2*n+2) by omega]
  exact padded hu

theorem chain_ratio {n : ℕ} {w : List ℕ} (hw : w ∈ chain n) :
    ratio w + 3^64 / 3^n ≤ 3^64 := by
  induction n generalizing w with
  | zero =>
    simp [chain] at hw
    simp [hw, ratio, numerator, total]
  | succ n ih =>
    obtain ⟨u,hu,v,hv,rfl⟩ := chain_step.mp hw
    rw [ratio_append]
    have fee : (3:ℝ)^64/3^(n+1) + 3^64/3^(n+1) ≤ 3^64/3^n := by
      rw [pow_succ]
      field_simp
      norm_num
      rw [pow_succ]
      linarith [show 0 ≤ (3:ℝ)^n by positivity]
    linarith only [ih hu, cost_step hu hv, fee]

theorem chain_size : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ w ∈ chain n,
    (numerator w : ℝ) ≤ C * 2^total w ∧ (3:ℝ)^(span n + (2*n+2)) ≤ 2^total w := by
  refine ⟨3^64, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 32] with n hn
  intro w hw
  refine ⟨?_, chain_growth hn hw⟩
  rw [← div_le_iff₀ (by positivity)]
  exact (le_add_of_nonneg_right (by positivity)).trans (chain_ratio hw)

end
end PositiveBlock

