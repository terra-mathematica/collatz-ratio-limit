import UniformOrbit

/-!
For a tree with no repeated labels, the same erased key controls the
signed sum with normalization 1/n. All constants are now independent
of both the height and the target.
-/

namespace IntegerRoots.Gap.Uniform
open RL Cuts Finset Filter Mix
open scoped Classical Topology
noncomputable section

def scaled (a n : ℕ) (y : ℝ) (e : ℕ × ℕ → ℝ) (x : ℕ) :=
  (2:ℝ)^a / (n:ℝ) * charge n y e x

theorem scaled_bound {n a x : ℕ} (hn : 0 < n) (hx : 2^a ≤ x)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hsingle : Single n y) {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1) :
    |scaled a n y e x| ≤ 1 := by
  have hp := (show (0:ℝ) < n by exact_mod_cast hn)
  rw [scaled,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^a / (n:ℝ)),
    div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hx : (2:ℝ)^a ≤ x)
    (abs_nonneg _)).trans (charge_single hy hu hsingle he x)

def sample (a n s r : ℕ) (y : ℝ) (e : ℕ × ℕ → ℝ) (w : List ℕ) (m z : ℕ) :=
  if h : ∃ v, 2^a ≤ v ∧ good n s r v ∧ key s r v = (w,m,z)
    then scaled a n y e h.choose else 0

theorem sample_bound {n : ℕ} (hn : 0 < n) (a s r : ℕ)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hsingle : Single n y) {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1)
    (w : List ℕ) (m z : ℕ) : |sample a n s r y e w m z| ≤ 1 := by
  unfold sample
  split
  · rename_i h
    exact scaled_bound hn h.choose_spec.1 hy hu hsingle he
  norm_num

def probe (a n s r : ℕ) (y : ℝ) (e : ℕ × ℕ → ℝ) (x : ℕ) :=
  sample a n s r y e (decode x s) (oddCount (T^[s] x) r) (T^[s+r] x)

theorem probe_good {x n a s r : ℕ} (hs : 0 < s) (hx : 2^a ≤ x)
    (hg : good n s r x) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (e : ℕ × ℕ → ℝ) : probe a n s r y e x = scaled a n y e x := by
  have h : ∃ v, 2^a ≤ v ∧ good n s r v ∧ key s r v = (decode x s,oddCount (T^[s] x) r,T^[s+r] x) :=
    ⟨x,hx,hg,rfl⟩
  rw [probe,sample,dite_eq_left h,scaled,scaled,
    charge_eq hy hu hs h.choose_spec.2.1 hg h.choose_spec.2.2 e]

theorem replace_probe {n : ℕ} (hn : 0 < n) {a s r : ℕ} (hs : 0 < s) (h : s+r ≤ a)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hsingle : Single n y) {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1)
    {b : Trit 1 → ℝ} (hb : ∀ i, |b i| ≤ 1) :
    |(2:ℝ)^a / (n:ℝ) * markedTotal a n y e b -
      ∑ i ∈ range (2^a), b (2^a+i:ℕ) * probe a n s r y e (2^a+i)| ≤
        2*(2^(s+r+1)+2^a*(32*(31/32:ℝ)^s)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rare n h) (by norm_num))
  rw [markedTotal,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  let x := 2^a+i
  have hx : 2^a ≤ x := Nat.le_add_right _ _
  rw [mul_left_comm,← mul_sub]
  change |b x * (scaled a n y e x-probe a n s r y e x)| ≤ _
  by_cases hg : good n s r x
  · rw [probe_good hs hx hg hy hu,sub_self,mul_zero,abs_zero]
    split <;> norm_num
  rw [ite_eq_left hg,mul_one,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans
    ((abs_sub _ _).trans ((add_le_add (scaled_bound hn hx hy hu hsingle he)
      (sample_bound hn a s r hy hu hsingle he _ _ _)).trans (by norm_num)))

theorem marked_uniform {n : ℕ} (hn : 0 < n) {a s r : ℕ}
    (hs : 0 < s) (h : s+r ≤ a)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hsingle : Single n y) {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1)
    {b : Trit 1 → ℝ} (hz : ∑ i, b i = 0) (hb : ∀ i, |b i| ≤ 1)
    {E : ℝ} (ht : ∀ p : ℕ, p ≤ s → 3^p * totalBudget r (p+1) ≤ E) :
    |markedTotal a n y e b| ≤ (n:ℝ) * (E + loss a s r) := by
  let U := ∑ i ∈ range (2^a), b (2^a+i:ℕ) * probe a n s r y e (2^a+i)
  have he' : (2:ℕ)^s*2^(a-s) = 2^a := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have he'' : (2:ℝ)^s*2^(a-s) = 2^a := by exact_mod_cast he'
  have hu' : |U| ≤ 2^a*E + 5*2^s*(period r (s+1):ℝ) := by
    have hh := prefix_erasure s r (2^a) (2^(a-s)) hz hb (sample_bound hn a s r hy hu hsingle he) ht
    rw [he',Nat.cast_pow,Nat.cast_ofNat,mul_add,← mul_assoc,he''] at hh
    exact hh.trans_eq (by ring)
  have hp := (show (0:ℝ) < n by exact_mod_cast hn)
  have hf := (abs_sub_le ((2:ℝ)^a/(n:ℝ) * markedTotal a n y e b) U 0).trans
    (add_le_add (replace_probe hn hs h hy hu hsingle he hb) (by simpa only [sub_zero] using hu'))
  rw [sub_zero,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^a/(n:ℝ)),
    div_mul_eq_mul_div,div_le_iff₀ hp] at hf
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
  refine hf.trans_eq ?_
  unfold loss
  field_simp
  ring

theorem marked_square_uniform :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ a : ℕ, N ≤ a →
      ∀ n : ℕ, 0 < n → ∀ y : ℝ, 0 < y → y ≤ 1 → Single n y →
      ∀ e : ℕ × ℕ → ℝ, (∀ p, |e p| ≤ 1) →
      ∀ b : Trit 1 → ℝ, (∑ i, b i = 0) → (∀ i, |b i| ≤ 1) →
      |markedTotal a n y e b| ≤ (n:ℝ) * (C / ((a:ℝ)+1)^2) := by
  obtain ⟨K,hk,H⟩ := budget_power (2+130) 130
  obtain ⟨L,hL⟩ := eventually_atTop.mp (H.and exponential_dominates)
  refine ⟨9*(K+265),by positivity,2*L+4,?_⟩
  intro a ha n hn y hy hu hsingle e he b hz hb
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let r := a/2
  have hr : 2 ≤ r := by unfold r; omega
  have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have ha' : r+r ≤ a := by unfold r;omega
  obtain ⟨hh,hx⟩ := hL r (by unfold r; omega)
  have hs : lead r+r ≤ a := by have := lead_le hr hx; omega
  have ht (p : ℕ) (hp : p ≤ lead r) :
      3^p * totalBudget r (p+1) ≤ K/(r:ℝ)^2 := by
    have hu₁ : (3:ℝ)^(p+1) ≤ (r:ℝ)^130 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : p+1 ≤ lead r+1)).trans
        (lead_mod hr)
    have hu₂ : (3:ℝ)^p ≤ (r:ℝ)^130 :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (by omega : p ≤ lead r+1)).trans
        (lead_mod hr)
    refine (mul_le_mul hu₂ (hh _ hu₁) (totalBudget_nonneg _ _) (by positivity)).trans_eq ?_
    rw [pow_add]
    field_simp
  have hl := marked_uniform hn (lead_pos hr) hs hy hu hsingle he hz hb ht
  refine hl.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (loss_bound hr ha' hx))
    hn'.le).trans ?_)
  rw [← add_div,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hw : (a:ℝ)+1 ≤ 3*r :=
    by exact_mod_cast (show a+1 ≤ 3*r by unfold r;omega)
  calc
    _ ≤ (n:ℝ) * (K+265) * (3*(r:ℝ))^2 := by gcongr
    _ = _ := by ring

end
end IntegerRoots.Gap.Uniform
