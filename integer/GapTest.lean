import GapTransport

/-!
The actual signed sum over all visits becomes a bounded test on each
octave. Off the good set the estimate only loses twice the exceptional
mass, uniformly in the initial height.
-/

namespace IntegerRoots.Gap.Mix
open RL Cuts Finset
open scoped Classical
noncomputable section

def normal (n : ℕ) := (n:ℝ) * (3*(n:ℝ)+1)

theorem normal_pos {n : ℕ} (hn : 0 < n) : 0 < normal n := by unfold normal; positivity

def observed (a n : ℕ) (y : ℝ) (e : ℕ × ℕ → ℝ) (x : ℕ) :=
  (2:ℝ)^a / normal n * charge n y e x

theorem observed_bound {n a x : ℕ} (hn : 0 < n) (hx : 2^a ≤ x)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1) :
    |observed a n y e x| ≤ 1 := by
  have hp := normal_pos hn
  rw [observed,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^a / normal n),
    div_mul_eq_mul_div,div_le_iff₀ hp,one_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hx : (2:ℝ)^a ≤ x)
    (abs_nonneg _)).trans (charge_bound hn hy hu he x)

def test (a n s r : ℕ) (y : ℝ) (e : ℕ × ℕ → ℝ) (w : List ℕ) (m z : ℕ) :=
  if h : ∃ v, 2^a ≤ v ∧ good n s r v ∧ key s r v = (w,m,z)
    then observed a n y e h.choose else 0

theorem test_bound {n : ℕ} (hn : 0 < n) (a s r : ℕ)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1)
    (w : List ℕ) (m z : ℕ) : |test a n s r y e w m z| ≤ 1 := by
  unfold test
  split
  · rename_i h
    exact observed_bound hn h.choose_spec.1 hy hu he
  norm_num

def readout (a n s r : ℕ) (y : ℝ) (e : ℕ × ℕ → ℝ) (x : ℕ) :=
  test a n s r y e (decode x s) (oddCount (T^[s] x) r) (T^[s+r] x)

theorem readout_good {x n a s r : ℕ} (hs : 0 < s) (hx : 2^a ≤ x)
    (hg : good n s r x) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1)
    (e : ℕ × ℕ → ℝ) : readout a n s r y e x = observed a n y e x := by
  have h : ∃ v, 2^a ≤ v ∧ good n s r v ∧ key s r v = (decode x s,oddCount (T^[s] x) r,T^[s+r] x) :=
    ⟨x,hx,hg,rfl⟩
  rw [readout,test,dite_eq_left h,observed,observed,
    charge_eq hy hu hs h.choose_spec.2.1 hg h.choose_spec.2.2 e]

def markedTotal (a n : ℕ) (y : ℝ) (e : ℕ × ℕ → ℝ) (b : Trit 1 → ℝ) :=
  ∑ i ∈ range (2^a), b (2^a+i:ℕ) * charge n y e (2^a+i)

theorem replace_test {n : ℕ} (hn : 0 < n) {a s r : ℕ} (hs : 0 < s) (h : s+r ≤ a)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1)
    {b : Trit 1 → ℝ} (hb : ∀ i, |b i| ≤ 1) :
    |(2:ℝ)^a / normal n * markedTotal a n y e b -
      ∑ i ∈ range (2^a), b (2^a+i:ℕ) * readout a n s r y e (2^a+i)| ≤
        2*(2^(s+r+1)+2^a*(32*(31/32:ℝ)^s)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rare n h) (by norm_num))
  rw [markedTotal,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  let x := 2^a+i
  have hx : 2^a ≤ x := Nat.le_add_right _ _
  rw [mul_left_comm,← mul_sub]
  change |b x * (observed a n y e x-readout a n s r y e x)| ≤ _
  by_cases hg : good n s r x
  · rw [readout_good hs hx hg hy hu,sub_self,mul_zero,abs_zero]
    split <;> norm_num
  rw [ite_eq_left hg,mul_one,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hb _)).trans
    ((abs_sub _ _).trans ((add_le_add (observed_bound hn hx hy hu he)
      (test_bound hn a s r hy hu he _ _ _)).trans (by norm_num)))

/-- Combined loss before choosing the scales. -/
def loss (a s r : ℕ) : ℝ :=
  (5*2^s*period r (s+1) + 2*2^(s+r+1))/2^a + 64*(31/32:ℝ)^s

theorem marked_bound_of_prefix {n : ℕ} (hn : 0 < n) {a s r : ℕ}
    (hs : 0 < s) (h : s+r ≤ a)
    {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) {e : ℕ × ℕ → ℝ} (he : ∀ p, |e p| ≤ 1)
    {b : Trit 1 → ℝ} (hz : ∑ i, b i = 0) (hb : ∀ i, |b i| ≤ 1)
    {E : ℝ} (ht : ∀ p : ℕ, p ≤ s → 3^p * totalBudget r (p+1) ≤ E) :
    |markedTotal a n y e b| ≤ normal n * (E + loss a s r) := by
  let U := ∑ i ∈ range (2^a), b (2^a+i:ℕ) * readout a n s r y e (2^a+i)
  have he' : (2:ℕ)^s*2^(a-s) = 2^a := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  have he'' : (2:ℝ)^s*2^(a-s) = 2^a := by exact_mod_cast he'
  have hu' : |U| ≤ 2^a*E + 5*2^s*(period r (s+1):ℝ) := by
    have hh := prefix_erasure s r (2^a) (2^(a-s)) hz hb (test_bound hn a s r hy hu he) ht
    rw [he',Nat.cast_pow,Nat.cast_ofNat,mul_add,← mul_assoc,he''] at hh
    exact hh.trans_eq (by ring)
  have hp := normal_pos hn
  have hf := (abs_sub_le ((2:ℝ)^a/normal n * markedTotal a n y e b) U 0).trans
    (add_le_add (replace_test hn hs h hy hu he hb) (by simpa only [sub_zero] using hu'))
  rw [sub_zero,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^a/normal n),
    div_mul_eq_mul_div,div_le_iff₀ hp] at hf
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^a)
  refine hf.trans_eq ?_
  unfold loss
  field_simp
  ring

end
end IntegerRoots.Gap.Mix
