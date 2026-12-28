import RatioLimit.Spectral
import RatioLimit.Prefix

/- Finite mixtures of translated suffix laws. The discarded part is bounded
   in total variation, while the retained part is grouped by total exponent. -/
namespace RL
open Finset
noncomputable section
variable {N : ℕ} [NeZero N] {ι : Type*}

def mixture (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (z : ι → ZMod N)
    (ν : ℕ → ZMod N → ℝ) (x : ZMod N) :=
  ∑ i ∈ S, w i * ν (d i) (x-z i)

def slice (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (z : ι → ZMod N)
    (k : ℕ) (x : ZMod N) :=
  ∑ i ∈ S, if d i = k ∧ z i = x then w i else 0

theorem slice_mass (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (z : ι → ZMod N)
    (k : ℕ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∑ x, slice S d w z k x ≤ ∑ i ∈ S, w i := by
  unfold slice
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  by_cases h : d i = k
  · simp [h]
  · simpa [h] using hw i hi

theorem mixture_eq (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (z : ι → ZMod N)
    (ν : ℕ → ZMod N → ℝ) (D : Finset ℕ) (hd : ∀ i ∈ S, d i ∈ D) (x : ZMod N) :
    mixture S d w z ν x = ∑ k ∈ D, conv (slice S d w z k) (ν k) x := by
  have he (k : ℕ) : conv (slice S d w z k) (ν k) x =
      ∑ i ∈ S, if d i = k then w i * ν k (x - z i) else 0 := by
    simp only [conv,slice,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : d i = k <;> simp [h, ite_mul]
  simp_rw [he]
  rw [sum_comm]
  exact sum_congr rfl fun i hi => by simp [hd i hi]

theorem mixture_bound (S : Finset ι) (d : ι → ℕ) (w : ι → ℝ) (z : ι → ZMod N)
    (ν : ℕ → ZMod N → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ x, |mixture S d w z ν x|) ≤ ∑ i ∈ S, w i * ∑ x, |ν (d i) x| := by
  refine (norm_sum_le_sum_norm S (fun i x => w i * ν (d i) (x - z i))).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  simp only [abs_mul, abs_of_nonneg (hw i hi), ← mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight (-z i)) _ _
    (fun x => by simp [sub_eq_add_neg])

theorem diff_le_twice (t : ZMod N) (f : ZMod N → ℝ) :
    (∑ x, |f x - trAverage 3 t f x|) ≤ 2 * ∑ x, |f x| := by
  apply avg_of_translations 3 (by decide)
  intro j
  refine (sum_le_sum (fun x (_ : x ∈ univ) => abs_sub (f x) (f (x - (j.val : ZMod N)*t)))).trans ?_
  rw [sum_add_distrib, two_mul]
  exact le_of_eq (congrArg (fun u : ℝ => (∑ x, |f x|) + u)
    (Fintype.sum_equiv (Equiv.addRight (-((j.val : ZMod N)*t))) _ _
      (fun x => by simp [sub_eq_add_neg])))

theorem mixture_high (S : Finset ι) (d b : ι → ℕ) (w : ι → ℝ) (z : ι → ZMod N)
    (ν : ℕ → ZMod N → ℝ) (t : ZMod N) {j : ℕ} {A ε : ℝ}
    (hA : 0 ≤ A) (he : 0 ≤ ε) (hN : N ≤ 3^(20*(j+1)))
    (hw : ∀ i ∈ S, 0 ≤ w i)
    (hc : ∀ i ∈ S, w i ≤ (1/2:ℝ)^(d i))
    (hm : ∑ i ∈ S, w i ≤ 1)
    (hinj : ∀ i ∈ S, ∀ k ∈ S, d i = d k → b i = b k → i = k)
    (hz : ∀ i ∈ S, (b i : ZMod N) = 2^(d i) * z i)
    (hbad : ∑ i ∈ S.filter (fun i => ¬prefixGood j (d i) (b i)), w i ≤ prefixLoss j)
    (hν : ∀ k, ∑ x, |ν k x| ≤ A)
    (hchar : ∀ k, ∀ a : ZMod N, t * a ≠ 0 → ‖coeff (ν k) a‖ ≤ ε) :
    (∑ x, |mixture S d w z ν x - trAverage 3 t (mixture S d w z ν) x|) ≤
      2 * (prefixLoss j * A) + ((80*(j+1)+1:ℕ):ℝ) * (2 * Real.sqrt (1 + (j:ℝ)^4) * ε) := by
  let G := fun i => prefixGood j (d i) (b i)
  let T := S.filter G
  let R := S.filter (fun i => ¬G i)
  let D := range (80*(j+1)+1)
  have ht : T ⊆ S := filter_subset _ _
  have hr : R ⊆ S := filter_subset _ _
  have hd : ∀ i ∈ T, d i ∈ D := by
    intro i hi
    have hg : prefixGood j (d i) (b i) := (mem_filter.mp hi).2
    exact mem_range.mpr (Nat.lt_succ_of_le hg.2.1)
  rw [← card_range (80*(j+1)+1)]
  refine sum_conv_average 3 (by decide) t D (slice T d w z) ν _ (by positivity) he ?_ ?_ ?_
    (fun k _ => hchar k) ?_
  · intro k _ x
    exact sum_nonneg fun i hi => ite_nonneg (hw i (ht hi)) le_rfl
  · intro k _ x
    unfold slice
    rw [← sum_filter]
    refine prefix_slice (d := k) _ b w hN x ?_ ?_ ?_ ?_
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
end RL
