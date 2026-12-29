import GapRare

/-!
Comparison with the actual capped RL tree at one fixed source and
time. All shortcut visits are retained, even if the target is periodic.
-/

namespace IntegerRoots.Gap.Mix
open RL Cuts Finset
open scoped Classical
noncomputable section

theorem odd_add (x i j : ℕ) :
    oddCount x (i+j) = oddCount x i + oddCount (T^[i] x) j := by
  induction i generalizing x with
  | zero => simp [oddCount]
  | succ i ih =>
    rw [Nat.succ_add,oddCount,oddCount,Function.iterate_succ_apply,ih]
    omega

theorem G_add (x i j : ℕ) : G x (i+j) = G x i * G (T^[i] x) j := by
  unfold G
  rw [odd_add,pow_add,pow_add]
  ring

theorem G_zero (x : ℕ) : G x 0 = 1 := by simp [G,oddCount]

theorem G_next (x t : ℕ) :
    G x (t+1) = (if x%2=1 then 3/2 else 1/2) * G (T x) t := by
  rw [Nat.add_comm, G_add]
  have hu : G x 1 = if x%2=1 then 3/2 else 1/2 := by
    unfold G
    split <;> simp_all [oddCount]
  rw [hu,Function.iterate_one]

def within (x t : ℕ) (y : ℝ) : Prop := ∀ j ≤ t, y * G x j ≤ G x t

theorem within_next (x t : ℕ) (y : ℝ) :
    within x (t+1) y ↔ within (T x) t y ∧ y ≤ G x (t+1) := by
  have he (j) : y * G x (j+1) ≤ G x (t+1) ↔ y * G (T x) j ≤ G (T x) t := by
    rw [G_next,G_next,mul_left_comm y]
    exact mul_le_mul_iff_right₀ (by split <;> norm_num)
  constructor
  · intro h
    exact ⟨fun j hj => (he j).mp (h _ (by omega)),by simpa [G_zero] using h 0 (by omega)⟩
  rintro ⟨h,h'⟩ (_|j) hj
  · simpa [G_zero] using h'
  exact (he j).mpr (h j (by omega))

theorem decode_full {x t : ℕ} (ht : 0 < t) (hx : x%2=1) :
    total (decode x t) = t := by
  cases t with
  | zero => omega
  | succ t =>
    have := decode_total (T x) t
    simp only [decode,hx,ite_true,total]
    omega

theorem decode_height {x t : ℕ} (ht : total (decode x t) = t) (y : ℝ) :
    height y (decode x t) = y / G x t := by
  rw [height,ht,decode_length,G,div_div_eq_mul_div,mul_div_assoc]

theorem cap_exact (x t : ℕ) (y : ℝ) :
    within x t y ↔ survives y (decode x t) ∧ y ≤ G x t := by
  induction t generalizing x with
  | zero => simp [within,G_zero,decode,survives,passing]
  | succ t ih =>
    rw [within_next,ih]
    by_cases h : x%2=1
    · have he : survives y (decode x (t+1)) ↔ survives y (decode (T x) t) ∧ y ≤ G (T x) t := by
        have ht := decode_height (decode_full (t:=t+1) (by omega) h) y
        rw [eq_div_iff (G_pos x (t+1)).ne'] at ht
        have hu : height y (decode x (t+1)) ≤ 2/3 ↔ y ≤ G (T x) t := by
          rw [G_next,ite_eq_left h] at ht
          have hp := G_pos (T x) t
          constructor
          · intro hh
            nlinarith
          intro hh
          nlinarith
        simp only [decode,h,ite_true,survives_cons] at hu ⊢
        rw [hu]
      rw [he]
    simp only [decode,h,ite_false]
    have hu : y ≤ G x (t+1) → y ≤ G (T x) t := by
      rw [G_next,ite_eq_right h]
      intro hh
      linarith [G_pos (T x) t]
    tauto

theorem value_affine {n : ℕ} {w : List ℕ} (hl : legal3 n w) :
    2^total w*n = 3^w.length*value n w + numerator w := by
  induction w with
  | nil => simp [total,value,numerator]
  | cons e w ih =>
    have hi := ih ((labels3 _).tail _ _ hl)
    have he := value_step hl
    rw [total,pow_add _ (total w),mul_right_comm _ _ n,hi,
      List.length_cons,numerator,pow_succ (3:ℕ)]
    calc
      _ = 3^w.length*(2^(e+1)*value n w)+2^(e+1)*numerator w := by ring
      _ = _ := by rw [← he]; ring

theorem decode_value {n : ℕ} {w : List ℕ} (hl : legal3 n w) :
    decode (value n w) (total w) = w := by
  apply (affine_forces (x:=value n w) (y:=n) le_rfl _).1
  simpa only [Nat.sub_self,pow_zero,one_mul] using value_affine hl

theorem decode_legal {x n t : ℕ} (he : T^[t] x = n) : legal3 n (decode x t) := by
  have hu := decode_offset (oddCount x t) x t
  have hm := ZMod.natCast_self (3^oddCount x t)
  push_cast at hm
  rw [he,hm,zero_mul,zero_mul,zero_add] at hu
  rw [legal3,decode_length,res3,map_natCast]
  exact hu

theorem word_realized {x n t : ℕ} (he : T^[t] x = n)
    (ht : 0 < t) (hx : x%2=1) {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) (hc : within x t y) :
    decode x t ∈ words n y ∧ total (decode x t) = t ∧ value n (decode x t) = x := by
  have hl := decode_legal he
  have hf := decode_full ht hx
  refine ⟨(mem_words hy hu).mpr ⟨hl,((cap_exact x t y).mp hc).1⟩,hf,?_⟩
  have ha := value_affine hl
  have hb := decode_affine x t
  rw [hf] at ha
  rw [he,hf,Nat.sub_self,pow_zero,one_mul,ha] at hb
  exact Nat.mul_left_cancel (by positivity) (Nat.add_right_cancel hb)

theorem word_within {n : ℕ} {w : List ℕ} {y : ℝ}
    (hy : 0 < y) (hu : y ≤ 1) (hw : w ∈ words n y) :
    within (value n w) (total w) y := by
  obtain ⟨hl,hc⟩ := (mem_words hy hu).mp hw
  apply (cap_exact _ _ _).mpr
  rw [decode_value hl]
  refine ⟨hc,?_⟩
  have hi : height y w ≤ 1 := by
    by_cases he : w = []
    · subst w
      simpa [height,total] using hu
    linarith [((survives_before he).mp hc).2]
  have hh := decode_height (x:=value n w) (t:=total w)
    (by rw [decode_value hl]) y
  rw [decode_value hl] at hh
  rw [hh,div_le_iff₀ (G_pos _ _),one_mul] at hi
  exact hi

end
end IntegerRoots.Gap.Mix
