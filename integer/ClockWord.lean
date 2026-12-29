import IntegerRoots

/-!
Terra Mathematica. Binary shortcut words are listed from the endpoint
back to the start. The parity criterion does not assume positivity of
the quotient of an affine congruence. It proves positivity by induction.
-/
namespace ClockWord

def T (x : ℕ) := if x % 2 = 1 then (3*x+1)/2 else x/2

def ones : List Bool → ℕ
  | [] => 0
  | false::u => ones u
  | true::u => ones u + 1

def offset : List Bool → ℕ
  | [] => 0
  | false::u => offset u
  | true::u => 3*offset u + 2^u.length

def Realizes : List Bool → ℕ → ℕ → Prop
  | [], x, w => x = w ∧ 0 < w
  | b::u, x, w => ∃ a : ℕ, Realizes u x a ∧ T a = w ∧ (a%2 = 1 ↔ b = true)

theorem endpoints {u : List Bool} {x w : ℕ} (h : Realizes u x w) :
    0 < x ∧ 0 < w ∧ 2^u.length*w = 3^ones u*x + offset u := by
  induction u generalizing w with
  | nil =>
    obtain ⟨rfl,hx⟩ := h
    exact ⟨hx,hx,by simp [ones,offset]⟩
  | cons b u ih =>
    obtain ⟨a,ha,rfl,he⟩ := h
    obtain ⟨hx,hh,hq⟩ := ih ha
    cases b
    · have h2 : 2*T a = a := by
        simp at he
        simp only [T,he, Nat.zero_ne_one, ↓reduceIte]
        omega
      exact ⟨hx, by omega, by rw [List.length_cons, pow_succ, mul_assoc,h2,ones,offset,hq]⟩
    · have h2 : 2*T a = 3*a+1 := by
        rw [T, ite_eq_left (he.mpr rfl)]
        have := he.mpr rfl
        omega
      refine ⟨hx,by omega,?_⟩
      rw [List.length_cons,pow_succ,mul_assoc,h2,ones,offset,pow_succ]
      linear_combination 3 * hq

theorem realizes_iff {w : ℕ} (hw : 0 < w) (u : List Bool) :
    (∃ x, Realizes u x w) ↔ 2^u.length*w ≡ offset u [MOD 3^ones u] := by
  constructor
  · rintro ⟨x,h⟩
    rw [(endpoints h).2.2]
    simp [Nat.ModEq,Nat.add_mod]
  induction u generalizing w with
  | nil => exact fun _ => ⟨w,rfl,hw⟩
  | cons b u ih =>
    cases b
    · simp only [ones,offset,List.length_cons,pow_succ,mul_assoc]
      intro h
      obtain ⟨x,hx⟩ := (ih (w:=2*w) (by omega)) h
      exact ⟨x,2*w,hx,by simp [T],by simp⟩
    · rw [ones,offset,List.length_cons,pow_succ 2,mul_assoc,pow_succ' 3]
      intro h
      have ha : 2^u.length * (2*w) ≡ 2^u.length * 1 [MOD 3] := by
        have h' := Nat.ModEq.of_dvd (dvd_mul_right 3 (3^ones u)) h
        simpa [Nat.ModEq,Nat.add_mod] using h'
      have hc : Nat.Coprime 3 (2^u.length) :=
        Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2)
      have hd := Nat.ModEq.cancel_left_of_coprime hc ha
      unfold Nat.ModEq at hd
      let a := (2*w)/3
      have hap : 0 < a := by unfold a; omega
      have he : 2*w = 3*a+1 := by unfold a; omega
      rw [he,show 2^u.length*(3*a+1)=3*(2^u.length*a)+2^u.length by ring] at h
      have h' : 2^u.length*a ≡ offset u [MOD 3^ones u] :=
        Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_right_cancel' _ h)
      obtain ⟨x,hx⟩ := ih hap h'
      have ha' : a%2 = 1 := by omega
      refine ⟨x,a,hx,?_,by simp [ha']⟩
      rw [T, ite_eq_left ha']
      omega

/-- At fixed endpoint a legal binary word determines one positive start. -/
theorem unique_start {w : ℕ} (hw : 0 < w) (u : List Bool) :
    (∃! x, Realizes u x w) ↔ 2^u.length*w ≡ offset u [MOD 3^ones u] := by
  rw [← realizes_iff hw]
  refine ⟨fun h => h.exists, ?_⟩
  rintro ⟨x,hx⟩
  refine ⟨x,hx,fun a ha => ?_⟩
  apply Nat.mul_left_cancel (show 0 < 3^ones u by positivity)
  have := (endpoints hx).2.2
  have := (endpoints ha).2.2
  omega


theorem unique_end_word {x w z : ℕ} {u v : List Bool}
    (hu : Realizes u x w) (hv : Realizes v x z) (hl : u.length = v.length) :
    u = v ∧ w = z := by
  induction u generalizing w z v with
  | nil =>
    cases v with
    | nil =>
      obtain ⟨rfl,_⟩ := hu
      exact ⟨rfl,hv.1⟩
    | cons => simp at hl
  | cons b u ih =>
    cases v with
    | nil => simp at hl
    | cons c v =>
      obtain ⟨a,ha,rfl,he⟩ := hu
      obtain ⟨d,hd,rfl,hf⟩ := hv
      obtain ⟨rfl,rfl⟩ := ih ha hd (by simpa using hl)
      have := he.symm.trans hf
      cases b <;> cases c <;> simp_all

/-- A fixed reversed word with gain above one picks at most one
target in [Y,2Y), provided 2^length ≥ Y. -/
theorem one_in_octave {u : List Bool} {Y w z x y : ℕ}
    (hy : Y ≤ 2^u.length) (hg : 2^u.length < 3^ones u)
    (hw : Y ≤ w) (hW : w < 2*Y) (hz : Y ≤ z) (hZ : z < 2*Y)
    (hu : Realizes u x w) (hv : Realizes u y z) : w = z := by
  have ep := (endpoints hu).2.1
  have eq := (endpoints hv).2.1
  have hm := ((realizes_iff ep u).mp ⟨x,hu⟩).trans
    ((realizes_iff eq u).mp ⟨y,hv⟩).symm
  have hc : Nat.Coprime (3^ones u) (2^u.length) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.pow_right _ (by decide : Nat.Coprime 3 2))
  have hr := Nat.ModEq.cancel_left_of_coprime hc hm
  have he : Y + (w-Y) ≡ Y + (z-Y) [MOD 3^ones u] := by
    simpa only [Nat.add_sub_of_le hw,Nat.add_sub_of_le hz] using hr
  have he' := Nat.ModEq.add_left_cancel' _ he
  unfold Nat.ModEq at he'
  rw [Nat.mod_eq_of_lt (by omega : w-Y < 3^ones u),
      Nat.mod_eq_of_lt (by omega : z-Y < 3^ones u)] at he'
  omega

end ClockWord
