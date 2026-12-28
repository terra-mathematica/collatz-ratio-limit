import RatioLimit.PrefixExit
import RatioLimit.Tree

namespace RL
open Cuts
open scoped Classical
noncomputable section

def runLength (y : ℝ) : ℕ :=
  if h : ∃ k : ℕ, 1 < 2^k*y then Nat.find h else 0

theorem runLength_band {y : ℝ} (hy : 0 < y) (hu : y ≤ 1) :
    1 ≤ runLength y ∧ RealBand y (runLength y) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1/y) (show (1:ℝ) < 2 by norm_num)
  have ex : ∃ k : ℕ, 1 < 2^k*y := ⟨k,(div_lt_iff₀ hy).mp hk⟩
  rw [runLength, dite_eq_left ex]
  have hi := Nat.find_spec ex
  have hp : 1 ≤ Nat.find ex := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    rw [he, pow_zero,one_mul] at hi
    exact (not_lt.mpr hu) hi)
  refine ⟨hp, hi, ?_⟩
  have hm := le_of_not_gt (Nat.find_min ex (show Nat.find ex - 1 < Nat.find ex by omega))
  calc
    _ = 2 * (2^(Nat.find ex-1)*y) := by
      conv => lhs; rw [← Nat.sub_add_cancel hp, pow_succ]
      ring
    _ ≤ 2 := by linarith

def volume (y : ℝ) (w : List ℕ) :=
  if survives y w then weight w * (height y w * (runLength (height y w) : ℝ)) else 0

def scalar (y : ℝ) := if 0 < y ∧ y ≤ 2/3 then ∑' w, volume y w else 0

def signed (c y : ℝ) (w : List ℕ) := volume y w - c * exit y w

theorem height_pos {y : ℝ} (hy : 0 < y) (w : List ℕ) : 0 < height y w := by
  unfold height
  positivity

theorem volume_nonneg {y : ℝ} (hy : 0 < y) (w : List ℕ) : 0 ≤ volume y w := by
  have h := height_pos hy w
  unfold volume weight
  split <;> positivity

theorem total_cat (v u : List ℕ) : total (v++u) = total u + total v := by
  induction v with
  | nil => simp [total]
  | cons e v ih => simp [total, ih, add_assoc]

theorem height_cat (y : ℝ) (v u : List ℕ) :
    height y (v++u) = height (height y u) v := by
  simp only [height, total_cat, List.length_append, pow_add]
  ring

theorem weight_cat (v u : List ℕ) : weight (v++u) = weight u * weight v := by
  rw [weight, total_cat, pow_add]; rfl

theorem survives_cat (y : ℝ) (v u : List ℕ) :
    survives y (v++u) ↔ survives y u ∧ survives (height y u) v := by
  induction v with
  | nil => simp [survives,passing]
  | cons e v ih =>
    rw [List.cons_append,survives_cons,ih,← List.cons_append,height_cat,survives_cons]
    exact and_assoc

theorem volume_cat (y : ℝ) (v u : List ℕ) :
    volume y (v++u) = if survives y u then weight u * volume (height y u) v else 0 := by
  simp only [volume, survives_cat, height_cat, weight_cat, mul_assoc]
  split_ifs <;> simp_all

theorem exit_cat (y : ℝ) (v u : List ℕ) (hv : v ≠ []) :
    exit y (v++u) = if survives y u then weight u * exit (height y u) v else 0 := by
  cases v with
  | nil => contradiction
  | cons e v =>
    rw [List.cons_append,exit_cons,survives_cat,← List.cons_append,height_cat,weight_cat,exit_cons]
    split_ifs <;> simp_all

theorem exit_survives {y : ℝ} {w : List ℕ} (h : survives y w) : exit y w = 0 := by
  cases w with
  | nil => simp [exit]
  | cons e u =>
    rw [survives_cons] at h
    rw [exit_cons, ite_eq_right (fun hs => (not_lt.mpr h.2) hs.2)]

theorem signed_cat (c y : ℝ) (v u : List ℕ) (hu : survives y u) :
    signed c y (v++u) = weight u * signed c (height y u) v := by
  rw [signed, signed, volume_cat, ite_eq_left hu]
  by_cases hv : v = []
  · subst v
    rw [List.nil_append, exit_survives hu]
    simp [exit]
  rw [exit_cat y v u hv, ite_eq_left hu]
  ring

theorem survives_before {y : ℝ} {u : List ℕ} (hu : u ≠ []) :
    survives y u ↔ passing y u.length u ∧ height y u ≤ 2/3 := by
  cases u with
  | nil => contradiction
  | cons e w =>
    rw [survives_cons, List.length_cons, passing]
    simp only [lt_self_iff_false, false_implies, and_true]
    rfl
end
end RL
