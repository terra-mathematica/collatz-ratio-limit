import RatioLimit.Unconditional
import PairForest

/-!
Scalar duality on a finite height-labelled tree. The even child is first.
The integrals use the mean already proved in RatioLimit. The combinatorial
theorem is independent of the labels and of the rule selecting children.
-/
namespace IntegerRoots
open PairForest RL
open scoped Classical
noncomputable section

def Within : Tree → ℝ → Prop
  | .empty, _ => True
  | .node _ e o, h => 0 < h ∧ h ≤ 1 ∧ Within e (2*h) ∧ Within o (2*h/3)

def seed (f : ℝ → ℝ) : Tree → ℝ → ℝ
  | .empty, _ => 0
  | .node _ _ _, h => f h / h

def defect (f : ℝ → ℝ) : Tree → ℝ → ℝ
  | .empty, _ => 0
  | .node _ e o, h =>
    (seed f e (2*h) + seed f o (2*h/3) - (f (2*h) + f (2*h/3))/(2*h)) +
    defect f e (2*h) + defect f o (2*h/3)

def source (f : ℝ → ℝ) (t : Tree) (h : ℝ) := seed f t h + defect f t h

theorem node_duality (f : ℝ → ℝ) (v : ℕ) (e o : Tree) (h : ℝ) :
    source f (.node v e o) h =
    (f h / h - (f (2*h) + f (2*h/3))/(2*h)) +
      source f e (2*h) + source f o (2*h/3) := by
  simp only [source, seed, defect]
  ring

theorem count_source (t : Tree) {h : ℝ} (hh : Within t h) :
    source meanΦ t h = (t.labels.length : ℝ) := by
  induction t generalizing h with
  | empty => simp [source, seed, defect, Tree.labels]
  | node v e o he ho =>
    obtain ⟨hp,hu,hen,hod⟩ := hh
    rw [node_duality, he hen, ho hod, meanΦ_rec_full hp hu]
    simp only [Tree.labels, List.length_cons, List.length_append, Nat.cast_add, Nat.cast_one]
    field_simp
    ring

def live (h : ℝ) := if h ≤ 1 then (1:ℝ) else 0
def q (v : ℕ) : ℝ := if v%3=0 then 0 else if v%3=1 then 1 else 1/2

def front (w : ℕ → ℝ) : Tree → ℝ → ℝ
  | .empty, _ => 0
  | .node v e o, h =>
      (if 1 < 2*h then w v/h else 0) + front w e (2*h) + front w o (2*h/3)

theorem half_front (t : Tree) {h : ℝ} (hh : Within t h) :
    source live t h = front (fun _ => 1/2) t h := by
  induction t generalizing h with
  | empty => simp [source, seed, defect, front]
  | node v e o he ho =>
    obtain ⟨hp,hu,hen,hod⟩ := hh
    rw [node_duality, he hen, ho hod, front]
    have hx : 2*h/3 ≤ 1 := by linarith
    by_cases hz : 2*h ≤ 1
    · simp [live,hu,hx,hz,not_lt.mpr hz]
      ring
    · simp [live,hu,hx,hz,lt_of_not_ge hz]
      ring

/-- Two exact, separately estimable errors in the ratio comparison. -/
theorem signed_identity (t : Tree) {h : ℝ} (hh : Within t h) :
    (t.labels.length : ℝ) - cStar * front q t h =
      (source meanΦ t h - cStar * source live t h) -
        cStar * (front q t h - front (fun _ => 1/2) t h) := by
  rw [count_source t hh,half_front t hh]
  ring
end
end IntegerRoots

