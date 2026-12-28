import RatioLimit.Mass

namespace RL
open scoped Classical
noncomputable section

/-- Only legal words require a label. Downward closure is in the direction
    of removing the newest gap, i.e. taking the tail of the reversed word. -/
structure LegalLabels (legal : List ℕ → Prop) (label : List ℕ → ℕ) : Prop where
  root : legal []
  tail : ∀ e w, legal (e::w) → legal w
  step : ∀ e w, legal w → (legal (e::w) ↔ Front.admissible (label w) (e+1))
  child : ∀ e w, legal (e::w) → label (e::w)%3 = Front.child (label w) (e+1)%3

def treeObs (legal : List ℕ → Prop) (f : List ℕ → ℝ) (w : List ℕ) :=
  if legal w then (3:ℝ)^w.length * f w else 0

end
end RL
