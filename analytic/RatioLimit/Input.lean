import RatioLimit.PairLaw
import RatioLimit.Rates

namespace RL
noncomputable section

def pairsD {j : ℕ} (s : Fin j → ℕ) (u : ℕ) :=
  ∑ i : Fin j, if i.val < u then s i + 2 else 0

def phaseX {j : ℕ} (n r d : ℕ) (s : Fin j → ℕ) (i : Fin j) : ZMod (3^n) :=
  3^(r+2*i.val) * ((2:ZMod (3^n))⁻¹)^(d+pairsD s (i.val+1))

def TaoBound (C : ℝ) : Prop :=
  ∀ (j r d : ℕ), 0 < j → ∀ (box : Finset (Fin j → ℕ)) (a : ZMod (3^(r+2*j))),
    (3:ZMod (3^(r+2*j)))^(r+2*j-1) * a ≠ 0 →
    taoSum box (phaseX (r+2*j) r d) a ≤ taoRate C j
end
end RL
