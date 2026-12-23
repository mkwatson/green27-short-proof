module

public import SpotProgram.ShortDerivations
public import Mathlib

@[expose] public section

open Finset
open scoped Pointwise

namespace Spot.Blueprint
open Spot

def RANK' : Prop :=
  ∃ C : ℝ, ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ A : Finset (ZMod p), 2 ≤ A.card →
    Green27.NoUniqueSums A → ∃ S ⊆ A, ¬ Rectifiable S ∧ (S.card : ℝ) ≤ C * √(A.card : ℝ)

end Spot.Blueprint
