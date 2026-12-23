import SpotProgram.Statement
import Staircase.M4Cover

namespace Green27.M4
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G]

def SamePair (x y : Bool → G) : Prop :=
  (x false = y false ∧ x true = y true) ∨ (x false = y true ∧ x true = y false)

def DistinctPairs (x : Fin 4 → Bool → G) : Prop :=
  ∀ j k, j ≠ k → ¬ SamePair (x j) (x k)

/-- Four unordered representations, allowing repeated summands. -/
def Four (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ x : Fin 4 → Bool → G,
    (∀ j t, x j t ∈ A) ∧ (∀ j, x j false + x j true = a+b) ∧ DistinctPairs x


end Green27.M4
