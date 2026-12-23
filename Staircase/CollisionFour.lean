import Staircase.M4Pairs

namespace Green27.M4
def AtLeast {G : Type*} [AddCommGroup G] (k : ℕ) (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ x : Fin k → Bool → G,
    (∀ j t, x j t ∈ A) ∧ (∀ j, x j false + x j true = a+b) ∧
    ∀ j l, j ≠ l → ¬ SamePair (x j) (x l)


end Green27.M4
