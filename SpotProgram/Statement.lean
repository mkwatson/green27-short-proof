module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-! The statement interface. These definitions match the supplied Blueprint.
The direct set theorem, Green27.Color.prime_lower, does not import this file. -/
namespace Green27
noncomputable section

variable {G : Type*} [AddCommGroup G]

def NoUniqueSums (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧
    ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))

def minimum (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {n : ℕ | ∃ A : Finset G, A.card = n ∧ 2 ≤ n ∧ NoUniqueSums A}

def m (p : ℕ) : ℕ := minimum (ZMod p)

end
end Green27

namespace Spot.Blueprint

def Problem27 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 3 ≤ p → c * Real.log p ^ 2 ≤ (Green27.m p : ℝ)

end Spot.Blueprint
