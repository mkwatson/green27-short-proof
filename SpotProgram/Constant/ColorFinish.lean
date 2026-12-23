module

public import SpotProgram.Constant.PrimeLower
public import SpotProgram.PrimeMinimum

@[expose] public section

open Green27 (NoUniqueSums m)

/-! Passing the prime-field lower bound to the extremal formulation. -/
open Finset Green27.Constant

theorem Spot.Blueprint.problem27_long_sums_explicit (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    Green27.Constant.Color.primeLowerConstant * (Real.log p)^2 ≤ m p := by
  obtain ⟨A,ha,hm,hu⟩ := prime_minimum p hp hp3
  rw [← ha]
  exact Green27.Constant.Color.prime_lower_explicit p hp A (card_pos.mp (by omega)) hu
/-- A uniform numerical form of Green's Problem 27. -/
theorem Spot.Blueprint.problem27_long_sums (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((1121192 : ℝ)^2)⁻¹ * (Real.log p)^2 ≤ (Green27.m p : ℝ) :=
  Spot.Blueprint.problem27_long_sums_explicit p hp hp3
