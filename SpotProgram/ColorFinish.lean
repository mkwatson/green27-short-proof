import SpotProgram.PrimeLower
import SpotProgram.PrimeMinimum

/-! Passing the prime-field lower bound to the extremal formulation. -/
open Finset Green27

theorem Spot.Blueprint.problem27_by_paths_explicit (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    Green27.Color.primeLowerConstant * (Real.log p)^2 ≤ m p := by
  obtain ⟨A,ha,hm,hu⟩ := prime_minimum p hp hp3
  rw [← ha]
  exact Green27.Color.prime_lower_explicit p hp A (card_pos.mp (by omega)) hu

theorem Spot.Blueprint.problem27_by_paths : Spot.Blueprint.Problem27 :=
  ⟨Green27.Color.primeLowerConstant, Green27.Color.primeLowerConstant_pos,
    Spot.Blueprint.problem27_by_paths_explicit⟩
