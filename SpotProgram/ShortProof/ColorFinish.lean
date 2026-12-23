module

public import SpotProgram.ShortProof.Peak
public import SpotProgram.PrimeMinimum

@[expose] public section

open Green27 (NoUniqueSums m)

/-! Passing the prime-field lower bound to the extremal formulation. -/
open Finset Green27.ShortProof

theorem Spot.Blueprint.problem27_short_explicit (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    Green27.ShortProof.Color.primeLowerConstant * (Real.log p)^2 ≤ m p := by
  obtain ⟨A,ha,hm,hu⟩ := prime_minimum p hp hp3
  rw [← ha]
  exact Green27.ShortProof.Color.prime_lower_explicit p hp A (card_pos.mp (by omega)) hu

theorem Spot.Blueprint.problem27 : Spot.Blueprint.Problem27 :=
  ⟨Green27.ShortProof.Color.primeLowerConstant, Green27.ShortProof.Color.primeLowerConstant_pos,
    Spot.Blueprint.problem27_short_explicit⟩
