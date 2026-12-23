module

public import SpotProgram.PairWeights.Certificate
public import SpotProgram.PrimeMinimum
public import SpotProgram.PairWeights.PrimeGrowth
public import SpotProgram.PairWeights.Gap

@[expose] public section

open Finset Green27 Green27.PairWeights

/-- The minimum theorem via the modulus-independent signed pair certificate. -/
theorem Spot.Blueprint.problem27_by_certificate : Spot.Blueprint.Problem27 := by
  refine ⟨Balance.coefficient Balance.base, Balance.coefficient_pos Balance.base_gt_one, ?_⟩
  intro p hp hp3
  obtain ⟨A,ha,hm,hu⟩ := prime_minimum p hp hp3
  rw [← ha]
  exact Balance.certificate_lower hp (card_pos.mp (by omega)) hu
