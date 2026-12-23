import SpotProgram
import ThreeReps
import CollisionWalk
import HFold
import Staircase
import Nonabelian

#print Green27.NoUniqueSums
#print Green27.minimum
#print Green27.m
#print Spot.Blueprint.Problem27

#check Green27.pascal_bound
#check Green27.Color.profile
#check Green27.Color.prime_lower
#check Spot.Blueprint.problem27_by_paths

#print axioms Green27.pascal_bound
#print axioms Green27.Net.prepare
#print axioms Green27.select_budget
#print axioms Green27.score_net
#print axioms Green27.capped_sum
#print axioms Green27.Atlas.sources_near
#print axioms Green27.Atlas.shift_supply
#print axioms Green27.Color.supply_rows
#print axioms Green27.residual_count
#print axioms Green27.Atlas.layout
#print axioms Green27.cluster_count
#print axioms Green27.separated_net
#print axioms Green27.Net.Stable.expose
#print axioms Green27.Net.sparse
#print axioms Green27.score_pins
#print axioms Green27.Radius.contract
#print axioms Green27.Radius.packing_bound
#print axioms Green27.Color.compress
#print axioms Green27.Color.Offers.card
#print axioms Green27.Color.profile
#print axioms Green27.Color.prime_lower
#print axioms Spot.Blueprint.problem27_by_paths
#print axioms Spot.Blueprint.problem27_by_paths_explicit
#print axioms ThreeReps.staircase
#print axioms Green27.Walk.pays_of_transport
#print axioms Green27.Walk.pays_iff_one
#print axioms Green27.Walk.simultaneous
#print axioms Green27.Walk.collisionWalk
#print axioms HFold.mh_upper
#print axioms ThreeReps.staircase_prime
#print axioms ThreeReps.staircase_explicit
#print axioms Green27.Color.prime_lower_explicit
#print axioms Green27.M4.Trail.staircase_limit
#print axioms Green27.M4.Trail.four_limit
#print axioms Green27.M4.Trail.staircase_bounds
#print axioms Green27.M4.Trail.four_bounds
#print axioms Green27.Coincidence.group_staircase
#print axioms Green27.Coincidence.group_pair_lower
#print axioms Green27.Coincidence.Pattern.pair_order
#print axioms HFold.mh_lower
#print axioms HFold.mh_lower_two
#print axioms HFold.mh_prime
#print axioms HFold.capped_log
#print axioms HFold.capped_lower
#print axioms HFold.restricted_lower
#print axioms HFold.multiset_group_lower
#print axioms Green27.Walk.exact_moves
#print axioms Green27.Walk.exact_cover
#print axioms Green27.Walk.matching_dimension
#print axioms Green27.Walk.popular_linear_dimension
#print axioms Green27.Walk.popular_difference_dimension
#print axioms Green27.Walk.popular_double_dimension
#print axioms Green27.pairGrowth
#print axioms Green27.group_order
#print axioms Green27.prime_order
#print axioms Green27.green_27
#print axioms Green27.M4.four_prime
#print axioms Green27.M4.four_lower
#print axioms Green27.M4.many_lower
#print axioms Green27.M4.green_27_four
#print axioms Green27.distinctInputs_lower
#print axioms Green27.distinctInputs_order

#check @Green27.Coincidence.coincidence_bound
#check @Green27.Coincidence.uniform_two_iff
#check @Green27.Coincidence.pair_endpoint
#print axioms Green27.Color.one_trail
#print axioms Green27.Coincidence.common_upper
#print axioms Green27.Coincidence.coincidence_bound
#print axioms Green27.Coincidence.order_of_length
#print axioms Green27.Coincidence.pair_width
#print axioms Green27.Coincidence.uniform_two_iff
#print axioms Green27.Coincidence.pair_endpoint
#print axioms Green27.M4.Trail.ManyFold.component_rich

#check @Green27.Coincidence.coincidence_law
#check @Green27.Coincidence.many_lower
#check @Green27.Coincidence.triple_degree
#check @Green27.Coincidence.triple_sixteen
#check @Spot.Inverse.no_dichotomy
#check @Spot.Inverse.unions
#check @Spot.Blueprint.Joint.rank'_of_progressions

#print axioms Green27.Coincidence.coincidence_law
#print axioms Green27.Coincidence.many_lower
#print axioms Green27.Coincidence.triple_degree
#print axioms Green27.Coincidence.triple_sixteen
#print axioms Spot.Inverse.no_dichotomy
#print axioms Spot.Inverse.unions
#print axioms Spot.Blueprint.Joint.rank'_of_progressions

/- Definitional check of the entire claim, without the project vocabulary. -/
example : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), A.Nonempty →
    (∀ a ∈ A, ∀ b ∈ A, ∃ x ∈ A, ∃ y ∈ A, a + b = x + y ∧
      ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))) →
    c * Real.log p ^ 2 ≤ (A.card : ℝ) :=
  Green27.Color.prime_lower

example : ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
    c * Real.log p ^ 2 ≤ ((sInf {n : ℕ | ∃ A : Finset (ZMod p),
      A.card = n ∧ 2 ≤ n ∧ ∀ a ∈ A, ∀ b ∈ A, ∃ x ∈ A, ∃ y ∈ A, a + b = x + y ∧
      ¬ ((a = x ∧ b = y) ∨ (a = y ∧ b = x))} : ℕ) : ℝ) :=
  Spot.Blueprint.problem27

/- Traverse statement and proof constants, including private names, until
   reaching the external libraries. Check the module list independently. -/
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for mod in env.header.moduleNames do
    if [`Green27, `Spot, `SpotSumset].contains mod.getRoot then
      throwError "Unexpected import {mod}"
  for root in [``Green27.Color.prime_lower, ``Spot.Blueprint.problem27_by_paths,
      ``Green27.Coincidence.coincidence_law, ``Spot.Blueprint.problem27] do
    let mut todo := [root]
    let mut seen : NameSet := {}
    let mut mods : NameSet := {}
    let mut stmt : NameSet := {}
    repeat
      let name :: rest := todo | break
      todo := rest
      if seen.contains name then continue
      let some idx := env.getModuleIdxFor? name | throwError "Missing module for {name}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless [`SpotProgram, `Staircase, `CollisionWalk, `ThreeReps, `HFold].contains mod.getRoot do continue
      let some c := env.find? name | throwError "Missing constant {name}"
      seen := seen.insert name
      mods := mods.insert mod
      if mod == `SpotProgram.Statement then stmt := stmt.insert name
      for dep in c.getUsedConstantsAsSet do todo := dep :: todo
    logInfo m!"Root {root} uses {seen.toArray.size} local declarations from {mods.toArray.size} modules"
    if root == ``Spot.Blueprint.problem27 then
      for mod in mods.toArray do
        unless mod.getPrefix == `SpotProgram.ShortProof ||
            [`SpotProgram.Statement, `SpotProgram.PrimeMinimum].contains mod do
          throwError "Unexpected dependency of the short proof on {mod}"
      for required in [``Green27.ShortProof.pascal_half, ``Green27.ShortProof.Color.cancel,
          ``Green27.ShortProof.score_pins, ``Green27.ShortProof.Color.long_profile] do
        unless seen.contains required do throwError "{root} does not use {required}"
      logInfo "Verified the short proof uses its Pascal estimate, cancellation, exit selection and long count"
      continue
    for required in [``Green27.Coincidence.coincidence_bound, ``Green27.Coincidence.order_of_length,
        ``Green27.M4.Trail.ManyFold.component_rich, ``Green27.Coincidence.pair_width,
        ``Green27.Coincidence.common_upper, ``Green27.Color.one_trail] do
      unless seen.contains required do throwError "{root} does not use {required}"
    logInfo m!"Verified rectangle bound, order conversion, selector, pair estimate, construction and trail for {root}"
    logInfo m!"Statement dependencies of {root} = {stmt.toArray.qsort Name.lt}"
    if root == ``Green27.Color.prime_lower && !stmt.isEmpty then
      throwError "The direct lower bound depends on the problem interface"
    if root == ``Spot.Blueprint.problem27_by_paths && stmt.toArray.size != 4 then
      throwError "Expected exactly the statement and its three definitions"
    for dep in stmt do
      unless [``Green27.NoUniqueSums, ``Green27.m, ``Green27.minimum,
          ``Spot.Blueprint.Problem27].contains dep do
        throwError "Unexpected dependency on {dep}"

#print axioms Spot.Blueprint.problem27
#print axioms Spot.Blueprint.problem27_short_explicit
#print axioms Spot.Blueprint.problem27_long_sums
#print axioms Spot.Blueprint.problem27_long_sums_explicit
#print axioms Spot.Blueprint.not_rank'
#print axioms Spot.Blueprint.not_rank
#print axioms Spot.Blueprint.not_rankβ
#print axioms Spot.Chain.remaining
#print axioms Green27.score_exit_pins
#print axioms Spot.Blueprint.problem27_by_certificate

#print axioms Green27.PairWeights.Balance.potential_iff
#print axioms Green27.PairWeights.Balance.Potential.separates
#print axioms Green27.PairWeights.Balance.line_invariant
#print axioms Green27.PairWeights.Balance.ExampleThree.thirds
#print axioms Green27.PairWeights.Balance.ExampleThree.gap
#print axioms Green27.PairWeights.Balance.period
#print axioms Green27.PairWeights.Balance.no_potential
#print axioms Green27.PairWeights.Balance.complete
#print axioms Green27.PairWeights.Balance.Accepts.bit_size
#print axioms Green27.PairWeights.Balance.polynomial_certificate
#print axioms Green27.PairWeights.Balance.has_verified_table
#print axioms Green27.PairWeights.Balance.verify_sound
#print axioms Green27.PairWeights.Balance.certificate_lower
#print axioms Green27.PairWeights.Balance.small_lift
#print axioms Green27.PairWeights.Balance.weights_iff
#print axioms Green27.PairWeights.Dual.countermodel_iff
#print axioms Green27.PairWeights.Dual.elementary_complete
#print axioms Green27.PairWeights.Dual.real_forced
#print axioms Green27.PairWeights.Dual.all_letters
#print axioms Green27.PairWeights.Dual.minimal_iff_loss
#print axioms Green27.PairWeights.Dual.complete_iff_relative
#print axioms Green27.PairWeights.Dual.complete_iff_growth
#print axioms Green27.PairWeights.Dual.prime_regular
#print axioms Green27.PairWeights.Dual.prime_iff_endpoint
#print axioms Green27.PairWeights.Color.amplify
#print axioms Green27.PairWeights.Color.quarter
#print axioms Green27.PairWeights.Color.save
#print axioms Green27.PairWeights.Color.one_list
#print axioms Green27.PairWeights.Color.endpoint
#print axioms Green27.PairWeights.pascal_period
#print axioms Green27.ShortProof.Color.prime_lower_explicit
#print axioms Green27.ShortProof.Color.long_profile
#print axioms Green27.Constant.Color.group_lower_explicit

#print axioms Green27.Product.reversed_nus
#print axioms Green27.Product.symmetrize
#print axioms Green27.Product.swap_iff
#print axioms Green27.Product.zero_supports
#print axioms Green27.Product.zero_swap
#print axioms Green27.Product.unit_unique
#print axioms Green27.Product.one_exception
#print axioms Green27.Product.unit_swap
#print axioms Green27.Product.two_states
#print axioms Green27.Product.ratio_walk
#print axioms Green27.Product.avoid_endpoints
#print axioms Green27.Product.solvable_unique
#print axioms Green27.Product.solvable_ordered
#print axioms Green27.Product.odd_reversed
#print axioms Green27.Product.reversed_growth
#print axioms Green27.Product.ordered_law
#print axioms Green27.Product.nilpotent_corner
#print axioms Green27.Weighted.Color.mass_cover_profile
#print axioms Green27.Product.mass_of_corner
#print axioms Green27.Product.weighted_order
#print axioms Green27.Product.nilpotent_order
#print axioms Green27.Product.nilpotent_lower
#print axioms Green27.Product.nilpotent_pair_law
#print axioms Green27.Product.nus_iff
#print axioms Green27.Product.to_abelian
#print axioms Green27.Product.from_abelian
#print axioms Green27.Product.quota_upper
#print axioms Green27.Product.model_lower
#print axioms Green27.Product.central_fibre
#print axioms Green27.Product.nilpotent_quota_order
#print axioms Green27.Product.few_cosets_lower
#print axioms Green27.Product.two_translates
#print axioms Green27.Product.mixed_law
#print axioms Green27.Product.Limits.one_point
#print axioms Green27.Product.Limits.compact_space
#print axioms Green27.Product.Limits.continuous_read
#print axioms Green27.Product.Limits.simultaneous_limit
#print axioms Green27.Product.Limits.quota_read
#print axioms Green27.Coincidence.blocks_factorial
