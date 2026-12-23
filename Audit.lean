import SpotProgram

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
  Spot.Blueprint.problem27_by_paths

/- Traverse statement and proof constants, including private names, until
   reaching the external libraries. Check the module list independently. -/
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  for mod in env.header.moduleNames do
    if [`Green27, `Spot, `SpotSumset].contains mod.getRoot then
      throwError "Unexpected import {mod}"
  for root in [``Green27.Color.prime_lower, ``Spot.Blueprint.problem27_by_paths] do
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
      unless mod.getRoot == `SpotProgram do continue
      let some c := env.find? name | throwError "Missing constant {name}"
      seen := seen.insert name
      mods := mods.insert mod
      if mod == `SpotProgram.Statement then stmt := stmt.insert name
      for dep in c.getUsedConstantsAsSet do todo := dep :: todo
    logInfo m!"Root {root} uses {seen.toArray.size} local declarations from {mods.toArray.size} modules"
    for mod in mods.toArray.qsort Name.lt do logInfo m!"module {root} {mod}"
    logInfo m!"Statement dependencies of {root} = {stmt.toArray.qsort Name.lt}"
    if root == ``Green27.Color.prime_lower && !stmt.isEmpty then
      throwError "The direct lower bound depends on the problem interface"
    if root == ``Spot.Blueprint.problem27_by_paths && stmt.toArray.size != 4 then
      throwError "Expected exactly the statement and its three definitions"
    for dep in stmt do
      unless [``Green27.NoUniqueSums, ``Green27.m, ``Green27.minimum,
          ``Spot.Blueprint.Problem27].contains dep do
        throwError "Unexpected dependency on {dep}"
