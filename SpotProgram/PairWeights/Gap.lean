module

public import SpotProgram.PairWeights.IntegerDual
public import SpotProgram.PairWeights.Alternative

@[expose] public section
namespace Green27.PairWeights.Balance.ExampleThree
def pairs : Table (Fin 3)
  | (0,0) => (1,2)
  | (1,1) => (0,2)
  | (2,2) => (0,1)
  | (0,1) | (1,0) => (2,2)
  | (0,2) | (2,0) => (1,1)
  | _ => (0,0)

def ticket : Certificate (Fin 3) :=
  ⟨0,1,3,fun e => if e = (0,0) then 1 else if e = (1,1) then -1 else 0⟩

theorem example_valid : Alternate pairs ∧ Respects pairs (fun i => (i.val : ZMod 3)) ∧
    check pairs 3 ticket = true ∧ check pairs 2 ticket = false := by
  unfold Alternate Respects
  decide

/-- The letter equations have a real solution to the balance problem
of imbalance one, with both weights smaller than one. -/
theorem thirds :
    ∀ i : Fin 3,
      (1/3:ℝ) * column pairs (0,0) i - (1/3:ℝ) * column pairs (1,1) i =
        (unitVec (0 : Fin 3) i : ℝ) - (unitVec (1 : Fin 3) i : ℝ) := by
  have h : ∀ i : Fin 3, column pairs (0,0) i - column pairs (1,1) i =
      3 * (unitVec 0 i - unitVec 1 i) := by decide
  intro i
  have e : (column pairs (0,0) i : ℝ) - (column pairs (1,1) i : ℝ) =
      3 * ((unitVec 0 i : ℝ) - (unitVec 1 i : ℝ)) := by exact_mod_cast h i
  linarith only [e]

theorem gap :
    (¬ ∃ c, Accepts pairs 2 c) ∧ (∃ h, Potential pairs 2 h) ∧
    (∃ c, Accepts pairs 3 c) := by
  have inj : Function.Injective (fun i : Fin 3 => (i.val : ZMod 3)) := by
    unfold Function.Injective
    decide
  have no : ¬ ∃ c, Accepts pairs 2 c := by
    rintro ⟨c,hc⟩
    have := hc.prime_le (by decide : Nat.Prime 3) example_valid.2.1 inj
    omega
  exact ⟨no,(potential_iff pairs 2).mpr no,ticket,(check_iff _ _ _).mp example_valid.2.2.1⟩

end Green27.PairWeights.Balance.ExampleThree
