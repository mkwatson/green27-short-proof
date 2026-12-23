module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Abel

@[expose] public section

/-! The data used by the residual-row argument. Output sums in one row
determine their partner, even though the equations allow errors. -/
namespace Green27.PairWeights.Tableaux
open Finset
open scoped Pointwise
variable {G L : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq L]

def signed (B : Finset G) : Finset G := insert 0 (B ∪ -B)

abbrev Table (L : Type*) := L → L → Bool → L

def output (v : L → G) (T : Table L) (i y : L) := v (T i y true) + v (T i y false)

structure TableBounds (I : Finset L) (v : L → G) (T : Table L) (E : Finset G) : Prop where
  equation : ∀ i ∈ I, ∀ y ∈ I.erase i, v i + v y - (v (T i y true) + v (T i y false)) ∈ E
  unique : ∀ i ∈ I, Set.InjOn (output v T i) (↑(I.erase i) : Set L)

end Green27.PairWeights.Tableaux
