import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Sym.Sym2
import Mathlib.Tactic
import SpotProgram.SumCounts

namespace Green27

open Filter

/-- The filter of primes tending to infinity. -/
def primesAtTop : Filter ℕ := atTop ⊓ Filter.principal {p : ℕ | p.Prime}

end Green27
