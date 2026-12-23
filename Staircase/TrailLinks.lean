import Staircase.TrailCover
import Staircase.TrailIteration
import Staircase.M4Scores
import Staircase.M4Small

open Finset Green27.Walk

namespace Green27.M4

variable {W α : Type*} [Fintype W] [Nonempty W] [Fintype α] [DecidableEq α]
  [Nonempty α] {r k : ℕ} {C : ℝ}

lemma flat_spread_of_counts (x : W → Fin r → α)
    (hcount : ∀ (s : Finset (Fin r)) b,
      ((univ.filter (agree x s b)).card : ℝ) * (Fintype.card α : ℝ)^s.card ≤
        C * (k : ℝ)^s.card * Fintype.card W) :
    Many.Spread (flat W) (flat α) x k C := by
  have h := slots_of_counts (flat α) x univ (k := k) (C := C) (by
    intro s _ b
    simp only [mass, flat, prod_const, inv_pow]
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    simpa [mul_comm, mul_left_comm, mul_assoc] using hcount s b)
  exact fun s => h s (subset_univ _)

end Green27.M4

namespace Green27.M4.Trail
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- The integer scale used by the prescription tests for a link. -/
def linkScale (R : Finset G) (α : ℝ) : ℕ := ⌈(R.card : ℝ)^α⌉₊

def linkCost (r : ℕ) : ℝ := 2 * (r : ℝ) * (1000 * (4*(r : ℝ)+6) * (2 : ℝ)^r)

/-- The finite table data carried by each counterexample. -/
structure GroupTable (k : ℕ) where
  G : Type
  [group : AddCommGroup G]
  [dec : DecidableEq G]
  n : ℕ
  size : 4 ≤ n
  R : Finset G
  E : Finset G
  labels_pos : 0 < R.card
  labels_le : R.card ≤ n
  offsets_zero : 0 ∈ E
  offsets_le : E.card ≤ n
  classes : Classes k R E (n^4)

attribute [instance] GroupTable.group GroupTable.dec

end
end Green27.M4.Trail
