module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Green27.PairWeights

open Finset

/-- PROVED. Doubling the cap increases the sum only at entries above the old cap.
Every capped sum is over the same set, `U J`. -/
public theorem capped_sum {L : Type*} [DecidableEq L] {J H : ℕ} {D m : ℝ}
    (hJ : J < H) (hd : 0 < D) (hp : 0 ≤ m) (f : L → ℝ) (U : ℕ → Finset L)
    (hs : ∀ j ∈ Ico J H, ((U j).card : ℝ) * (D*((2 : ℝ)^j)^2) ≤ m)
    (hf : ∀ j ∈ Ico J H, ∀ u, D*(2 : ℝ)^j < f u → u ∈ U j) :
    (∑ u ∈ U J, min (f u) (D*(2 : ℝ)^H)) ≤ 3*m / (2 : ℝ)^J := by
  let P (j : ℕ) := ∑ u ∈ U J, min (f u) (D*(2 : ℝ)^j)
  have cost (j : ℕ) (hj : j ∈ Ico J H) : ((U j).card : ℝ) * (D*(2 : ℝ)^j) ≤ m / (2 : ℝ)^j := by
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ)^j)).mpr
    calc
      ((U j).card : ℝ) * (D*(2 : ℝ)^j) * (2 : ℝ)^j =
        ((U j).card : ℝ) * (D*((2 : ℝ)^j)^2) := by ring
      _ ≤ m := hs j hj
  have base : P J ≤ m / (2 : ℝ)^J := by
    calc
      P J ≤ ∑ _u ∈ U J, D*(2 : ℝ)^J := sum_le_sum (fun _ _ => min_le_right _ _)
      _ = ((U J).card : ℝ) * (D*(2 : ℝ)^J) := by simp [nsmul_eq_mul]
      _ ≤ m / (2 : ℝ)^J := cost J (mem_Ico.mpr ⟨le_rfl, hJ⟩)
  have step (j : ℕ) (hj : j ∈ Ico J H) : P (j+1) ≤ P j + m / (2 : ℝ)^j := by
    let q := D*(2 : ℝ)^j
    have hq : 0 ≤ q := mul_nonneg hd.le (by positivity)
    have hcap : D*(2 : ℝ)^(j+1) = q + q := by
      rw [pow_succ]
      dsimp [q]
      ring
    have point (u : L) :
        min (f u) (D*(2 : ℝ)^(j+1)) ≤ min (f u) q + (if u ∈ U j then q else 0) := by
      rw [hcap]
      by_cases hu : u ∈ U j
      · rw [show (if u ∈ U j then q else 0) = q by simp [hu]]
        by_cases hle : f u ≤ q
        · rw [min_eq_left hle, min_eq_left (hle.trans (le_add_of_nonneg_right hq))]
          exact le_add_of_nonneg_right hq
        · rw [min_eq_right (le_of_not_ge hle)]
          exact min_le_right _ _
      · have hle : f u ≤ q := le_of_not_gt fun h => hu (hf j hj u h)
        have hcap' := hle.trans (le_add_of_nonneg_right hq)
        simp [hu, min_eq_left hle, min_eq_left hcap']
    have marks : (∑ u ∈ U J, if u ∈ U j then q else 0) ≤ ((U j).card : ℝ)*q := by
      rw [← sum_filter]
      simp only [sum_const, nsmul_eq_mul]
      have hsub : ((U J).filter (fun u => u ∈ U j)) ⊆ U j := fun _ h => (mem_filter.mp h).2
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) hq
    calc
      P (j+1) ≤ ∑ u ∈ U J, (min (f u) q + (if u ∈ U j then q else 0)) :=
        sum_le_sum (fun u _ => point u)
      _ = P j + ∑ u ∈ U J, (if u ∈ U j then q else 0) := by rw [sum_add_distrib]
      _ ≤ P j + ((U j).card : ℝ)*q := add_le_add le_rfl marks
      _ ≤ P j + m / (2 : ℝ)^j := add_le_add le_rfl (cost j hj)
  have telescope (j : ℕ) (hJj : J ≤ j) :
      j ≤ H → P j + 2*m / (2 : ℝ)^j ≤ 3*m / (2 : ℝ)^J := by
    induction j, hJj using Nat.le_induction with
    | base =>
        intro _
        simp only [mul_div_assoc]
        linarith only [base]
    | succ j hJj ih =>
        intro hjH
        have hj : j < H := hjH
        have prev := ih hj.le
        have inc := step j (mem_Ico.mpr ⟨hJj, hj⟩)
        have half : 2*m / (2 : ℝ)^(j+1) = m / (2 : ℝ)^j := by
          rw [pow_succ, div_mul_eq_div_div_swap]
          ring
        rw [half]
        simp only [mul_div_assoc] at prev ⊢
        linarith only [prev, inc]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 2*m / (2 : ℝ)^H)).trans
    (telescope H hJ.le le_rfl)

end Green27.PairWeights
