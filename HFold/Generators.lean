import HFold.Iteration
import HFold.GroupExits

open Finset Green27 Real
open scoped Pointwise
namespace HFold
def width (h L : ℕ) := 9 + 8*h + 16*L^2

/-- Initial singleton blocks have no offset cost. -/
theorem generators {G : Type} [AddCommGroup G] [DecidableEq G] (hh : 2 ≤ h) (hL : 0 < L) (hl : LinkBound h (blockCost h) L)
    (A : Finset G) (ha : A.Nonempty) (hu : Table.Exits A h (K A.card)) :
    ∃ V : Finset G, Closed V ∧
      (V.card:ℝ) ≤ width h L * √(A.card:ℝ) ∧
      A ⊆ (2 * A.card ^ degree h L) • V := by
  obtain ⟨V,hV,hc,sub⟩ := iterate hh hL hl A ha hu id {0}
    ⟨by simp,by simp⟩ (fun _ _ => by simp)
  rw [image_id] at hc sub
  rw [union_eq_right.mpr (singleton_subset_iff.mpr hV.1)] at sub
  refine ⟨V,hV,?_,sub⟩
  have hn := card_pos.mpr ha
  have one : 1 ≤ √(A.card:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  unfold width
  push_cast
  nlinarith only [hc,K_le hn,one,mul_le_mul_of_nonneg_left one (Nat.cast_nonneg h)]

/-- Small local exits force a polynomial-length generating set of square-root size.
There is no finiteness or order assumption on the group. -/
theorem sparse_of_exits (h : ℕ) (hh : 2 ≤ h) :
    ∃ C d : ℕ, ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      A.Nonempty → Table.Exits A h (K A.card) →
      ∃ V : Finset G, Closed V ∧ (V.card:ℝ) ≤ C * √(A.card:ℝ) ∧
        A ⊆ (2 * A.card ^ d) • V := by
  have hc : 0 < blockCost h := by
    have := Nat.factorial_pos h
    unfold blockCost tableCost
    positivity
  obtain ⟨L,hL,hl⟩ := link_bound h _ hc
  exact ⟨width h L,degree h L,fun _ _ _ A ha e => generators hh hL hl A ha e⟩


end HFold
