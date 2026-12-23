import Staircase.Support
import HFold.General

open Finset
namespace HFold

/-- Put a competing multiset back in input order if its block multiset agrees. -/
theorem reorder {α β : Type*} (b : α → β) {h : ℕ} (i : Fin h → β) (t : Multiset α)
    (he : t.map b = ↑(List.ofFn i)) :
    ∃ y : Fin h → α, (∀ j, b (y j) = i j) ∧ t = ↑(List.ofFn y) := by
  classical
  induction h generalizing t with
  | zero =>
    refine ⟨Fin.elim0,fun j => Fin.elim0 j,?_⟩
    simpa using he
  | succ n ih =>
    rw [List.ofFn_succ, ← Multiset.cons_coe] at he
    obtain ⟨a,ha,hb,hr⟩ := (Multiset.map_eq_cons ..).mpr he
    obtain ⟨y,hy,ht⟩ := ih _ _ hr
    refine ⟨Fin.cons a y, ?_, ?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hb
      | succ j => simpa using hy j
    · rw [List.ofFn_succ,← Multiset.cons_coe]
      simpa [← ht] using (Multiset.cons_erase ha).symm

variable {p h : ℕ} [Fact p.Prime] {ι : Type*}


end HFold
