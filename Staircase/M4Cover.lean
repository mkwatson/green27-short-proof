import Staircase.M4Slots

open Finset Real
open scoped Pointwise
namespace Green27.M4

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def signed (D : Finset G) := insert 0 (D ∪ -D)
def ball (L : ℕ) (D : Finset G) := L • signed D

lemma zero_signed (D : Finset G) : 0 ∈ signed D := mem_insert_self ..

lemma neg_signed {D : Finset G} {x : G} (hx : x ∈ signed D) : -x ∈ signed D := by
  simp only [signed, mem_insert, mem_union, mem_neg, neg_eq_zero] at *
  rcases hx with h | h | ⟨y,hy,rfl⟩
  · exact .inl h
  · exact .inr (.inr ⟨x,h,rfl⟩)
  · exact .inr (.inl (by simpa))

lemma zero_ball (L : ℕ) (D : Finset G) : 0 ∈ ball L D := by
  exact nsmul_subset_nsmul (Subset.refl _) (zero_signed D) (Nat.zero_le L) (by simp)

lemma neg_ball {L : ℕ} {D : Finset G} {x : G} (hx : x ∈ ball L D) : -x ∈ ball L D := by
  induction L generalizing x with
  | zero => simpa [ball] using hx
  | succ L ih =>
    unfold ball at *
    rw [succ_nsmul] at hx ⊢
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (ih hu) (neg_signed hv)

end Green27.M4

namespace Green27.Walk.Many
open Green27.M4
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {α : Type*} [Fintype α] [DecidableEq α] {k r n : ℕ} [NeZero k]

/-- The two sequences of slots have the same length after padding.
No independence between them is required. -/
def Rows (W : Type*) [Fintype W] (p : Law α) (v : α → G) (r k : ℕ)
    (C : ℝ) (F : Finset G) (δ : G) : Prop :=
  ∃ (P : Law W) (a b : W → Fin r → α), Spread P p a k C ∧ Spread P p b k C ∧
    ∀ w, δ - ((∑ i, v (b w i)) - ∑ i, v (a w i)) ∈ F


end
end Green27.Walk.Many
