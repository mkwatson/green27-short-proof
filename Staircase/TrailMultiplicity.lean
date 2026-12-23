import Staircase.M4Scores

open Finset

namespace Green27.M4.Trail

variable {W β : Type*} [DecidableEq β]

def multiplicity (S : Finset W) (f : W → β) : ℕ :=
  S.sup fun w => (S.filter fun z => f z = f w).card

theorem multiplicity_le_card (S : Finset W) (f : W → β) : multiplicity S f ≤ S.card := by
  exact Finset.sup_le fun _ _ => card_le_card (filter_subset _ _)

/-- PROVED. The image size times the largest fiber bounds the domain size. -/
theorem card_le_image_mul_multiplicity (S : Finset W) (f : W → β) :
    S.card ≤ (S.image f).card * multiplicity S f := by
  classical
  calc
    _ = ∑ b ∈ S.image f, (S.filter fun w => f w = b).card :=
      card_eq_sum_card_fiberwise (f := f) (fun _ hw => mem_image_of_mem f hw)
    _ ≤ ∑ _b ∈ S.image f, multiplicity S f := by
      apply sum_le_sum
      intro b hb
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
      exact Finset.le_sup (f := fun w => (S.filter fun z => f z = f w).card) hw
    _ = _ := by simp [nsmul_eq_mul]

/-- PROVED. A common bound for the individual image-size and fiber-size
products also bounds their product with the largest fiber. -/
theorem image_mul_multiplicity_le_of_fibres (S : Finset W) (f : W → β) (M : ℕ)
    (h : ∀ b, (S.image f).card * (S.filter fun w => f w = b).card ≤ M) :
    (S.image f).card * multiplicity S f ≤ M := by
  by_cases hz : (S.image f).card = 0
  · simp [hz]
  have hp : 0 < (S.image f).card := Nat.pos_of_ne_zero hz
  rw [Nat.mul_comm]
  apply (Nat.le_div_iff_mul_le hp).mp
  apply Finset.sup_le
  intro w _
  exact (Nat.le_div_iff_mul_le hp).mpr (by simpa only [Nat.mul_comm] using h (f w))

end Green27.M4.Trail
