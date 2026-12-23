module

public import SpotProgram.InverseFrame

@[expose] public section
open Finset Green27
open scoped Pointwise Classical
noncomputable section
namespace Spot.Inverse.Frame

variable {p N L : ℕ} {B C G : Finset (ZMod p)}

lemma lift (hz : 0 ∈ G) (h : B ⊆ G+C) (d : ZMod p) (I : Finset (ZMod p)) (N : ℕ) :
    laid B d I N ⊆ G + laid C d I N := by
  let t := ((N-1:ℕ) : ZMod p)*d
  have hs : B+step t ⊆ G+(C+step t) := by
    rw [← add_assoc]
    exact add_subset_add h (Subset.refl _)
  unfold laid
  rw [← add_assoc G]
  apply add_subset_add _ (Subset.refl _)
  refine union_subset (hs.trans (add_subset_add (Subset.refl _) subset_union_left)) ?_
  intro x hx
  exact mem_add.mpr ⟨0,hz,x,mem_union_right _ hx,zero_add x⟩

lemma layout (hz : 0 ∈ G) (I : Finset (Fin N)) (L : ℕ) :
    made G I L ⊆ G + made {0} I L := by
  unfold made
  apply lift hz
  apply lift hz
  intro x hx; exact mem_add.mpr ⟨x,hx,0,mem_singleton_self _,add_zero _⟩

lemma layout_size (I : Finset (Fin N)) (L : ℕ) :
    (made ({0} : Finset (ZMod p)) I L).card ≤ 16 + 8*N + 2*(I.card*L) := by
  unfold made
  have h := laid_size ({0} : Finset (ZMod p)) 1 {0} N
  rw [card_singleton] at h
  exact (laid_size _ _ _ _).trans ((Nat.add_le_add (Nat.mul_le_mul_left _ h)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L card_image_le))).trans_eq (by ring))

end Spot.Inverse.Frame
end
