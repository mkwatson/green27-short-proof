module

public import SpotProgram.Statement
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! Adding an arbitrary set preserves the no-unique-sums property in odd characteristic. -/
namespace Spot.Blueprint.Boundary
open Green27 Finset Real
open scoped Classical Pointwise
noncomputable section

variable {p : ℕ} {B : Finset (ZMod p)}

lemma thick (h₂ : ∀ u v : ZMod p, u+u = v+v → u = v) (hb : NoUniqueSums B)
    (T : Finset (ZMod p)) : NoUniqueSums (B+T) := by
  intro x hx y hy
  obtain ⟨u,hu,i,hi,rfl⟩ := mem_add.mp hx
  obtain ⟨v,hv,j,hj,rfl⟩ := mem_add.mp hy
  by_cases hh : u ≠ v ∧ i ≠ j
  · exact ⟨_,add_mem_add hu hj,_,add_mem_add hv hi,by abel,fun h =>
      h.elim (fun h => hh.2 (add_left_cancel h.1)) (fun h => hh.1 (add_right_cancel h.1))⟩
  obtain ⟨w,hw,z,hz,he,hn⟩ := hb _ hu _ hv
  by_cases h : (u+i = w+i ∧ v+j = z+j) ∨ (u+i = z+j ∧ v+j = w+i)
  · rcases h with h|h
    · exact (hn (.inl ⟨add_right_cancel h.1,add_right_cancel h.2⟩)).elim
    refine ⟨z+i,add_mem_add hz hi,w+j,add_mem_add hw hj,by
      rw [add_add_add_comm,he,add_comm w,add_add_add_comm z i w j],?_⟩
    rintro (h'|h')
    · exact hn (.inr ⟨add_right_cancel h'.1,add_right_cancel h'.2⟩)
    have hij : i ≠ j := by
      rintro rfl
      exact hn (.inl ⟨add_right_cancel h'.1,add_right_cancel h'.2⟩)
    have huv : u = v := Classical.byContradiction fun hn => hh ⟨hn,hij⟩
    have hwz : w = z := add_right_cancel (h'.1.symm.trans h.1)
    subst v z
    exact hn (.inl ⟨h₂ _ _ he,h₂ _ _ he⟩)
  exact ⟨w+i,add_mem_add hw hi,z+j,add_mem_add hz hj,by
    rw [add_add_add_comm,he,add_add_add_comm w i z j],h⟩

end
end Spot.Blueprint.Boundary
