import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Field.ZMod

namespace Green27.Rectangle

/-- Finite abelian groups have cyclic coordinates that distinguish any two points. -/
theorem coordinate {G : Type*} [AddCommGroup G] [Finite G] {x y : G} (h : x ≠ y) :
    ∃ q : ℕ, 1 < q ∧ ∃ f : G →+ ZMod q, f x ≠ f y := by
  classical
  obtain ⟨I, _, m, hm, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  have sep : ∃ i : I, e x i ≠ e y i := by
    by_contra! e'
    exact h (e.injective (DirectSum.ext e'))
  obtain ⟨i,hi⟩ := sep
  let proj := DirectSum.component ℤ I (fun j => ZMod (m j)) i
  exact ⟨m i,hm i,proj.toAddMonoidHom.comp e.toAddMonoidHom,hi⟩

end Green27.Rectangle
