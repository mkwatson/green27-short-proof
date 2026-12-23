import SpotProgram.Statement
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Perm

namespace Green27.M4

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 1000000 in
/-- Section 4.2. By swapping the labels on each side, the chosen slots
are in the first label. Their counts are a on the tested side, b opposite.
The test adds c slots in the first label and d in the other label.
When b > 0, inadmissibility requires that both labels are now hit. -/
theorem residual_exponent :
    ∀ a b c d : Fin 3,
    (a.val + b.val = 1 ∨ (0 < a.val ∧ 0 < b.val)) →
    a.val + c.val ≤ 2 → 0 < c.val + d.val →
    (b.val = 0 ∨ (0 < a.val + c.val ∧ 0 < d.val)) →
    (if a.val + c.val = 2 then 1 else 0) + (if d.val = 2 then 1 else 0) +
      (if b.val = 0 then 0 else 2 + 2*b.val) ≤
      2*(a.val + b.val - 1) + 2*(c.val + d.val) := by
  decide

/-- A pairing is represented by its fixed-point-free involution.
The partner of position zero determines the other pair as well. -/
theorem partner_unique (f g : Fin 4 → Fin 4)
    (hf : ∀ i, f (f i) = i) (hg : ∀ i, g (g i) = i)
    (nf : ∀ i, f i ≠ i) (ng : ∀ i, g i ≠ i)
    (h : f 0 = g 0) : f = g := by
  funext i
  by_cases hi : i = 0
  · exact hi ▸ h
  by_cases hj : i = f 0
  · rw [hj, hf, h, hg]
  have hfi : f i ≠ 0 := fun e => hj ((hf i).symm.trans (congrArg f e))
  have hgi : g i ≠ 0 := fun e => hj (((hg i).symm.trans (congrArg g e)).trans h.symm)
  have hfi' : f i ≠ f 0 := fun e => hi (Function.Involutive.injective hf e)
  have hgi' : g i ≠ f 0 := fun e => hi (Function.Involutive.injective hg (e.trans h))
  have := nf i
  have := ng i
  have := nf 0
  omega

theorem pairing_collision (p : Fin 4 → Fin 4 → Fin 4)
    (hp : ∀ j i, p j (p j i) = i) (hn : ∀ j i, p j i ≠ i) :
    ∃ j k, j ≠ k ∧ p j = p k := by
  by_contra! h
  have hinj : Function.Injective (fun j => p j 0) := by
    intro j k e
    by_contra ne
    exact h j k ne (partner_unique _ _ (hp j) (hp k) (hn j) (hn k) e)
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hinj 0
  exact hn j 0 hj

end Green27.M4
