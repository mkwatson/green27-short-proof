import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.ZMod.Basic

namespace Green27

/-- A prime factor of the group order supplies an embedded prime cyclic group. -/
theorem prime_embedding (G : Type*) [AddCommGroup G] [Finite G] (p : ℕ)
    (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ f : ZMod p →+ G, Function.Injective f := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg⟩ := exists_prime_addOrderOf_dvd_card' p hd
  let S := AddSubgroup.zmultiples g
  have count : p = Nat.card S := hg.symm.trans (Nat.card_zmultiples g).symm
  let equivalence : ZMod p ≃+ S :=
    (ZMod.ringEquivCongr count).toAddEquiv.trans (zmodAddCyclicAddEquiv (G := S) inferInstance)
  refine ⟨S.subtype.comp equivalence.toAddMonoidHom, ?_⟩
  intro x y e
  exact equivalence.injective (Subtype.ext e)

end Green27
