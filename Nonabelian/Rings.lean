module

public import Nonabelian.OneException
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

@[expose] public section

/-! Necessary support conditions for the ring problems. -/
open Finset MonoidAlgebra Finsupp
open scoped Pointwise
namespace Green27.Product
variable {G R : Type*} [Group G] [Semiring R] [NoZeroDivisors R]
  {f g : MonoidAlgebra R G}

/-- The actual supports repeat, with no exceptional products. -/
theorem zero_supports (e : f*g = 0) :
    Repeats f.coeff.support g.coeff.support := by
  intro a ha b hb
  by_contra! bad
  have u : UniqueMul f.coeff.support g.coeff.support a b := by
    intro c d hc hd eq
    have ac := bad _ hc _ hd eq.symm
    subst c
    exact ⟨rfl,mul_left_cancel eq⟩
  have p := coeff_mul_mul_of_uniqueMul u
  rw [e] at p
  exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb) p.symm

/-- The reversed support product itself is a swap-free witness. -/
theorem zero_swap [IsMulTorsionFree G] [DecidableEq G] (hf : f ≠ 0) (hg : g ≠ 0) (e : f*g = 0) :
    let D := g.coeff.support * f.coeff.support
    D.Nonempty ∧ NUS D ∧ D.card ≤ g.coeff.support.card * f.coeff.support.card := by
  have nf : f.coeff.support.Nonempty := by rwa [support_nonempty_iff, Ne, coeff_eq_zero]
  have ng : g.coeff.support.Nonempty := by rwa [support_nonempty_iff, Ne, coeff_eq_zero]
  exact ⟨ng.mul nf,reversed_nus (zero_supports e)
    (fun _ _ _ _ eq => inv_mul_eq_one.mp (sq_eq_one.mp eq)),card_mul_le⟩

/-- A one-sided inverse may have a unique term only over the identity. -/
theorem unit_unique {a b : G} (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
    (e : f*g = 1) (uniq : UniqueMul f.coeff.support g.coeff.support a b) : a*b = 1 := by
  classical
  by_contra neq
  have p := coeff_mul_mul_of_uniqueMul uniq
  rw [e] at p
  have z : (1 : MonoidAlgebra R G).coeff (a*b) = 0 := by
    simp [one_def,neq]
  exact mul_ne_zero (mem_support_iff.mp ha) (mem_support_iff.mp hb) (p.symm.trans z)

/-- A one-sided inverse gives a swap-free witness of controlled size,
possibly outside the original supports. -/
theorem unit_swap [IsMulTorsionFree G] (e : f*g = 1)
    (size : 1 < f.coeff.support.card*g.coeff.support.card) :
    ∃ D : Finset G, D.Nonempty ∧ NUS D ∧
      D.card ≤ (f.coeff.support.card*g.coeff.support.card)^2 := by
  classical
  obtain ⟨E,F,ne,nf,h,le,lf⟩ := one_exception size
    (fun _ ha _ hb => unit_unique ha hb e)
  obtain ⟨D,nd,hd,bd⟩ := symmetrize ne nf h
  exact ⟨D,nd,hd,bd.trans ((Nat.mul_le_mul lf le).trans_eq (sq _).symm)⟩

end Green27.Product
