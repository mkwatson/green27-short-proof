import Staircase.Chart
import Staircase.Quota

/-! A pattern on n named letters can inspect the entire equality table
of fixed-length words with a zero symbol. The width may depend on n. -/
open Finset Real
open scoped Pointwise
namespace Green27.Coincidence

abbrev Word (n b : ℕ) := Fin b → Option (Fin n)

structure Pattern where
  width : ℕ → ℕ
  pos : ∀ n, 0 < width n
  test : ∀ n, (Word n (width n) → Word n (width n) → Prop) → Prop

variable {G : Type} [AddCommGroup G] {n b : ℕ}

/-- A blank of value zero allows comparison of unequal lengths. -/
def letters (a : Fin n → G) : Option (Fin n) → G
  | none => 0
  | some i => a i

namespace Pattern

def Fits (p : Pattern) [DecidableEq G] (A : Finset G) : Prop :=
  A.Nonempty ∧ ∃ (n : ℕ) (a : Fin n → G), Function.Injective a ∧ univ.image a = A ∧
    p.test n (diagram (p.width n) (letters a))

def sizes (p : Pattern) (G : Type) [AddCommGroup G] [DecidableEq G] : Set ℕ :=
  {n | ∃ A : Finset G, p.Fits A ∧ A.card = n}

noncomputable def least (p : Pattern) (G : Type) [AddCommGroup G] [DecidableEq G] : ℕ :=
  sInf (p.sizes G)

def Integral (p : Pattern) : Prop := (p.sizes ℤ).Nonempty

variable {p : Pattern} [DecidableEq G]

theorem attain (he : (p.sizes G).Nonempty) :
    ∃ A : Finset G, p.Fits A ∧ A.card = p.least G :=
  Nat.sInf_mem he

theorem le_size {A : Finset G} (ha : p.Fits A) : p.least G ≤ A.card :=
  Nat.sInf_le (s := p.sizes G) ⟨A,ha,rfl⟩


def Accepts (p : Pattern) (d H R : ℕ) : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (A : Finset G),
    Profile d H R A → p.Fits A

end Pattern
end Green27.Coincidence
