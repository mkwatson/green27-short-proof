module

public import SpotProgram.PairWeights.GrowthDual

@[expose] public section

open Green27 (NoUniqueSums m)

namespace Green27.PairWeights.Dual
open Finset
open scoped Pointwise

/-- No regularity proviso is needed in a prime field. -/
theorem prime_regular {p : ℕ} (hp : p.Prime) (A : Finset (ZMod p)) (s : ℕ) :
    Regular A (s • A).card := by
  have : Fact p.Prime := ⟨hp⟩
  intro q pos lt x _ y _ e
  have bound : (s • A).card ≤ p := (card_le_univ _).trans_eq (ZMod.card _)
  have nz : (q : ZMod p) ≠ 0 := fun h => (lt.trans_le bound).not_ge
    (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ _).mp h))
  rw [nsmul_eq_mul,nsmul_eq_mul] at e
  exact mul_left_cancel₀ nz e

/-- The ordinary endpoint estimate for the prime-field branch. -/
def PrimeEndpoint (L : ℕ) :=
  ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), A.Nonempty → NoUniqueSums A →
    Escapes A (K A.card) → (K A.card • A).card ≤ cap L A.card

def PrimeBound (B : ℕ) :=
  ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p), A.Nonempty → NoUniqueSums A →
    p ≤ cap B A.card

theorem prime_growth_of_complete {B : ℕ} (h : Complete.{0} (cap B)) :
    PrimeEndpoint B := fun _ hp A hn ha he =>
  to_growth h _ A hn ha he _ le_rfl (prime_regular hp _ _)

/-- The exact power conversion needed by the Pascal step. -/
theorem prime_bound_of_endpoint {L : ℕ} (hl : 8 ≤ L) (h : PrimeEndpoint L) :
    PrimeBound (L^(L+1)) := by
  intro p hp A hn ha
  have : Fact p.Prime := ⟨hp⟩
  have goal : Period A (cap (L^(L+1)) A.card) :=
    split hl hn ha (fun he _ => h p hp A hn ha he)
  obtain ⟨x,_,y,_,ne,q,pos,le,eq⟩ := goal
  rw [nsmul_eq_mul] at eq
  exact (Nat.le_of_dvd pos ((ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr ne)))).trans le

theorem prime_iff_endpoint :
    (∃ B : ℕ, 8 ≤ B ∧ PrimeBound B) ↔ (∃ L : ℕ, 8 ≤ L ∧ PrimeEndpoint L) := by
  constructor
  · rintro ⟨B,hB,h⟩
    refine ⟨B,hB,?_⟩
    intro p hp A hn ha _
    have : Fact p.Prime := ⟨hp⟩
    exact (card_le_univ _).trans ((ZMod.card _).le.trans (h p hp A hn ha))
  · rintro ⟨L,hL,h⟩
    exact ⟨L^(L+1),hL.trans (Nat.le_self_pow (by omega) _),prime_bound_of_endpoint hL h⟩

end Green27.PairWeights.Dual
