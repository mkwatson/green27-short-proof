module

public import SpotProgram.PrimeLower
public import SpotProgram.Statement

@[expose] public section

/-! Passing the prime-field lower bound to the extremal formulation. -/
open Finset Green27

/-- The prime minimum exists already by using the whole group. This keeps
the lower-bound proof independent of the upper-bound construction. -/
theorem prime_minimum (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ A : Finset (ZMod p), A.card = m p ∧ 2 ≤ m p ∧ NoUniqueSums A := by
  have : Fact p.Prime := ⟨hp⟩
  have hc : (univ : Finset (ZMod p)).card = p := by rw [card_univ,ZMod.card]
  apply Nat.sInf_mem (s := {n : ℕ | ∃ B : Finset (ZMod p), B.card = n ∧ 2 ≤ n ∧ NoUniqueSums B})
  refine ⟨p,univ,hc,by omega,?_⟩
  intro a _ b _
  have hn : (univ \ {a,b} : Finset (ZMod p)).Nonempty := by
    have h := card_le_two (a:=a) (b:=b)
    apply card_pos.mp
    rw [card_sdiff_of_subset (subset_univ _)]
    omega
  obtain ⟨c,hh⟩ := hn
  have h : c ≠ a ∧ c ≠ b := by simpa using (mem_sdiff.mp hh).2
  exact ⟨c,mem_univ _,a+b-c,mem_univ _,by abel,
    fun e => e.elim (fun he => h.1 he.1.symm) (fun he => h.2 he.2.symm)⟩

theorem Spot.Blueprint.problem27_by_paths_explicit (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    Green27.Color.primeLowerConstant * (Real.log p)^2 ≤ m p := by
  obtain ⟨A,ha,hm,hu⟩ := prime_minimum p hp hp3
  rw [← ha]
  exact Green27.Color.prime_lower_explicit p hp A (card_pos.mp (by omega)) hu

theorem Spot.Blueprint.problem27_by_paths : Spot.Blueprint.Problem27 :=
  ⟨Green27.Color.primeLowerConstant, Green27.Color.primeLowerConstant_pos,
    Spot.Blueprint.problem27_by_paths_explicit⟩
