import Staircase.Pattern

open Finset
open scoped Pointwise
namespace Green27.Coincidence

def Uniform {G : Type} [AddCommGroup G] [DecidableEq G] (A : Finset G) (h k : ℕ) : Prop :=
  ∀ t ∈ h • A, ∃ W : Finset (Multiset G), k ≤ W.card ∧
    ∀ v ∈ W, v.card = h ∧ (∀ x ∈ v, x ∈ A) ∧ v.sum = t


lemma blocks_pair (d : ℕ) (hd : 0 < d) :
    2 * blocks d 2 = Nat.centralBinom d := by
  obtain _|n := d
  · omega
  rw [Nat.centralBinom_eq_two_mul_choose,two_mul (n+1),← add_assoc,
    Nat.choose_succ_succ' (n+1+n) n,Nat.choose_symm_add,← two_mul]
  simp [blocks,show (n+1)*2-1 = n+1+n by omega]

lemma height_quota (k : ℕ) : k ≤ blocks (ThreeReps.height k) 2 := by
  have e := blocks_pair (ThreeReps.height k) (ThreeReps.height_spec k).1
  have := (ThreeReps.height_spec k).2
  omega

theorem Profile.uniform {G : Type} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {d H R h k : ℕ} (p : Profile d H R A)
    (hh : 2 ≤ h) (hi : h ≤ H) (hk : k ≤ blocks d h) : Uniform A h k := by
  intro t ht
  refine ⟨(strict A h t).image Finset.val,?_,?_⟩
  · rw [card_image_of_injective _ Finset.val_injective]
    exact hk.trans (p.all h hh hi t ht)
  intro u hu
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hu
  obtain ⟨⟨sub,cs⟩,eq⟩ := mem_strict.mp hs
  exact ⟨cs,fun _ hx => sub hx,s.sum_val.trans eq⟩

end Green27.Coincidence
