module

public import SpotProgram.Statement
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-!
# Counting the possible traces of an external sumset

Reducing representatives modulo the size of a short grid leaves only
one carry bit. This avoids paying p choices per external generator.
-/
namespace Spot.Inverse.Frame
open Finset
open scoped Pointwise Classical
noncomputable section
variable {p Q h s N L r T : ℕ}

lemma record {α β : Type*} [DecidableEq β] [Inhabited β] (B : Finset α) (f : α → β)
    (hb : B.card ≤ h) : ∃ g : Fin h → β, ∀ b ∈ B, f b ∈ univ.image g := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥B ≤ Fintype.card (Fin h) by simpa)
  let g := Function.extend e (fun x => f x.val) (fun _ => default)
  exact ⟨g,fun b hb => mem_image.mpr ⟨e ⟨b,hb⟩,mem_univ _,e.injective.extend_apply _ _ _⟩⟩

def trace (p : ℕ) (g : Fin h → ZMod Q) :=
  let B := univ.image g
  (B+B) + ({0,-(p:ZMod Q)} : Finset (ZMod Q))

lemma trace_size (p : ℕ) (g : Fin h → ZMod Q) : (trace p g).card ≤ h^2*2 := by
  have hh : (univ.image g).card ≤ h := card_image_le.trans (by simp)
  rw [sq]
  exact card_add_le.trans (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul hh hh)) card_le_two)

lemma compress [NeZero p] {B : Finset (ZMod p)} (hb : B.card ≤ h) (Q : ℕ) :
    ∃ g : Fin h → ZMod Q, ∀ x : ℕ, x < p → (x:ZMod p) ∈ B+B → (x:ZMod Q) ∈ trace p g := by
  obtain ⟨g,hg⟩ := record B (fun b => (b.val : ZMod Q)) hb
  refine ⟨g,?_⟩
  intro x hx hm
  obtain ⟨u,hu,v,hv,e⟩ := mem_add.mp hm
  have he := congrArg ZMod.val e
  rw [ZMod.val_add,ZMod.val_natCast_of_lt hx] at he
  have hz := add_mem_add (hg u hu) (hg v hv)
  rcases lt_or_ge (u.val+v.val) p with h|h
  · rw [Nat.mod_eq_of_lt h] at he
    rw [← he,Nat.cast_add]
    simpa only [add_zero,trace] using add_mem_add hz (show (0:ZMod Q) ∈ ({0,-(p:ZMod Q)} : Finset _) by simp)
  rw [Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (by have := ZMod.val_lt u; have := ZMod.val_lt v; omega : u.val+v.val-p < p)] at he
  rw [← he,Nat.cast_sub h,Nat.cast_add,sub_eq_add_neg]
  exact add_mem_add hz (by simp)

lemma avoid {α : Type*} [Fintype α] (D : α → Finset (Fin N)) (hn : 0 < N)
    (hc : ∀ a, (D a).card + r ≤ T)
    (hp : (Fintype.card α * N^r) * T^s < N^s) :
    ∃ I : Finset (Fin N), I.card ≤ s ∧ ∀ a, r < (I \ D a).card := by
  let _ : NeZero N := ⟨hn.ne'⟩
  let E (a : α × (Fin r → Fin N)) := D a.1 ∪ univ.image a.2
  let F (a : α × (Fin r → Fin N)) : Finset (Fin s → Fin N) :=
    Fintype.piFinset fun _ => E a
  have hf (a) : (F a).card ≤ T^s := by
    have he : (E a).card ≤ T := (card_union_le _ _).trans
      ((Nat.add_le_add_left (card_image_le.trans (by simp : (univ : Finset (Fin r)).card ≤ r))
        _).trans (hc a.1))
    simp only [F,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin]
    exact Nat.pow_le_pow_left he _
  have hw : (univ.biUnion F).card < (univ : Finset (Fin s → Fin N)).card := by
    apply (card_biUnion_le_card_mul _ _ _ (fun a _ => hf a)).trans_lt
    simpa only [card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin] using hp
  obtain ⟨f,_,ha⟩ := exists_mem_notMem_of_card_lt_card hw
  let I := univ.image f
  refine ⟨I,card_image_le.trans (by simp),?_⟩
  intro a
  by_contra! h
  obtain ⟨g,hg⟩ := record (I \ D a) id h
  apply ha
  refine mem_biUnion.mpr ⟨(a,g),mem_univ _,Fintype.mem_piFinset.mpr fun i => ?_⟩
  by_cases hi : f i ∈ D a
  · exact mem_union_left _ hi
  exact mem_union_right _ (hg _ (mem_sdiff.mpr ⟨mem_image_of_mem f (mem_univ i),hi⟩))

end
end Spot.Inverse.Frame
