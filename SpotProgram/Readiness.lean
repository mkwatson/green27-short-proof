module

public import SpotProgram.ColorSelect

@[expose] public section

namespace Green27
open Finset

/-- Label each available partner once. A few labels covering many partners
in one row let us pay those partners. Otherwise §5 selects partners and
then labels, paying the rows themselves. -/
theorem score_exit_pins {G : Type*} [DecidableEq G] (W B : Finset G) (r : ℕ)
    (hr : 0 < r) (hW : W.card ≤ r^2) (hB : B ⊆ W)
    (paid : Finset G → G → Prop)
    (hpair : ∀ i ∈ B, ∃ S ⊆ B, B.card ≤ 2*S.card ∧ ∀ j ∈ S, ∃ v ∈ W,
      ∀ P : Finset G, v ∈ P → (i ∈ P → paid P j) ∧ (j ∈ P → paid P i)) :
    ∃ P ⊆ W, P.card ≤ 36*r ∧ ∃ X ⊆ B, B.card ≤ 4*X.card ∧ ∀ i ∈ X, paid P i := by
  classical
  by_cases h : B.Nonempty
  case neg => exact ⟨∅,by simp,by simp,∅,by simp,by simp [not_nonempty_iff_eq_empty.mp h],by simp⟩
  obtain ⟨x,hx⟩ := h
  have : Nonempty B := ⟨⟨x,hx⟩⟩
  have : Nonempty W := ⟨⟨x,hB hx⟩⟩
  have inside {A : Finset G} (T : Finset A) : T.image Subtype.val ⊆ A :=
    image_subset_iff.mpr fun t _ => t.property
  choose! S hS hsize offers using hpair
  let Y (i : G) := (S i).subtype (· ∈ B)
  have labels (i : G) (hi : i ∈ B) (j : B) (hj : j ∈ Y i) :
      ∃ v : W, ∀ P : Finset G, v.val ∈ P → (i ∈ P → paid P j) ∧ (j.val ∈ P → paid P i) := by
    obtain ⟨v,hv,h⟩ := offers i hi j (mem_subtype.mp hj)
    exact ⟨⟨v,hv⟩,h⟩
  choose! v hv using labels
  let R (i : G) : Color.ExitRow B W := ⟨Y i, id, v i⟩
  let covered (i : G) (V : Finset W) := (Y i).filter fun j => v i j ∈ V
  by_cases dense : ∃ i ∈ B, ∃ V : Finset W, V.card < r ∧ B.card ≤ 4*(covered i V).card
  · -- Mark the row and the labels covering a quarter of the partners.
    obtain ⟨i,hi,V,hV,hcover⟩ := dense
    refine ⟨insert i (V.image Subtype.val),insert_subset (hB hi) (inside V),?_,
      (covered i V).image Subtype.val,inside _,?_,?_⟩
    · have := (card_insert_le i (V.image Subtype.val)).trans (Nat.add_le_add_right card_image_le 1)
      omega
    · rwa [card_image_of_injective _ Subtype.val_injective]
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨hj,hjV⟩ := mem_filter.mp hj
    exact (hv i hi j hj _ (mem_insert_of_mem (mem_image_of_mem _ hjV))).1 (mem_insert_self _ _)
  -- Each partner occurs just once. Choose partners first, then hit the reached labels.
  push Not at dense
  have regular (i : G) (hi : i ∈ B) : (R i).Regular 1 r 4 := by
    refine ⟨fun u => card_le_one.mpr ?_,fun u w => card_le_one.mpr ?_,?_⟩
    · exact fun y hy z hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    · exact fun y hy z hz => (mem_filter.mp hy).2.1.trans (mem_filter.mp hz).2.1.symm
    · intro V hV
      rw [Fintype.card_coe]
      change B.card ≤ 4*((Y i).filter fun j => v i j ∉ V).card
      have hy : (Y i).card = (S i).card := by
        unfold Y
        rw [card_subtype,filter_true_of_mem (fun _ hj => hS i hi hj)]
      have part := card_filter_add_card_filter_not (s:=Y i) fun j => v i j ∈ V
      have few := dense i hi V hV
      have := hsize i hi
      unfold covered at few
      omega
  obtain ⟨P,hP,A,hA,ha,reach⟩ := Color.ExitRow.choose_first regular
  have large (i : G) (hi : i ∈ A) : Fintype.card W ≤ r*((R i).reached P).card := by
    rw [Fintype.card_coe]
    exact hW.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (reach i hi))
  obtain ⟨Q,hQ,X,hX,hx,hit⟩ := Color.hit (fun i => (R i).reached P) large
  refine ⟨P.image Subtype.val ∪ Q.image Subtype.val,union_subset ((inside P).trans hB) (inside Q),
    ?_,X,hX.trans hA,by omega,?_⟩
  · have := (card_union_le (P.image Subtype.val) (Q.image Subtype.val)).trans
      (Nat.add_le_add card_image_le card_image_le)
    omega
  intro i hi
  obtain ⟨w,hw,hw'⟩ := hit i hi
  obtain ⟨j,hj,hPj,rfl⟩ := Color.ExitRow.mem_reached.mp hw'
  exact (hv i (hA (hX hi)) j hj _ (mem_union_right _ (mem_image_of_mem _ hw))).2
    (mem_union_left _ (mem_image_of_mem _ hPj))

/-- Compatibility form of the exit bound with the original budget. -/
theorem score_pins {G : Type*} [DecidableEq G] (W B : Finset G) (r : ℕ)
    (hr : 0 < r) (hW : W.card ≤ r^2) (hB : B ⊆ W)
    (paid : Finset G → G → Prop)
    (hm : ∀ ⦃P Q : Finset G⦄, P ⊆ Q → ∀ x, paid P x → paid Q x)
    (hpair : ∀ i ∈ B, ∃ S ⊆ B, B.card ≤ 2*S.card ∧ ∀ j ∈ S, ∃ v ∈ W, ∀ P : Finset G, v ∈ P → (i ∈ P → paid P j) ∧ (j ∈ P → paid P i)) :
    ∃ P ⊆ W, P.card ≤ 64*r ∧ ∃ X ⊆ B, B.card ≤ 4*X.card ∧ ∀ i ∈ X, paid P i := by
  clear hm
  obtain ⟨P,hP,hcard,X,hX,hsize,hpaid⟩ := score_exit_pins W B r hr hW hB paid hpair
  exact ⟨P,hP,by omega,X,hX,hsize,hpaid⟩

end Green27
