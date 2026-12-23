module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! The only structural hypothesis needed by the counting argument. -/

namespace Green27.Weighted
open Finset

universe u
variable {G : Type u} [AddCommGroup G] {A : Finset G} {k : ℕ}

/-- Every small rectangle of labels admits a sum also realized outside it,
where we allow either order in the original rectangle. -/
def Escapes (A : Finset G) (k : ℕ) : Prop :=
  ∀ U ⊆ A, ∀ V ⊆ A, U.Nonempty → V.Nonempty → U.card < k → V.card < k →
    ∃ a ∈ U, ∃ b ∈ V, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧
      ¬ ((c ∈ U ∧ d ∈ V) ∨ (d ∈ U ∧ c ∈ V))

/-- An individual rectangle has a sum represented outside it. -/
def HasExit (A P Q : Finset G) : Prop :=
  ∃ a ∈ P, ∃ b ∈ Q, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧
    ¬ ((c ∈ P ∧ d ∈ Q) ∨ (d ∈ P ∧ c ∈ Q))

/-- At most c/256 disjoint small partners of each small first set may be closed.
The bound holds for every indexing of such a family. -/
def FewClosed (A : Finset G) (k c : ℕ) : Prop :=
  ∀ P ⊆ A, P.Nonempty → P.card < k →
    ∀ {I : Type u} (S : Finset I) (Q : I → Finset G),
    (S : Set I).PairwiseDisjoint Q →
    (∀ i ∈ S, Q i ⊆ A ∧ (Q i).Nonempty ∧ (Q i).card < k ∧ ¬ HasExit A P (Q i)) →
    256*S.card ≤ c

variable {c : ℕ}

theorem Escapes.few (h : Escapes A k) : FewClosed A k c := by
  intro P hp hp' hp'' I S Q _ hs
  have he : S = ∅ := eq_empty_of_forall_notMem fun i hi => by
    obtain ⟨hi,hq,hl,hn⟩ := hs i hi
    exact hn (h P hp _ hi hp' hq hp'' hl)
  simp [he]

theorem FewClosed.partners (ha : FewClosed A k c)
    {P : Finset G} (hp : P ⊆ A) (hp' : P.Nonempty) (hp'' : P.card < k)
    {I : Type u} (S : Finset I) (Q : I → Finset G) (hd : (S : Set I).PairwiseDisjoint Q)
    (hs : ∀ i ∈ S, Q i ⊆ A ∧ (Q i).Nonempty ∧ (Q i).card < k) :
    ∃ Z : Finset I, 256*Z.card ≤ c ∧ ∀ j ∈ S, j ∉ Z → HasExit A P (Q j) := by
  classical
  let Z := S.filter fun j => ¬ HasExit A P (Q j)
  refine ⟨Z,ha P hp hp' hp'' Z Q (fun i hi j hj =>
    hd (mem_filter.mp hi).1 (mem_filter.mp hj).1) ?_,?_⟩
  · intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨hi,hq,hl⟩ := hs i hi
    exact ⟨hi,hq,hl,hn⟩
  · intro j hj hn
    exact Classical.byContradiction fun hh => hn (mem_filter.mpr ⟨hj,hh⟩)

theorem FewClosed.translate [DecidableEq G] (h : FewClosed A k c) (x : G) :
    FewClosed (A.image (· - x)) k c := by
  intro U hU hu hu' I S Q hd hs
  have back {L : Finset G} (hl : L ⊆ A.image (· - x)) : L.image (· + x) ⊆ A := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp (hl hz)
    simpa using hw
  apply h _ (back hU) (hu.image _) (card_image_le.trans_lt hu') S
    (fun j => (Q j).image (· + x))
  · intro i hi j hj hij
    apply disjoint_left.mpr
    intro a ha hb
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,he⟩ := mem_image.mp hb
    exact disjoint_left.mp (hd hi hj hij) hu (add_right_cancel he ▸ hv)
  intro i hi
  obtain ⟨hV,hv,hv',hn⟩ := hs i hi
  refine ⟨back hV,hv.image _,card_image_le.trans_lt hv',?_⟩
  rintro ⟨a,ha,b,hb,c,hc,d,hd,he,hout⟩
  obtain ⟨a',ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b',hb',rfl⟩ := mem_image.mp hb
  have lift {L : Finset G} {y : G} (h' : y-x ∈ L) : y ∈ L.image (· + x) :=
    mem_image.mpr ⟨y-x,h',sub_add_cancel _ _⟩
  refine hn ⟨_,ha',_,hb',c-x,mem_image_of_mem _ hc,d-x,mem_image_of_mem _ hd,?_,?_⟩
  · rw [sub_add_sub_comm,← he,add_add_add_comm a' x b' x,add_sub_cancel_right]
  · rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
    · exact hout (.inl ⟨lift h₁,lift h₂⟩)
    · exact hout (.inr ⟨lift h₁,lift h₂⟩)

/-- A disjoint family pays at most the ambient budget in total. This
allows labels with several preimages in a central quotient. -/
structure MassExits (A : Finset G) (k c : ℕ) where
  mass : Finset G → ℕ
  mono : ∀ {P Q : Finset G}, P ⊆ Q → mass P ≤ mass Q
  pack : ∀ {I : Type u} (S : Finset I) (Q : I → Finset G),
    (S : Set I).PairwiseDisjoint Q → (∀ i ∈ S, Q i ⊆ A) → ∑ i ∈ S, mass (Q i) ≤ c*k
  partners : ∀ {P : Finset G}, P ⊆ A → P.Nonempty → mass P < k →
    ∀ {I : Type u} (S : Finset I) (Q : I → Finset G),
    (S : Set I).PairwiseDisjoint Q →
    (∀ i ∈ S, Q i ⊆ A ∧ (Q i).Nonempty ∧ mass (Q i) < k) →
    ∃ Z : Finset I, 256*Z.card ≤ c ∧ ∀ j ∈ S, j ∉ Z → HasExit A P (Q j)

def FewClosed.unitMass (ha : FewClosed A k c) (hc : A.card ≤ c*k) : MassExits A k c where
  mass := Finset.card
  mono := card_le_card
  pack := by
    classical
    intro I S Q hd hs
    rw [← card_biUnion hd]
    exact (card_le_card (biUnion_subset.mpr hs)).trans hc
  partners := by
    intro P hp hn hl I S Q hd hs
    exact ha.partners hp hn hl S Q hd hs

end Green27.Weighted
