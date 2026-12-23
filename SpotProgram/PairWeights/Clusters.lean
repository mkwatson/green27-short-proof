module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Green27.PairWeights
open Finset
open scoped Pointwise

/-- Each disjoint cluster costs two points, counting every point outside X twice. -/
lemma cluster_count {G : Type*} [DecidableEq G] {U T X : Finset G}
    (f : G → Finset G) (hd : (U : Set G).PairwiseDisjoint f)
    (hs : ∀ i ∈ U, f i ⊆ T) (hx : X ⊆ T)
    (hc : ∀ i ∈ U, 2 ≤ (f i).card + (f i \ X).card) :
    2*U.card + X.card ≤ 2*T.card := by
  have h1 : (∑ i ∈ U, (f i).card) ≤ T.card := by
    rw [← card_biUnion hd]
    exact card_le_card (biUnion_subset.mpr hs)
  have h2 : (∑ i ∈ U, (f i \ X).card) ≤ (T \ X).card := by
    have hd' : (U:Set G).PairwiseDisjoint fun i => f i \ X :=
      fun _ hi _ hj hn => (hd hi hj hn).mono sdiff_subset sdiff_subset
    rw [← card_biUnion hd']
    exact card_le_card (biUnion_subset.mpr fun i hi => sdiff_subset_sdiff (hs _ hi) (Subset.refl _))
  have h3 := sum_le_sum hc
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h3
  have := card_sdiff_add_card_eq_card hx
  omega

/-- A maximum separated subset covers every point using the separation radius. -/
theorem separated_net {G : Type*} [AddCommGroup G] [DecidableEq G] (S F : Finset G)
    (h0 : 0 ∈ F) (hn : -F = F) :
    ∃ J : Finset S, (∀ i ∈ J, ∀ j ∈ J, i.val-j.val ∈ F → i=j) ∧
      ∀ i : S, ∃ j ∈ J, i.val-j.val ∈ F := by
  classical
  let apart (J : Finset S) := ∀ i ∈ J, ∀ j ∈ J, i.val-j.val ∈ F → i=j
  let candidates := univ.filter apart
  have he : candidates.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [apart]⟩⟩
  obtain ⟨J,hJ,hmax⟩ := candidates.exists_max_image card he
  have h := (mem_filter.mp hJ).2
  refine ⟨J,h,?_⟩
  intro i
  by_cases hi : i ∈ J
  · exact ⟨i,hi,by simpa using h0⟩
  by_contra hbad
  have hf : insert i J ∈ candidates := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj l hl hh
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hl with rfl|hl'
    · rfl
    · exact False.elim (hbad ⟨_,hl',hh⟩)
    · have hm := neg_mem_neg hh
      rw [hn,neg_sub] at hm
      exact False.elim (hbad ⟨_,hj',hm⟩)
    · exact h _ hj' _ hl' hh
  have := hmax _ hf
  rw [card_insert_of_notMem hi] at this
  omega

end Green27.PairWeights
