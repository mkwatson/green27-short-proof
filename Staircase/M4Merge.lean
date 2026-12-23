import Staircase.M4Digits

namespace Green27.M4
open Finset Real
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {X R D : Finset G}

/-- Take the larger side of a cut arising from a maximal independent
set. Each removed point has a surviving neighbor at distance one. -/
lemma dominate (hX : X ⊆ R)
    (h : ∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x-y ∈ D) :
    ∃ U ⊆ R, U.card * 2 + X.card ≤ R.card * 2 ∧
      ∀ x ∈ R, ∃ y ∈ U, x-y ∈ signed D := by
  classical
  let Indep (I : Finset G) := ∀ a ∈ I, ∀ b ∈ I, a-b ∈ signed D → a = b
  let S := R.powerset.filter Indep
  have hs : S.Nonempty := ⟨∅, by simp [S,Indep]⟩
  obtain ⟨I,hI,hmax⟩ := S.exists_max_image Finset.card hs
  obtain ⟨hi,hi'⟩ := mem_filter.mp hI
  have hiR := mem_powerset.mp hi
  have maximal (x) (hx : x ∈ R) (hne : x ∉ I) : ∃ y ∈ I, x-y ∈ signed D := by
    by_contra! hn
    have hh : insert x I ∈ S := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hiR),?_⟩
      intro a ha₀ b hb₀ hd
      rcases mem_insert.mp ha₀ with rfl | ha <;> rcases mem_insert.mp hb₀ with rfl | hb
      · rfl
      · exact (hn b hb hd).elim
      · exact (hn a ha (by simpa using neg_signed hd)).elim
      · exact hi' _ ha _ hb hd
    have hu := hmax _ hh
    rw [card_insert_of_notMem hne] at hu
    omega
  have chooseSide : ∃ Y ⊆ X, X.card ≤ 2*Y.card ∧
      ∀ x ∈ Y, ∃ y ∈ R, y ∉ Y ∧ x-y ∈ signed D := by
    by_cases hc : X.card ≤ 2*(X ∩ I).card
    · refine ⟨X ∩ I, inter_subset_left,hc,?_⟩
      intro x hx
      obtain ⟨y,hy,hne,hd⟩ := h x (mem_inter.mp hx).1
      have hd' : x-y ∈ signed D := mem_insert_of_mem (mem_union_left _ hd)
      exact ⟨y,hy,fun e => hne (hi' _ (mem_inter.mp hx).2 _ (mem_inter.mp e).2 hd'),hd'⟩
    · refine ⟨X \ I,sdiff_subset,?_,?_⟩
      · have := card_sdiff_add_card_inter X I
        omega
      intro x hx
      obtain ⟨hx,hne⟩ := mem_sdiff.mp hx
      obtain ⟨y,hy,hd⟩ := maximal _ (hX hx) hne
      exact ⟨y,hiR hy,fun e => (mem_sdiff.mp e).2 hy,hd⟩
  obtain ⟨Y,hY,hc,hy⟩ := chooseSide
  refine ⟨R \ Y,sdiff_subset,?_,?_⟩
  · have he := card_sdiff_add_card_eq_card (hY.trans hX)
    omega
  intro x hx
  by_cases hm : x ∈ Y
  · obtain ⟨y,hy,hne,hd⟩ := hy _ hm
    exact ⟨y,mem_sdiff.mpr ⟨hy,hne⟩,hd⟩
  · exact ⟨x,mem_sdiff.mpr ⟨hx,hm⟩,by rw [sub_self]; exact zero_signed _⟩


end Green27.M4
