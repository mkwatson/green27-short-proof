import HFold.Table

open Finset
namespace HFold.Table

/-- The input coverage condition forces a dense arity, with explicit constant. -/
theorem dense {ι : Type*} (M : Finset ι) (h : ℕ)
    (hh : 1 ≤ h) (hm : 2*h ≤ M.card) (T : Finset (Finset ι))
    (cover : ∀ I ⊆ M, I.card = h → ∃ J ∈ T, J ⊆ I)
    (sizes : ∀ J ∈ T, 1 ≤ J.card ∧ J.card ≤ h) :
    ∃ r ∈ Icc 1 h, M.card ^ r ≤
      (2^h * h.factorial * h) * (T.filter fun J => J.card = r).card := by
  classical
  let m := M.card
  let sets (J : Finset ι) := (M.powersetCard h).filter (J ⊆ ·)
  have hc : M.powersetCard h ⊆ T.biUnion sets := by
    intro I hi
    obtain ⟨s,e⟩ := mem_powersetCard.mp hi
    obtain ⟨J,hj,hs⟩ := cover I s e
    exact mem_biUnion.mpr ⟨J,hj,mem_filter.mpr ⟨hi,hs⟩⟩
  have count (J : Finset ι) : (sets J).card ≤ m ^ (h - J.card) := by
    apply le_trans _ (Nat.choose_le_pow m (h-J.card))
    change _ ≤ M.card.choose _
    rw [← card_powersetCard]
    apply card_le_card_of_injOn (fun I => I \ J)
    · intro I hi
      obtain ⟨hI,hj⟩ := mem_filter.mp hi
      obtain ⟨hs,he⟩ := mem_powersetCard.mp hI
      exact mem_powersetCard.mpr ⟨sdiff_subset.trans hs,by rw [card_sdiff_of_subset hj, he]⟩
    · intro I hi K hk e
      exact (sdiff_union_of_subset (mem_filter.mp hi).2).symm.trans
        ((congrArg (· ∪ J) e).trans (sdiff_union_of_subset (mem_filter.mp hk).2))
  let cost (r : ℕ) := (T.filter fun J => J.card = r).card * m ^ (h-r)
  obtain ⟨r,hr,hmax⟩ := (Icc 1 h).exists_max_image cost ⟨h,mem_Icc.mpr ⟨hh,le_rfl⟩⟩
  have total : m.choose h ≤ h * cost r := by
    calc
      m.choose h = (M.powersetCard h).card := (card_powersetCard ..).symm
      _ ≤ ∑ J ∈ T, (sets J).card := (card_le_card hc).trans card_biUnion_le
      _ ≤ ∑ J ∈ T, m ^ (h-J.card) := sum_le_sum fun J _ => count J
      _ = ∑ j ∈ Icc 1 h, cost j := by
        have he := sum_fiberwise_of_maps_to' (s := T) (t := Icc 1 h) (g := Finset.card)
          (fun J hj => mem_Icc.mpr (sizes J hj)) (fun j => m ^ (h-j))
        simpa [cost] using he.symm
      _ ≤ ∑ _j ∈ Icc 1 h, cost r := sum_le_sum hmax
      _ = _ := by simp
  have hm' : 2*h ≤ m := hm
  have pos : 0 < m := by omega
  refine ⟨r,hr,Nat.le_of_mul_le_mul_right ?_ (pow_pos pos (h-r))⟩
  change m^r * m^(h-r) ≤ _
  rw [← pow_add, Nat.add_sub_of_le (mem_Icc.mp hr).2]
  calc
    m ^ h ≤ (2 * (m+1-h)) ^ h := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^h * m.descFactorial h := by
      rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial m h)
    _ = 2^h * (h.factorial * m.choose h) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^h * (h.factorial * (h * cost r)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ total)
    _ = _ := by simp only [cost,mul_assoc]

end HFold.Table
