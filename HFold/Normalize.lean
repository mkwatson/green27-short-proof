import HFold.Light

open Finset
open scoped Pointwise
namespace HFold
noncomputable section
variable {W ι G : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {k r C h : ℕ}

lemma head_tail (s : Multiset ι) (e : s.card = r+1) :
    ∃ (a : ι) (f : Fin r → ι), s = a ::ₘ (univ.val.map f) := by
  obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by omega)
  obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.card_cons] at e
  exact ⟨a,word u (Nat.succ.inj e),by rw [all_words,word_spec]⟩

lemma rows_of_table (x : ι → G) (M : Finset ι) (E : Finset G) (I : W → Finset ι)
    (Y : W → Multiset ι) (inj : Function.Injective I) (ty : Twice Y)
    (sub : ∀ w, I w ⊆ M) (size : ∀ w, (I w).card = r+1)
    (sizeY : ∀ w, (Y w).card = r+1) (away : ∀ w, ∀ i ∈ I w, i ∉ Y w)
    (he : ∀ w, Table.total x (I w).val - Table.total x (Y w) ∈ E) :
    Nonempty (Rows W ι G x M E r) := by
  choose i a ei using fun w => head_tail (I w).val (size w)
  choose j b ej using fun w => head_tail (Y w) (sizeY w)
  exact ⟨⟨i,j,a,b,fun w => (I w).val,Y,ei,ej,fun _ _ e => inj (val_inj.mp e),
    fun w => (I w).nodup,ty,fun w _ h => sub w h,away,he⟩⟩

lemma partial_density (M : Finset ι) (hh : 1 ≤ h)
    (T D : Finset (Finset ι)) (hd : D ⊆ M.powersetCard h)
    (cover : ∀ I ∈ D, ∃ J ∈ T, J ⊆ I)
    (sizes : ∀ J ∈ T, 1 ≤ J.card ∧ J.card ≤ h)
    (hk : 0 < k) (hm : M.card ≤ k^2) (mass : (k^2)^h ≤ C * D.card) :
    ∃ r ∈ Icc 1 h, (k^2)^r ≤ (C*h) * (T.filter fun J => J.card = r).card := by
  classical
  let m := k^2
  let sets (J : Finset ι) := (M.powersetCard h).filter (J ⊆ ·)
  have hc : D ⊆ T.biUnion sets := by
    intro I hi
    obtain ⟨J,hj,hs⟩ := cover I hi
    exact mem_biUnion.mpr ⟨J,hj,mem_filter.mpr ⟨hd hi,hs⟩⟩
  have count (J : Finset ι) : (sets J).card ≤ m ^ (h - J.card) := by
    apply le_trans _ ((Nat.choose_le_pow M.card (h-J.card)).trans (Nat.pow_le_pow_left hm _))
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
  have total : D.card ≤ h * cost r := by
    calc
      D.card ≤ ∑ J ∈ T, (sets J).card := (card_le_card hc).trans card_biUnion_le
      _ ≤ ∑ J ∈ T, m ^ (h-J.card) := sum_le_sum fun J _ => count J
      _ = ∑ j ∈ Icc 1 h, cost j := by
        have he := sum_fiberwise_of_maps_to' (s := T) (t := Icc 1 h) (g := Finset.card)
          (fun J hj => mem_Icc.mpr (sizes J hj)) (fun j => m ^ (h-j))
        simpa [cost] using he.symm
      _ ≤ ∑ _j ∈ Icc 1 h, cost r := sum_le_sum hmax
      _ = _ := by simp
  have pos : 0 < m := by unfold m; positivity
  refine ⟨r,hr,Nat.le_of_mul_le_mul_right ?_ (pow_pos pos (h-r))⟩
  change m^r * m^(h-r) ≤ _
  rw [← pow_add, Nat.add_sub_of_le (mem_Icc.mp hr).2]
  exact (mass.trans (Nat.mul_le_mul_left C total)).trans_eq (by simp only [cost,mul_assoc])

lemma normalize {x : ι → G} {M : Finset ι} {E : Finset G}
    (hh : 1 ≤ h) (hk : 0 < k) (hn : Fintype.card ι ≤ k^2)
    (e : Closed E) (rich : Rich x M E k h C) :
    ∃ (r : ℕ) (W : Finset (Finset ι)), r < h ∧
      (k^2)^(r+1) ≤ (C*h)*W.card ∧ Nonempty (Rows (↥W) ι G x M ((2^h) • E) r) := by
  classical
  obtain ⟨D,hmass,hd⟩ := rich
  let err (s : ℕ) : Set G := ↑((2^(h-s)) • E)
  have dbl (s) (hs : 1 ≤ s) (hh' : s ≤ h) (a) (ha : a ∈ err s) (b) (hb : b ∈ err s) :
      a - b ∈ err (s-1) := by
    unfold err
    simp only [mem_coe]
    rw [show h-(s-1) = h-s+1 by omega,pow_succ,mul_two,add_nsmul,sub_eq_add_neg]
    exact add_mem_add ha (Table.neg_budget e.2 _ _ hb)
  obtain ⟨T,Y,cov,rows,ty⟩ := Table.make_partial h x err (fun _ => zero_mem_nsmul e.1) dbl M
  have help (I) (hi : I ∈ D) : ∃ J ∈ T, J ⊆ I := by
    obtain ⟨sub,sz,u,hu,hne,he⟩ := hd I hi
    exact cov I sub sz ⟨u,hu.trans sz.symm,hne,by simpa [err,sz] using he⟩
  obtain ⟨s,hs,den⟩ := partial_density M hh T D
    (fun I hi => mem_powersetCard.mpr ⟨(hd I hi).1,(hd I hi).2.1⟩) help
    (fun J hj => ⟨(rows ⟨J,hj⟩).2.1,(rows ⟨J,hj⟩).2.2.1⟩)
    hk ((card_le_univ M).trans hn) hmass
  obtain ⟨hs,hs'⟩ := mem_Icc.mp hs
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  let W := T.filter fun J => J.card = r+1
  let f (w : W) : T := ⟨w.val,(mem_filter.mp w.property).1⟩
  have inj : Function.Injective f := fun _ _ g => Subtype.ext (congrArg (fun d : T => d.val) g)
  have ho : Twice (fun w : W => Y (f w)) := fun a b c g d =>
    (ty _ _ _ g d).imp (@inj _ _) (Or.imp (@inj _ _) (@inj _ _))
  refine ⟨r,W,by omega,den,rows_of_table x M _ (fun w : W => w.val)
    (fun w => Y (f w)) Subtype.val_injective ho (fun w => (rows (f w)).1)
    (fun w => (mem_filter.mp w.property).2)
    (fun w => (rows (f w)).2.2.2.1.trans (mem_filter.mp w.property).2)
    (fun w => (rows (f w)).2.2.2.2.1) ?_⟩
  intro w
  exact nsmul_subset_nsmul_right e.1 (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.sub_le h ((f w).val.card - 1))) (rows (f w)).2.2.2.2.2

end
end HFold
