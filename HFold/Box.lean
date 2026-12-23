import HFold.Sample

open Finset Green27 Green27.Walk
namespace HFold
noncomputable section
variable {W ι J : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {k r C : ℕ}

def same (f : W → ι) (a : W → J → ι) (T : Finset J) (w : W) :=
  univ.filter fun v => f v = f w ∧ ∀ j ∈ T, a v j = a w j

def good (f : W → ι) (a : W → J → ι) (k : ℕ) (w : W) :=
  ∀ T, (same f a T w).card ≤ 2 * k^(Fintype.card J - T.card)

lemma jointly (f : W → ι) (a : W → J → ι) (i : ι)
    (hn : Fintype.card ι ≤ k^2) (hd : k^Fintype.card J ≤ C * (fiber f i).card)
    (hg : ∀ w, good f a k w) :
    Regular (fun w : fiber f i => a w.val) k (2*C) := by
  intro T x
  let B := agreeSet (fun w : fiber f i => a w.val) T x
  rcases B.eq_empty_or_nonempty with e|⟨w,hw⟩
  · change B.card * _ ≤ _
    simp [e]
  have sub : B.card ≤ (same f a T w.val).card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp v.property).2.trans
      (mem_filter.mp w.property).2.symm,fun j hj =>
        (agree hv j hj).trans (agree hw j hj).symm⟩
  rw [Fintype.card_coe]
  apply (Nat.mul_le_mul (sub.trans (hg _ T)) (Nat.pow_le_pow_left hn T.card)).trans
  rw [mul_assoc,← pow_mul,← pow_add,show Fintype.card J - T.card + 2*T.card =
    Fintype.card J + T.card by have := card_le_univ T; omega,pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)).trans_eq (by ring)

theorem sample_good [Nonempty ι] [NeZero k] (M : Finset ι) (f : W → ι)
    (a : W → J → ι) (hj : Fintype.card J = 2*r) (hf : ∀ w, f w ∈ M)
    (hn : Fintype.card ι ≤ k^2) (hc : 0 < C)
    (bound : ∀ i, (fiber f i).card ≤ (k^2)^r)
    (mass : (k^2)^(r+1) ≤ C * Fintype.card W)
    (hg : ∀ w, good f a k w) :
    ∃ (U T : Finset ι), U.card ≤ 2*r*k ∧ T ⊆ M ∧
      k^2 ≤ (2*C) * (2^(2*r) * (2*(2*C))) * T.card ∧
      ∀ i ∈ T, ∃ w, f w = i ∧ ∀ j, a w j ∈ U := by
  classical
  have hk : 0 < k := NeZero.pos k
  obtain ⟨S,sM,ms,ds⟩ := sources M f hf ((card_le_univ M).trans hn)
    (by positivity) bound mass
  have pos (i : S) : Nonempty (↥(fiber f i.val)) := by
    have hh := ds i.val i.property
    exact (card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hh))).to_subtype
  letI : ∀ i : S, Nonempty (↥(fiber f i.val)) := pos
  let X (i : S) := ↥(fiber f i.val)
  let b (i : S) (w : X i) := a w.val
  have hs (i : S) (_ : i ∈ univ) : Many.Spread (flat (X i)) (flat ι) (b i) k
      (↑(2*(2*C) : ℕ)) := by
    have dt := ds i.val i.property
    rw [← pow_mul,← hj] at dt
    exact (jointly f a _ hn dt hg).spread
  obtain ⟨U,T,hu,_,ht,hits⟩ := common_sample univ (flat ι) X (fun i => flat (X i))
    b (C := 2*(2*C)) (by positivity) hs
  rw [card_univ,Fintype.card_coe,hj] at ht
  refine ⟨U,T.image Subtype.val,by rwa [hj] at hu,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact sM j.property
  · rw [card_image_of_injective _ Subtype.val_injective,mul_assoc (2*C)]
    exact ms.trans (Nat.mul_le_mul_left _ ht)
  · intro i hi
    obtain ⟨j,hj',rfl⟩ := mem_image.mp hi
    obtain ⟨w,hw⟩ := hits j hj'
    exact ⟨w.val,(mem_filter.mp w.property).2,hw⟩

theorem split_rows (f : W → ι) (a : W → J → ι) (k : ℕ) :
    (∃ R : Finset W, Fintype.card W ≤ 2 * R.card ∧
      ∀ w, good (fun v : R => f v.val) (fun v : R => a v.val) k w) ∨
    ∃ (T : Finset J) (R : Finset W), Fintype.card W ≤ 2*2^Fintype.card J*R.card ∧
      ∀ w ∈ R, 2*k^(Fintype.card J - T.card) < (same f a T w).card := by
  classical
  let D (T : Finset J) := univ.filter fun w => 2*k^(Fintype.card J-T.card) < (same f a T w).card
  let U := univ.biUnion D
  obtain ⟨T,_,ht⟩ := univ.exists_max_image (fun t => (D t).card) univ_nonempty
  by_cases e : Fintype.card W ≤ 2 * U.card
  · right
    have le : U.card ≤ 2^Fintype.card J * (D T).card := by
      apply card_biUnion_le.trans
      exact (sum_le_sum ht).trans_eq (by simp)
    exact ⟨T,D T,e.trans ((Nat.mul_le_mul_left 2 le).trans_eq (mul_assoc ..).symm),
      fun w hw => (mem_filter.mp hw).2⟩
  left
  refine ⟨Uᶜ,by rw [card_compl]; omega,?_⟩
  intro w t
  have notin := mem_compl.mp w.property
  have h : (same f a t w.val).card ≤ 2*k^(Fintype.card J-t.card) :=
    le_of_not_gt fun b => notin (mem_biUnion.mpr ⟨t,mem_univ _,mem_filter.mpr ⟨mem_univ _,b⟩⟩)
  exact le_trans (card_le_card_of_injOn Subtype.val
    (fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩) Subtype.val_injective.injOn) h

end
end HFold
