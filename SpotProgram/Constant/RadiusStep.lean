module

public import SpotProgram.Constant.RadiusPair
public import SpotProgram.Constant.Readiness
public import SpotProgram.Constant.Clusters

@[expose] public section

/-! The loss in the packing number is measured by disjoint clusters.
A singleton cluster must consist of an unmarked, isolated point. -/
namespace Green27.Constant.Radius
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {d : Base G} {A E R T U P X : Finset G} {j k c r : ℕ}

lemma contacts (h : View d A j R T) (hT : T ⊆ d.W) (ha : d.W ⊆ A)
    (hk : 0 < k) (hc : A.card ≤ c*k) (hex : FewClosed A k c)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) (ht : 2*c < T.card) :
    ∃ P : Finset G, P.card ≤ 2048*r ∧ ∃ X ⊆ T, 7*(T.card-2*c) ≤ 8*X.card ∧
      ∀ i ∈ X, Hit d j R T P i := by
  let Q := ball A R
  let C := T.filter (Hit d j R T ∅)
  let U := T \ C
  have hu : U ⊆ T := sdiff_subset
  have miss (x : G) (hx : x ∈ U) : ¬ Hit d j R T ∅ x :=
    fun h' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hu hx,h'⟩)
  by_cases enough : 7*(T.card-2*c) ≤ 8*C.card
  · exact ⟨∅,by simp,C,filter_subset _ _,enough,fun _ hi => (mem_filter.mp hi).2⟩
  have hd : (U : Set G).PairwiseDisjoint Q := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro a hax hay
    apply miss x hx
    refine .inr ⟨y,hu hy,Ne.symm hxy,links_basic ?_ _⟩
    have hn : -(a-x) ∈ R := h.sym ▸ neg_mem_neg (mem_filter.mp hax).2
    have hv := add_mem_add hn (mem_filter.mp hay).2
    rw [show -(a-x)+(a-y) = x-y by abel,← two_nsmul] at hv
    exact nsmul_subset_nsmul (Subset.refl _) h.zero (by decide : 2 ≤ (4:ℕ)) hv
  let L := U.filter fun x => k ≤ (Q x).card
  let B := U \ L
  have hl : L ⊆ U := filter_subset _ _
  have hb : B ⊆ U := sdiff_subset
  have hL : L.card ≤ c := by
    have hdl : (L : Set G).PairwiseDisjoint Q := fun _ hi _ hj hn => hd (hl hi) (hl hj) hn
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      _ = ∑ _ ∈ L, k := by simp [mul_comm]
      _ ≤ ∑ x ∈ L, (Q x).card := sum_le_sum fun x hx => (mem_filter.mp hx).2
      _ ≤ c*k := by
        rw [← card_biUnion hdl]
        exact (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)).trans hc
  have hU : U.card + C.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hB : B.card + L.card = U.card := card_sdiff_add_card_eq_card hl
  have hs (x : G) (hx : x ∈ B) : Q x ⊆ A ∧ (Q x).Nonempty ∧ (Q x).card < k :=
    ⟨filter_subset _ _,⟨x,mem_filter.mpr ⟨ha (hT (hu (hb hx))),by simpa using h.zero⟩⟩,
      lt_of_not_ge fun hv => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hb hx,hv⟩)⟩
  have valid (x : G) (hx : x ∈ B) :
      ∃ S ⊆ B, 63*B.card ≤ 64*S.card ∧ ∀ y ∈ S, Offer d j R T x y := by
    obtain ⟨hsub,hn,hsmall⟩ := hs x hx
    have hdb : (B : Set G).PairwiseDisjoint Q := fun _ hi _ hj hn => hd (hb hi) (hb hj) hn
    obtain ⟨Z,hz,hz'⟩ := hex.partners hsub hn hsmall B Q hdb hs
    have hsplit : B.card ≤ (B \ Z).card + Z.card := card_le_card_sdiff_add_card
    refine ⟨B \ Z,sdiff_subset,by omega,fun y hy => ?_⟩
    obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
    exact pair h (hz' y hy hn) (miss x (hb hx)) (miss y (hb hy))
  obtain ⟨P,_,hp,X,hX,hx,hh⟩ := score_pins d.W B r hr hw (hb.trans (hu.trans hT))
    (Hit d j R T) (fun _ _ hp _ h' => h'.mono hp) valid
  have hdXC : Disjoint X C := disjoint_left.mpr fun _ hx hc' =>
    (mem_sdiff.mp (hb (hX hx))).2 hc'
  refine ⟨P,hp,X ∪ C,union_subset (hX.trans (hb.trans hu)) (filter_subset _ _),?_,?_⟩
  · rw [card_union_of_disjoint hdXC]
    omega
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · exact hh _ hi
    exact (mem_filter.mp hi).2.mono (empty_subset _)

def zoom (E P : Finset G) := 2 • (2 • E + links (2 • E) P)

/-- Compare two packing numbers directly. Every coarse point has a nonempty
cluster in T, and a hit at the nearest point forces a second member. -/
lemma contract (h : Layer d A j E) (hp : Pack d j E T) (ht : T.card = packing d j E)
    (hx : X ⊆ T) (hh : ∀ i ∈ X, Hit d j (2 • E) T P i) :
    2*packing d j (zoom E P) + X.card ≤ 2*T.card := by
  let R := 2 • E + links (2 • E) P
  have hz : 0 ∈ links (2 • E) P := links_zero (zero_mem_nsmul h.zero) _
  have h0 : 0 ∈ R := by simpa using add_mem_add (zero_mem_nsmul (n:=2) h.zero) hz
  have hr : -R = R := by
    have h2 : -(2 • E : Finset G) = 2 • E := by rw [← neg_nsmul,h.sym]
    unfold R
    rw [neg_add,links_sym h2,h2]
  have he : E ⊆ R := by
    apply Subset.trans _ (subset_add_left _ hz)
    rw [two_nsmul]
    exact subset_add_left _ h.zero
  have hb : R ⊆ zoom E P := by
    change R ⊆ 2 • R
    rw [two_nsmul]
    exact subset_add_left _ h0
  obtain ⟨U,hu,hu'⟩ := largest d j (zoom E P)
  let f (u : G) := T.filter fun x => u-x ∈ R
  have hd : (U:Set G).PairwiseDisjoint f := by
    intro u hu' v hv hne
    apply disjoint_left.mpr
    intro x hux hvx
    apply hne (hu.apart u hu' v hv ?_)
    have hn : -(v-x) ∈ R := hr ▸ neg_mem_neg (mem_filter.mp hvx).2
    change _ ∈ 2 • R
    rw [two_nsmul,show u-v = (u-x) + -(v-x) by abel]
    exact add_mem_add (mem_filter.mp hux).2 hn
  rw [← hu']
  apply cluster_count f hd (fun _ _ => filter_subset _ _) hx
  intro u hu'
  have hn : ¬Near d j E u := fun ha => hu.out _ hu' (ha.mono (he.trans hb))
  obtain ⟨x,hx',he'⟩ := hp.net ht h.sym (hu.sub hu') hn h.zero
  have hmem : x ∈ f u := mem_filter.mpr ⟨hx',he he'⟩
  by_cases hm : x ∈ X
  · rcases hh _ hm with near|⟨y,hy,hne,hy'⟩
    · apply (hu.out _ hu' ?_).elim
      change Near d j (2 • R) u
      rw [two_nsmul]
      exact near.move (he he')
    have hyf : y ∈ f u := by
      refine mem_filter.mpr ⟨hy,?_⟩
      unfold R
      rw [← sub_add_sub_cancel u x y]
      exact add_mem_add (by rw [two_nsmul]; exact subset_add_left _ h.zero he') hy'
    have hpair : 1 < (f u).card := one_lt_card.mpr ⟨y,hyf,x,hmem,hne⟩
    omega
  have h1 := card_pos.mpr (show (f u).Nonempty from ⟨x,hmem⟩)
  have h2 := card_pos.mpr (show (f u \ X).Nonempty from ⟨x,mem_sdiff.mpr ⟨hmem,hm⟩⟩)
  omega

/-- The excess over twice the allowed number of large balls contracts
geometrically, regardless of how many original radii there are. -/
def excess (d : Base G) (j : ℕ) (E : Finset G) (c : ℕ) := packing d j E - 2*c

lemma step (h : Layer d A j E) (hk : 0 < k) (hc : A.card ≤ c*k) (ha : FewClosed A k c)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) :
    ∃ P : Finset G, P.card ≤ 2048*r ∧ Layer d A j (zoom E P) ∧
      16*excess d j (zoom E P) c ≤ 9*excess d j E c := by
  obtain ⟨T,hp,ht⟩ := largest d j E
  have choice : ∃ P : Finset G, P.card ≤ 2048*r ∧ ∃ X ⊆ T, 7*(T.card-2*c) ≤ 8*X.card ∧
      ∀ i ∈ X, Hit d j (2 • E) T P i := by
    by_cases hsmall : T.card ≤ 2*c
    · exact ⟨∅,by simp,∅,empty_subset _,by omega,by simp⟩
    obtain ⟨P,hP,X,hX,hb,hh⟩ :=
      contacts (h.view hp ht) hp.sub h.inside hk hc ha hr hw (lt_of_not_ge hsmall)
    exact ⟨P,hP,X,hX,by omega,hh⟩
  obtain ⟨P,hP,X,hX,hb,hh⟩ := choice
  refine ⟨P,hP,h.mono ?_ ?_,?_⟩
  · have hz := links_zero (zero_mem_nsmul (n:=2) h.zero) P
    rw [zoom,two_nsmul]
    have h1 : E ⊆ 2 • E := by rw [two_nsmul]; exact subset_add_left _ h.zero
    have h0 : 0 ∈ 2 • E + links (2 • E) P := by
      simpa using add_mem_add (zero_mem_nsmul (n:=2) h.zero) hz
    exact (h1.trans (subset_add_left _ hz)).trans (subset_add_left _ h0)
  · have h2 : -(2 • E : Finset G) = 2 • E := by rw [← neg_nsmul,h.sym]
    rw [zoom,← neg_nsmul,neg_add,links_sym h2,h2]
  have hdrop := contract h hp ht hX hh
  unfold excess
  omega

end
end Green27.Constant.Radius
