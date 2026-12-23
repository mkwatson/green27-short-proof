import Staircase.TrailRank
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Card

/-! PROVED. Rank inequalities for the scores of position sets in a full-rank list. -/

namespace Green27.M4.Trail
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]
variable (r : Rank V) (L : ι → V) (b : ℝ)

def score (A : Finset V) (J : Finset ι) : ℝ :=
  r.info A (J.image L) - b * (J.card : ℝ)

theorem score_mono {A M : Finset V} (hA : A ⊆ M) (J : Finset ι) :
    score r L b A J ≤ score r L b M J := by
  unfold score
  exact sub_le_sub_right (r.info_left hA _) _

theorem score_pair {A B M : Finset V} (hAB : r.info A B = 0) (hM : A ∪ B ⊆ M)
    (S T : Finset ι) :
    score r L b A S + score r L b B T + b * ((S ∩ T).card : ℝ) ≤
      score r L b M (S ∪ T) := by
  have hi := (r.info_overlap A B (S.image L) (T.image L) hAB).trans (r.info_left hM _)
  rw [← image_union] at hi
  have hcard : ((S ∪ T).card : ℝ) + (S ∩ T).card = (S.card : ℝ) + T.card := by
    exact_mod_cast card_union_add_card_inter S T
  have hpenalty := congrArg (fun x : ℝ => b * x) hcard
  simp only [mul_add] at hpenalty
  unfold score
  linarith only [hi, hpenalty]

private theorem score_eq_cond (hL : ∀ J : Finset ι, r.H (J.image L) = J.card)
    (A : Finset V) (J : Finset ι) :
    score r L b A J = (1 - b) * (J.card : ℝ) - r.cond (J.image L) A := by
  unfold score
  rw [r.info_symm, r.info_eq, hL]
  ring

theorem score_union_increment (hL : ∀ J : Finset ι, r.H (J.image L) = J.card)
    (A : Finset V) {S T : Finset ι} (hST : Disjoint S T) :
    score r L b A (S ∪ T) - score r L b A T =
      (1 - b) * (S.card : ℝ) - r.cond (S.image L) (T.image L ∪ A) := by
  rw [score_eq_cond r L b hL, score_eq_cond r L b hL,
    card_union_of_disjoint hST, Nat.cast_add, image_union, union_comm (S.image L), r.chain]
  ring

theorem score_disjoint_add (hL : ∀ J : Finset ι, r.H (J.image L) = J.card)
    (M : Finset V) {S T : Finset ι} (hST : Disjoint S T) :
    score r L b M S + score r L b M T ≤ score r L b M (S ∪ T) := by
  have h := score_union_increment r L b hL M hST
  have hcond := r.cond_anti (S.image L) (show M ⊆ T.image L ∪ M from subset_union_right)
  rw [score_eq_cond r L b hL M S]
  linarith only [h, hcond]

private theorem sdiff_inter_partition (S B : Finset ι) : (S \ B) ∪ (S ∩ B) = S := by
  ext i
  by_cases hi : i ∈ B <;> simp [hi]

theorem score_clip (hL : ∀ J : Finset ι, r.H (J.image L) = J.card)
    {A M : Finset V} (hAM : A ⊆ M) (S B : Finset ι) :
    score r L b A S - score r L b A (S ∩ B) ≤
      score r L b M (S ∪ B) - score r L b M B := by
  have hdisj : Disjoint (S \ B) B :=
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hi).2 hj)
  have hdisj' : Disjoint (S \ B) (S ∩ B) :=
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)
  have hunion : (S \ B) ∪ B = S ∪ B := by
    ext i
    by_cases hi : i ∈ B <;> simp [hi]
  have hsmall := score_union_increment r L b hL A hdisj'
  have hbig := score_union_increment r L b hL M hdisj
  rw [sdiff_inter_partition] at hsmall
  rw [hunion] at hbig
  have hi : (S ∩ B).image L ⊆ B.image L := image_subset_image inter_subset_right
  have hcond := r.cond_anti ((S \ B).image L) (union_subset_union hi hAM)
  linarith only [hsmall, hbig, hcond]

private theorem info_of_rank_eq {A M Z : Finset V} (hAM : A ⊆ M) (hM : r.H M = r.H A) :
    r.info M Z = r.info A Z := by
  have hc := r.cond_anti Z hAM
  unfold Rank.cond at hc
  rw [union_comm Z M, union_comm Z A, hM] at hc
  have hAZ : r.H (M ∪ Z) = r.H (A ∪ Z) :=
    le_antisymm (by linarith only [hc]) (r.mono (union_subset_union hAM (Subset.refl _)))
  simp only [Rank.info, hM, hAZ]

theorem score_split [Fintype ι] {x y M : Finset V} (B J : Finset ι)
    (hxy : x ∪ y ⊆ M) (hM : r.H M = r.H (x ∪ y))
    (hind : r.info (x ∪ B.image L) (y ∪ (Bᶜ).image L) = 0) :
    score r L b M J = score r L b x (J ∩ B) + score r L b y (J \ B) := by
  let X := (J ∩ B).image L
  let Y := (J \ B).image L
  have hX : X ⊆ B.image L := image_subset_image inter_subset_right
  have hY : Y ⊆ (Bᶜ).image L := image_subset_image
    (fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2)
  have hadd {U W : Finset V} (hU : U ⊆ x ∪ B.image L) (hW : W ⊆ y ∪ (Bᶜ).image L) :
      r.H (U ∪ W) = r.H U + r.H W := by
    have hle := (r.info_left hU W).trans (r.info_right (x ∪ B.image L) hW)
    rw [hind] at hle
    have heq := le_antisymm hle (r.info_nonneg U W)
    unfold Rank.info at heq
    linarith only [heq]
  have hroots : r.H (x ∪ y) = r.H x + r.H y := hadd subset_union_left subset_union_left
  have hparts : r.H (X ∪ Y) = r.H X + r.H Y :=
    hadd (hX.trans subset_union_right) (hY.trans subset_union_right)
  have hjoint : r.H ((x ∪ X) ∪ (y ∪ Y)) = r.H (x ∪ X) + r.H (y ∪ Y) :=
    hadd (union_subset_union (Subset.refl _) hX) (union_subset_union (Subset.refl _) hY)
  have himage : X ∪ Y = J.image L := by
    change (J ∩ B).image L ∪ (J \ B).image L = J.image L
    rw [← image_union, union_comm (J ∩ B), sdiff_inter_partition]
  have hinfo : r.info M (J.image L) = r.info x X + r.info y Y := by
    rw [info_of_rank_eq r hxy hM, ← himage]
    unfold Rank.info
    rw [show (x ∪ y) ∪ (X ∪ Y) = (x ∪ X) ∪ (y ∪ Y) by
      simp only [union_assoc, union_comm, union_left_comm]]
    linarith only [hroots, hparts, hjoint]
  have hdisj : Disjoint (J \ B) (J ∩ B) :=
    disjoint_left.mpr (fun _ hi hj => (mem_sdiff.mp hi).2 (mem_inter.mp hj).2)
  have hnat := card_union_of_disjoint hdisj
  rw [sdiff_inter_partition] at hnat
  have hcard : (J.card : ℝ) = ((J \ B).card : ℝ) + ((J ∩ B).card : ℝ) := by
    exact_mod_cast hnat
  have hpenalty := congrArg (fun t : ℝ => b * t) hcard
  simp only [mul_add] at hpenalty
  unfold score
  change r.info M (J.image L) - b * (J.card : ℝ) = r.info x X - b * ((J ∩ B).card : ℝ) +
    (r.info y Y - b * ((J \ B).card : ℝ))
  linarith only [hinfo, hpenalty]

end Green27.M4.Trail
