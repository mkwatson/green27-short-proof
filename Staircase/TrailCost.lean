import Staircase.TrailCancel

/-! The cost of a nonempty prescription on one side of a difference.
The three terms are the multiplicities of the negative copy, the base
record, and the positive copy, in that order. -/
open Finset Filter
namespace Green27.M4.Trail.Cancel

variable {P N V : Type} [Fintype P] [DecidableEq P] [DecidableEq V]

lemma rate [Fintype N] [DecidableEq N] {r : Rank V} {p : P → V} {b e : ℝ} {M A : Finset V} {x y : V}
    {S : Finset P} (hx : Matched r p b e M S x) (hy : Matched r p b e M S y)
    (hm : A ⊆ M) (h1 : r.H {y} = 1) (hb : 0 < b) (he : 0 ≤ e)
    (d : ℝ) (J : Finset (Slot S N)) (hj : J.Nonempty) :
    (d - (1 + (J.toRight.card : ℝ))) + (d - r.H (A ∪ S.image p)) +
        (d - r.H (((keep J).image p) ∪ ({x} ∪ S.image p))) ≤
      3*d - r.H ({x} ∪ S.image p) - r.H ({y} ∪ S.image p) - r.H A -
        (1 - (b + 16*e)) * J.card := by
  have hpos := hx.conditionalRank _ (keep_disjoint J)
  unfold Rank.cond at hpos
  rw [union_comm (S.image p) {x}] at hpos
  have hneg := hy.informationLoss
  have hsub := r.info_left hm (S.image p)
  unfold Rank.info at hneg hsub
  rw [h1] at hneg
  have ht : (1:ℝ) ≤ J.card := by exact_mod_cast card_pos.mpr hj
  have hl := mul_le_mul_of_nonneg_left ht he
  have hu := mul_nonneg hb.le (Nat.cast_nonneg (α:=ℝ) J.toRight.card)
  have hc : ((keep J).card:ℝ) + J.toRight.card = J.card := by exact_mod_cast keep_card J
  have hc' := congrArg (fun z : ℝ => b * z) hc
  linarith only [hpos,hneg,hsub,hl,hu,hc,hc']

variable {k : ℕ} {s : Scale} {T : ℕ → GroupTable k}
  (F : Frame s T) {Z : ∀ i, Finset (F.W i)} (h : Reg s Z F.L F.d F.r)

abbrev val (x : F.V) (i : ℕ) (w : F.W i) := F.L i w x
abbrev coords {I : Type} (p : I → F.V) (i : ℕ) (w : F.W i) (j : I) := F.L i w (p j)
abbrev mask (p : P → F.V) (S : Finset P) (i : ℕ) := proj (coords F p i) S

include h in
theorem neg_cost [Fintype N] [DecidableEq N] {x : F.V} {n : N → F.V}
    (hne : F.Minus x n) (J : Finset N) :
    s.Has (fun i => multiplicity (Z i)
      (fun w => (val F x i w,mask F n J i w))) (F.d - (1 + (J.card:ℝ))) := by
  rw [← hne J]
  refine (h.projection ({x} ∪ J.image n)
    (fun i w => (val F x i w,mask F n J i w)) ?_).2
  refine Eventually.of_forall fun i u _ v _ => ?_
  rw [forall_mem_union]
  simp [val,mask,coords,proj_eq]

include h in
theorem pos_cost (x : F.V) (p : P → F.V) (S J : Finset P) :
    s.Has (fun i => multiplicity (Z i)
      (fun w => (val F x i w,mask F p S i w,mask F p J i w)))
      (F.d - F.r.H (J.image p ∪ ({x} ∪ S.image p))) := by
  refine (h.projection (J.image p ∪ ({x} ∪ S.image p))
    (fun i w => (val F x i w,mask F p S i w,mask F p J i w)) ?_).2
  refine Eventually.of_forall fun i u _ v _ => ?_
  rw [forall_mem_union,forall_mem_union]
  simp [val,mask,coords,proj_eq] <;> tauto

include h in
theorem joint_cost (x y : F.V) (p : P → F.V) (S : Finset P) :
    s.Has (fun i => multiplicity (Z i)
      (fun w => ((val F x i w,val F y i w),mask F p S i w)))
      (F.d - F.r.H (({x} ∪ {y}) ∪ S.image p)) := by
  refine (h.projection (({x} ∪ {y}) ∪ S.image p)
    (fun i w => ((val F x i w,val F y i w),mask F p S i w)) ?_).2
  refine Eventually.of_forall fun i u _ v _ => ?_
  rw [forall_mem_union,forall_mem_union]
  simp [val,mask,coords,proj_eq]

end Green27.M4.Trail.Cancel
