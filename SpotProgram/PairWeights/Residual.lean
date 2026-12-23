module

public import SpotProgram.PairWeights.ScaleWindow
public import SpotProgram.PairWeights.ColorScale
public import SpotProgram.PairWeights.CappedSum

@[expose] public section

/-! # Trimming a finite family with capped sums -/

namespace Green27.PairWeights

open Finset

/-- Delete the exceptional set and charge the remaining deletions to one
capped sum. Every intersection with the retained set has size at most the cap. -/
theorem residual_count {L : Type*} [DecidableEq L] {t n J : ℕ}
    (reg : Window n t J) (hj : 10 ≤ J) (I : Finset L) (i : L)
    (X : Finset L) (hX : 64*X.card ≤ I.card)
    (A : L → Finset L) (hA : ∀ u, (A u \ X).card ≤ degreeCut n)
    (U : ℕ → Finset L)
    (hU : ∀ j ∈ Ico J (top n), ∀ u,
      Color.cap (K n) t (2^j) ≤ (A u).card → u ∈ U j)
    (hsmall : ∀ j ∈ Ico J (top n),
      ((U j).card : ℝ) * (density (K n) t * ((2 : ℝ)^j)^2) ≤ I.card) :
    ∃ Y ⊆ I.erase i, 32*((I.erase i).card - Y.card) ≤ I.card ∧
      (∀ y ∈ Y, y ∉ X) ∧ (∀ u, (Y ∩ A u).card ≤ Color.cap (K n) t (2^J)) := by
  classical
  let D := density (K n) t
  let f (u : L) : ℝ := (A u).card
  let W (u : L) := A u \ X
  have ht : 0 < t := reg.tpos
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hd : 0 < D := (Nat.cast_pos.mpr (K_pos reg.positive)).trans_le reg.k_le_d
  have near : ∀ j ∈ Ico J (top n), ∀ u, D*(2:ℝ)^j < f u → u ∈ U j := by
    intro j h u hg
    apply hU j h
    change 2^j*(K n)^2 / t + 1 ≤ (A u).card
    apply (Nat.div_lt_iff_lt_mul ht).mpr
    have he : (2:ℝ)^j*(K n:ℝ)^2 / t < ((A u).card:ℝ) :=
      (show (2:ℝ)^j*(K n:ℝ)^2 / t = D*(2:ℝ)^j by unfold D density; ring).trans_lt hg
    exact_mod_cast (div_lt_iff₀ ht').mp he
  have htop : (degreeCut n:ℝ) ≤ D*(2:ℝ)^(top n) := by
    rw [mul_comm]
    exact (show (degreeCut n:ℝ) ≤ (2:ℝ)^(top n)*K n by exact_mod_cast reg.cut).trans
      (mul_le_mul_of_nonneg_left reg.k_le_d (by positivity))
  have hw (u : L) : ((W u).card:ℝ) ≤ min (f u) (D*(2:ℝ)^(top n)) := by
    have hf : ((W u).card:ℝ) ≤ f u := Nat.cast_le.mpr (card_le_card sdiff_subset)
    refine le_min hf ?_
    exact (Nat.cast_le.mpr (hA u)).trans htop
  let Z := (U J).biUnion W
  have hcount : (Z.card:ℝ) ≤ 3*(I.card:ℝ) / (2:ℝ)^J := by
    have h := card_biUnion_le (s := U J) (t := W)
    apply (Nat.cast_le (α:=ℝ) |>.mpr h).trans
    rw [Nat.cast_sum]
    exact (sum_le_sum fun u _ => hw u).trans
      (capped_sum reg.j_lt hd (Nat.cast_nonneg _) f U hsmall near)
  have hq : (1024:ℝ) ≤ (2:ℝ)^J :=
    (show (1024:ℝ) ≤ 2^10 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hj)
  have hdiff : (Z.card:ℝ) * (2:ℝ)^J ≤ 3*I.card :=
    (le_div_iff₀ (by positivity)).mp hcount
  let B := X ∪ Z
  have hr : 64*(X.card:ℝ) ≤ I.card := by exact_mod_cast hX
  have hs : (B.card:ℝ) ≤ (X.card:ℝ) + Z.card := by exact_mod_cast card_union_le X Z
  have h : 32*(B.card:ℝ) ≤ I.card := by
    linarith only [hr,hs,hdiff,Nat.cast_nonneg (α:=ℝ) I.card,
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg Z.card)]
  have hB : 32*B.card ≤ I.card := by exact_mod_cast h
  let Y := (I.erase i) \ B
  have hloss : (I.erase i).card - Y.card ≤ B.card := by
    have hb : (I.erase i).card ≤ Y.card + B.card := card_le_card_sdiff_add_card
    omega
  have hav (y : L) (hy : y ∈ Y) : y ∉ X := fun hx =>
    (mem_sdiff.mp hy).2 (mem_union_left _ hx)
  refine ⟨Y,sdiff_subset,(Nat.mul_le_mul_left 32 hloss).trans hB,hav,?_⟩
  intro u
  by_cases hu : u ∈ U J
  · have he : Y ∩ A u = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨hy,ha⟩ := mem_inter.mp hy
      exact (mem_sdiff.mp hy).2
        (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨ha,hav y hy⟩⟩))
    simp [he]
  have hcap : (A u).card < Color.cap (K n) t (2^J) :=
    lt_of_not_ge fun hc => hu (hU J (mem_Ico.mpr ⟨le_rfl,reg.j_lt⟩) u hc)
  exact (card_le_card inter_subset_right).trans hcap.le

end Green27.PairWeights
