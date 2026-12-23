module

public import SpotProgram.Constant.ScoreNet
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Green27.Constant
open Finset

/-- A single optimization pays for two choices. An item scores once per
possible last mark up to r, and earns r more when no further mark is needed. -/
theorem score_pins {G : Type*} [DecidableEq G] (W B : Finset G) (r : ℕ)
    (hr : 0 < r) (hW : W.card ≤ r^2) (hB : B ⊆ W)
    (paid : Finset G → G → Prop)
    (hm : ∀ ⦃P Q : Finset G⦄, P ⊆ Q → ∀ x, paid P x → paid Q x)
    (hpair : ∀ i ∈ B, ∃ S ⊆ B, 63*B.card ≤ 64*S.card ∧ ∀ j ∈ S, ∃ v ∈ W, ∀ P : Finset G, v ∈ P → (i ∈ P → paid P j) ∧ (j ∈ P → paid P i)) :
    ∃ P ⊆ W, P.card ≤ 2048*r ∧ ∃ X ⊆ B, 7*B.card ≤ 8*X.card ∧ ∀ i ∈ X, paid P i := by
  classical
  by_cases hEmpty : B = ∅
  · exact ⟨∅, empty_subset _, by simp, ∅, empty_subset _, by simp [hEmpty], by simp⟩
  let a := B.card
  have ha : 0 < a := card_pos.mpr (nonempty_of_ne_empty hEmpty)
  let Ready (P : Finset G) (i : G) := W.filter fun v => paid (insert v P) i
  let score (P : Finset G) (i : G) := min r (Ready P i).card + if paid P i then r else 0
  let total (P : Finset G) := ∑ i ∈ B, score P i
  have ready_mono {P Q : Finset G} (hPQ : P ⊆ Q) (i : G) : Ready P i ⊆ Ready Q i := by
    intro v hv
    obtain ⟨hvW, hvP⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hvW, hm (insert_subset_insert v hPQ) i hvP⟩
  have score_mono {P Q : Finset G} (hPQ : P ⊆ Q) (i : G) : score P i ≤ score Q i := by
    apply Nat.add_le_add (min_le_min_left r (card_le_card (ready_mono hPQ i)))
    by_cases hp : paid P i
    · simp [hp, hm hPQ i hp]
    · simp [hp]
  have total_bound (Q : Finset G) : total Q ≤ a * (2*r) := by
    calc
      total Q ≤ ∑ _i ∈ B, 2*r := sum_le_sum fun i _ => by
        have hb := min_le_left r (Ready Q i).card
        by_cases hi : paid Q i <;> simp only [score, hi, ite_true, ite_false] <;> omega
      _ = _ := by simp [a]
  obtain ⟨P,hPW,hbudget,budget⟩ := select_budget W total a 1024
  have hsize : P.card ≤ 2048*r := by
    apply Nat.le_of_mul_le_mul_left _ ha
    calc
      a*P.card ≤ 1024*total P := hbudget
      _ ≤ 1024*(a*(2*r)) := Nat.mul_le_mul_left _ (total_bound P)
      _ = a*(2048*r) := by ring
  let gain (Q : Finset G) (i : G) := score Q i - score P i
  have total_gain {Q : Finset G} (hPQ : P ⊆ Q) :
      total Q - total P = ∑ i ∈ B, gain Q i :=
    (sum_tsub_distrib B (fun i _ => score_mono hPQ i)).symm
  let U := B.filter fun i => ¬ paid P i
  let X := B.filter fun i => paid P i
  have hUB : U ⊆ B := filter_subset _ _
  have hXB : X ⊆ B := filter_subset _ _
  have supply (T : Finset G) (hTW : T ⊆ W) (Y : Finset G) (hYU : Y ⊆ U)
      (hY : ∀ i ∈ Y, paid (P ∪ T) i) : 1024*r*Y.card ≤ a*T.card := by
    have hgain : ∀ i ∈ Y, r ≤ gain (P ∪ T) i := by
      intro i hi
      have hp : ¬ paid P i := (mem_filter.mp (hYU hi)).2
      have hready := min_le_min_left r
        (card_le_card (ready_mono (show P ⊆ P ∪ T from subset_union_left) i))
      simp only [gain, score, hp, hY i hi, ite_false, ite_true, add_zero]
      omega
    have hsum : r*Y.card ≤ ∑ i ∈ B, gain (P ∪ T) i := by
      calc
        r*Y.card = ∑ _i ∈ Y, r := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ Y, gain (P ∪ T) i := sum_le_sum hgain
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hYU.trans hUB) fun _ _ _ => Nat.zero_le _
    have h := budget T hTW
    rw [total_gain subset_union_left] at h
    calc
      1024*r*Y.card = 1024*(r*Y.card) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left 1024 hsum).trans h
  have union_single (v : G) : P ∪ {v} = insert v P := by
    ext i
    simp
  have column (v : G) (hv : v ∈ W) :
      1024*r*(U.filter fun i => v ∈ Ready P i).card ≤ a := by
    let Y := U.filter fun i => v ∈ Ready P i
    have hy : ∀ i ∈ Y, paid (P ∪ {v}) i := by
      intro i hi
      rw [union_single]
      have hv' : v ∈ Ready P i := (mem_filter.mp hi).2
      exact (mem_filter.mp hv').2
    simpa using supply {v} (singleton_subset_iff.mpr hv) Y (filter_subset _ _) hy
  have double_count : (∑ i ∈ U, (Ready P i).card) =
      ∑ v ∈ W, (U.filter fun i => v ∈ Ready P i).card := by
    calc
      (∑ i ∈ U, (Ready P i).card) =
          ∑ i ∈ U, (W.bipartiteAbove (fun i v => v ∈ Ready P i) i).card := by
        apply sum_congr rfl
        intro i _
        congr 1
        ext v
        exact ⟨fun h => (mem_bipartiteAbove _).mpr ⟨(mem_filter.mp h).1, h⟩,
          fun h => ((mem_bipartiteAbove _).mp h).2⟩
      _ = _ := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=U) (t:=W) (fun i v => v ∈ Ready P i)
  have ready_budget : (1024*r)*(∑ i ∈ U, (Ready P i).card) ≤ a*r^2 := by
    rw [double_count, mul_sum]
    calc
      _ ≤ ∑ _v ∈ W, a := sum_le_sum column
      _ = a*W.card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left a hW
  let H := U.filter fun i => r ≤ (Ready P i).card
  let L := U.filter fun i => (Ready P i).card < r
  have hH : 1024*H.card ≤ a := by
    have hsum : r*H.card ≤ ∑ i ∈ U, (Ready P i).card := by
      calc
        r*H.card = ∑ _i ∈ H, r := by simp [Nat.mul_comm]
        _ ≤ ∑ i ∈ H, (Ready P i).card := sum_le_sum fun _ hi => (mem_filter.mp hi).2
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hr 2)
    calc
      1024*H.card*r^2 = (1024*r)*(r*H.card) := by ring
      _ ≤ _ := (Nat.mul_le_mul_left (1024*r) hsum).trans ready_budget
  by_cases hX : 7*a ≤ 8*X.card
  · exact ⟨P, hPW, hsize, X, hXB, hX, fun _ hi => (mem_filter.mp hi).2⟩
  exfalso
  have partition_B : X.card + U.card = a := card_filter_add_card_filter_not _
  have partition_U : H.card + L.card = U.card := by
    simpa only [H, L, not_le] using
      (card_filter_add_card_filter_not (s := U) (fun i => r ≤ (Ready P i).card))
  have hL : a ≤ 16*L.card := by omega
  have row (i : G) (hi : i ∈ L) : a ≤ 16*(∑ j ∈ B, gain (insert j P) i) := by
    have hiU : i ∈ U := (mem_filter.mp hi).1
    have hiB : i ∈ B := hUB hiU
    have hsmall : (Ready P i).card < r := (mem_filter.mp hi).2
    obtain ⟨S, hSB, hSsize, hS⟩ := hpair i hiB
    let T := insert i (Ready P i)
    have hTW : T ⊆ W := insert_subset (hB hiB) (filter_subset _ _)
    have hTsize : T.card ≤ r := (card_insert_le i (Ready P i)).trans (by omega)
    let Z := U.filter fun j => paid (P ∪ T) j
    have hZ : 1024*Z.card ≤ a := by
      apply Nat.le_of_mul_le_mul_right _ hr
      calc
        1024*Z.card*r = 1024*r*Z.card := by ring
        _ ≤ a*T.card := supply T hTW Z (filter_subset _ _) fun _ hj => (mem_filter.mp hj).2
        _ ≤ _ := Nat.mul_le_mul_left a hTsize
    let Y := S.filter fun j => ¬ paid (P ∪ T) j
    have hYB : Y ⊆ B := (filter_subset _ _).trans hSB
    have hScov : S ⊆ Y ∪ (X ∪ Z) := by
      intro j hj
      by_cases hp : paid P j
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hSB hj, hp⟩))
      by_cases ht : paid (P ∪ T) j
      · have hju : j ∈ U := mem_filter.mpr ⟨hSB hj, hp⟩
        exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hju, ht⟩))
      · exact mem_union_left _ (mem_filter.mpr ⟨hj, ht⟩)
    have hScard : S.card ≤ Y.card + (X.card + Z.card) :=
      (card_le_card hScov).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _))
    change 63*a ≤ 64*S.card at hSsize
    have hY : a ≤ 16*Y.card := by omega
    have hgain (j : G) (hj : j ∈ Y) : 1 ≤ gain (insert j P) i := by
      obtain ⟨hjS, hjfalse⟩ := mem_filter.mp hj
      obtain ⟨v, hvW, hpartner⟩ := hS j hjS
      have hv : v ∉ Ready P i := by
        intro hv'
        have hvT : v ∈ T := mem_insert_of_mem hv'
        have hiT : i ∈ T := mem_insert_self _ _
        exact hjfalse ((hpartner (P ∪ T) (mem_union_right _ hvT)).1 (mem_union_right _ hiT))
      have hvnew : v ∈ Ready (insert j P) i := by
        apply mem_filter.mpr
        exact ⟨hvW, (hpartner _ (mem_insert_self _ _)).2 (mem_insert_of_mem (mem_insert_self _ _))⟩
      have hg := card_le_card (insert_subset hvnew (ready_mono (subset_insert _ _) i))
      rw [card_insert_of_notMem hv] at hg
      have hf : score P i = (Ready P i).card := by
        have hnot : ¬ paid P i := (mem_filter.mp hiU).2
        simp [score, hnot, min_eq_right hsmall.le]
      have hg' : (Ready P i).card + 1 ≤ min r (Ready (insert j P) i).card :=
        le_min (by omega) hg
      have hs : min r (Ready (insert j P) i).card ≤ score (insert j P) i := Nat.le_add_right _ _
      dsimp only [gain]
      omega
    have hySum : Y.card ≤ ∑ j ∈ B, gain (insert j P) i := by
      calc
        Y.card = ∑ _j ∈ Y, 1 := card_eq_sum_ones _
        _ ≤ ∑ j ∈ Y, gain (insert j P) i := sum_le_sum hgain
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hYB fun _ _ _ => Nat.zero_le _
    exact hY.trans (Nat.mul_le_mul_left 16 hySum)
  let allGains := ∑ j ∈ B, ∑ i ∈ B, gain (insert j P) i
  have upper : 1024*allGains ≤ a*a := by
    change 1024*(∑ j ∈ B, ∑ i ∈ B, gain (insert j P) i) ≤ a*a
    rw [mul_sum]
    calc
      _ ≤ ∑ _j ∈ B, a := sum_le_sum fun j hj => by
        have h := budget {j} (singleton_subset_iff.mpr (hB hj))
        rw [union_single, total_gain (subset_insert _ _), card_singleton, Nat.mul_one] at h
        exact h
      _ = _ := by simp [a]
  have hrowSum : a*L.card ≤ 16*allGains := by
    calc
      a*L.card = ∑ _i ∈ L, a := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ L, 16*(∑ j ∈ B, gain (insert j P) i) := sum_le_sum row
      _ ≤ ∑ i ∈ B, 16*(∑ j ∈ B, gain (insert j P) i) :=
        sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans hUB) fun _ _ _ => Nat.zero_le _
      _ = _ := by
        change (∑ i ∈ B, 16*(∑ j ∈ B, gain (insert j P) i)) =
          16*(∑ j ∈ B, ∑ i ∈ B, gain (insert j P) i)
        rw [← mul_sum, sum_comm (s := B) (t := B)]
  have lower : a*a ≤ 256*allGains := by
    calc
      a*a ≤ a*(16*L.card) := Nat.mul_le_mul_left a hL
      _ = 16*(a*L.card) := by ring
      _ ≤ 16*(16*allGains) := Nat.mul_le_mul_left _ hrowSum
      _ = _ := by omega
  have hpos : 0 < a*a := Nat.mul_pos ha ha
  omega

end Green27.Constant
