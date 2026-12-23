module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset

namespace Green27.Constant

variable {L : Type*} [DecidableEq L]

/-- Pay for a finite subset with its own score. No extension can earn
more than the price of the elements added. -/
public theorem select_budget (W : Finset L) (value : Finset L → ℕ) (a b : ℕ) :
    ∃ P ⊆ W, a*P.card ≤ b*value P ∧
      ∀ T ⊆ W, b*(value (P ∪ T) - value P) ≤ a*T.card := by
  let F := W.powerset.filter fun P => a*P.card ≤ b*value P
  have mem (P : Finset L) : P ∈ F ↔ P ⊆ W ∧ a*P.card ≤ b*value P := by simp [F]
  obtain ⟨P,hP,hmax⟩ := F.exists_max_image value ⟨∅,(mem _).mpr ⟨empty_subset _,by simp⟩⟩
  obtain ⟨hsub,hcost⟩ := (mem P).mp hP
  refine ⟨P,hsub,hcost,fun T hT => ?_⟩
  by_contra! h
  have hu := Nat.mul_le_mul_left a (card_union_le P T)
  rw [Nat.mul_add] at hu
  rw [Nat.mul_sub] at h
  have bound : a*(P ∪ T).card ≤ b*value (P ∪ T) := by omega
  have hle := hmax _ ((mem _).mpr ⟨union_subset hsub hT,bound⟩)
  have := Nat.mul_le_mul_left b hle
  omega

private def netCovered (N : ℕ → L → Finset L) (T : Finset (ℕ × L)) (j : ℕ) : Finset L :=
  (T.filter fun a => a.1 ≤ j).biUnion fun a => N a.1 a.2

private def netCenters (T : Finset (ℕ × L)) (j : ℕ) : Finset L :=
  (T.filter fun a => a.1 = j).image Prod.snd

private theorem subset_netCovered (N : ℕ → L → Finset L) {T U : Finset (ℕ × L)}
    (h : T ⊆ U) (j : ℕ) : netCovered N T j ⊆ netCovered N U j := by
  intro u hu
  obtain ⟨a, ha, hAu⟩ := mem_biUnion.mp hu
  exact mem_biUnion.mpr ⟨a, filter_subset_filter _ h ha, hAu⟩

/-- Nested neighborhoods admit a selection with bounded total price and a size
bound on every neighborhood that misses the selection. -/
public theorem score_net [Fintype L] (s : Finset ℕ) (N : ℕ → L → Finset L)
    {m D : ℝ} (hm : 0 < m) (hd : 0 < D) (hc : (Fintype.card L : ℝ) ≤ 3 * m)
    (hN : ∀ j k : ℕ, j ≤ k → ∀ i, N k i ⊆ N j i) (hl : ∀ j ∈ s, 9 ≤ j) :
    ∃ C : ℕ → Finset L, (∑ j ∈ s, ((C j).card : ℝ) / ((2 : ℝ) ^ j) ^ 3) ≤ (3/256) * D ∧
      ∀ i : L, (∃ j ∈ s, ∃ y ∈ C j, ∃ u ∈ N j y, u ∈ N j i) ∨
        ∀ j ∈ s, ((N j i).card : ℝ) * (D * ((2 : ℝ) ^ j) ^ 2) ≤ m := by
  classical
  let R : ℕ → ℝ := fun j => 2 ^ j
  have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  let choices := s ×ˢ (univ : Finset L)
  let reward (T : Finset (ℕ × L)) := ∑ j ∈ s, ((netCovered N T j).card : ℝ) / R j
  let cost (T : Finset (ℕ × L)) := ∑ a ∈ T, 1 / (R a.1) ^ 3
  -- Multiplying the score by D leaves its maximizers unchanged.
  let score (T : Finset (ℕ × L)) := reward T * D - cost T * m
  obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image choices.powerset score
    ⟨∅, mem_powerset.mpr (empty_subset _)⟩
  have hTsub : T ⊆ choices := mem_powerset.mp hT
  have hlevel {a : ℕ × L} (ha : a ∈ T) : a.1 ∈ s := (mem_product.mp (hTsub ha)).1
  have hscore0 : 0 ≤ score T := by
    have h := hmax ∅ (mem_powerset.mpr (empty_subset _))
    simpa [score, reward, cost, netCovered] using h
  have hpaid : cost T * m ≤ reward T * D := sub_nonneg.mp hscore0
  have hgeom : (∑ j ∈ s, 1 / R j) ≤ 1/256 := by
    have hshift : ∑ j ∈ s, 1 / R j =
        (1/512:ℝ) * ∑ i ∈ s.image (fun j => j-9), (1/2:ℝ)^i := by
      rw [sum_image (by
        intro a ha b hb he
        have := hl a ha
        have := hl b hb
        change a-9 = b-9 at he
        omega),mul_sum]
      apply sum_congr rfl
      intro j hj
      unfold R
      rw [one_div_pow,show (2:ℝ)^j = 2^9 * 2^(j-9) by rw [← pow_add,Nat.add_sub_of_le (hl j hj)]]
      ring
    rw [hshift]
    have hsum := (summable_geometric_two.sum_le_tsum
      (s.image fun j => j-9) (fun _ _ => by positivity)).trans_eq tsum_geometric_two
    linarith only [hsum]
  have hreward : reward T ≤ (3/256) * m := by
    calc
      reward T ≤ ∑ j ∈ s, (Fintype.card L : ℝ) * (1 / R j) := by
        apply sum_le_sum
        intro j _
        rw [div_eq_mul_one_div]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast (netCovered N T j).card_le_univ
      _ = (Fintype.card L : ℝ) * (∑ j ∈ s, 1 / R j) := (mul_sum _ _ _).symm
      _ ≤ (Fintype.card L : ℝ) * (1/256) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ (3/256) * m := by linarith
  let C := netCenters T
  have hmemC {j : ℕ} {i : L} (ha : (j, i) ∈ T) : i ∈ C j := by
    exact mem_image.mpr ⟨(j, i), mem_filter.mpr ⟨ha, rfl⟩, rfl⟩
  refine ⟨C, ?_, ?_⟩
  · have hcost : (∑ j ∈ s, ((C j).card : ℝ) / (R j) ^ 3) = cost T := by
      calc
        _ = ∑ j ∈ s, ∑ a ∈ T.filter (fun a => a.1 = j), 1 / (R j) ^ 3 := by
          apply sum_congr rfl
          intro j _
          have hcard : (C j).card = (T.filter (fun a => a.1 = j)).card := by
            apply card_image_of_injOn
            intro a ha b hb hab
            exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
          rw [hcard, sum_const, nsmul_eq_mul, div_eq_mul_one_div]
        _ = cost T := sum_fiberwise_of_maps_to' (g := Prod.fst) (fun _ => hlevel)
          (fun j => 1 / (R j) ^ 3)
    change (∑ j ∈ s, ((C j).card : ℝ) / (R j) ^ 3) ≤ (3/256) * D
    rw [hcost]
    apply le_of_mul_le_mul_right _ hm
    exact hpaid.trans ((mul_le_mul_of_nonneg_right hreward hd.le).trans_eq (by ring))
  · intro i
    by_cases hi : ∃ j ∈ s, ∃ y ∈ C j, ∃ u ∈ N j y, u ∈ N j i
    · exact Or.inl hi
    right
    intro j hj
    change ((N j i).card : ℝ) * (D * (R j) ^ 2) ≤ m
    by_cases hmem : (j, i) ∈ T
    · have hempty : N j i = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨u, hu⟩ =>
          hi ⟨j, hj, i, hmemC hmem, u, hu, hu⟩
      simpa [hempty] using hm.le
    have hdis : Disjoint (N j i) (netCovered N T j) := by
      apply disjoint_left.mpr
      intro u hui hu
      obtain ⟨⟨k, y⟩, hky, huy⟩ := mem_biUnion.mp hu
      obtain ⟨hkT, hkj⟩ := mem_filter.mp hky
      exact hi ⟨k, hlevel hkT, y, hmemC hkT, u, huy, hN k j hkj i hui⟩
    let U := insert (j, i) T
    have hU : U ⊆ choices := by
      intro a ha
      rcases mem_insert.mp ha with rfl | haT
      · exact mem_product.mpr ⟨hj, mem_univ _⟩
      · exact hTsub haT
    have hcover : netCovered N U j = N j i ∪ netCovered N T j := by
      simp [netCovered, U, filter_insert]
    have hmono (k : ℕ) :
        ((netCovered N T k).card : ℝ) / R k ≤ ((netCovered N U k).card : ℝ) / R k := by
      apply div_le_div_of_nonneg_right _ (hR k).le
      exact_mod_cast card_le_card (subset_netCovered N (subset_insert _ _) k)
    have hgain : ((N j i).card : ℝ) / R j ≤ reward U - reward T := by
      have hjgain : ((N j i).card : ℝ) / R j =
          ((netCovered N U j).card : ℝ) / R j - ((netCovered N T j).card : ℝ) / R j := by
        rw [hcover, card_union_of_disjoint hdis, Nat.cast_add, add_div, add_sub_cancel_right]
      rw [hjgain]
      simp only [reward, ← sum_sub_distrib]
      exact Finset.single_le_sum (fun k _ => sub_nonneg.mpr (hmono k)) hj
    have hinc : cost U = cost T + 1 / (R j) ^ 3 := by
      simp only [cost, U, sum_insert hmem, add_comm]
    have hopt := hmax U (mem_powerset.mpr hU)
    change reward U * D - cost U * m ≤ reward T * D - cost T * m at hopt
    rw [hinc, add_mul] at hopt
    have hineq : (((N j i).card : ℝ) / R j) * D ≤ (1 / (R j) ^ 3) * m := by
      have hgain' := mul_le_mul_of_nonneg_right hgain hd.le
      rw [sub_mul] at hgain'
      linarith
    calc
      ((N j i).card : ℝ) * (D * (R j) ^ 2) =
          (((N j i).card : ℝ) / R j * D) * (R j) ^ 3 := by
        field_simp [(hR j).ne']
      _ ≤ ((1 / (R j) ^ 3) * m) * (R j) ^ 3 :=
        mul_le_mul_of_nonneg_right hineq (pow_nonneg (hR j).le _)
      _ = m := by field_simp [(hR j).ne']

end Green27.Constant
