module

public import SpotProgram.Statement
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

@[expose] public section

/-! The signed binary quotient alphabet. The halving chain furnishes a
replacement for each double, and the positive quotients are lacunary. -/
namespace Spot.Inverse
open Finset
open scoped Pointwise

def Q (p : ℕ) : Finset ℕ :=
  ((range (Nat.log 2 p + 1)).erase 0).image (fun i => p / 2^i)

def pos (p : ℕ) := (Q p).image (Nat.cast : ℕ → ZMod p)

end Spot.Inverse

namespace Spot.Inverse.Binary
open Finset
open scoped Pointwise

def seed (p : ℕ) : Finset (ZMod p) := insert 0 (pos p ∪ -pos p)

variable {p : ℕ}

lemma zero_mem (p : ℕ) : (0 : ZMod p) ∈ seed p := mem_insert_self _ _

private lemma pos_mem {i : ℕ} (hi : 0 < i) (hl : i ≤ Nat.log 2 p) :
    ((p / 2^i : ℕ) : ZMod p) ∈ pos p :=
  mem_image.mpr ⟨_, mem_image.mpr ⟨i, mem_erase.mpr ⟨hi.ne', mem_range.mpr (by omega)⟩,
    rfl⟩, rfl⟩

lemma card_le (p : ℕ) : (seed p).card ≤ 2*(Nat.log 2 p+1) := by
  have h : (pos p).card ≤ Nat.log 2 p := card_image_le.trans (card_image_le.trans (by
    rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos _)), card_range]
    omega))
  have b := (card_insert_le 0 (pos p ∪ -pos p)).trans (Nat.succ_le_succ (card_union_le _ _))
  rw [card_neg] at b
  unfold seed
  omega

lemma double_injective (hp : p.Prime) (hp3 : 3 ≤ p) (x y : ZMod p)
    (e : x+x = y+y) : x = y := by
  letI : Fact p.Prime := ⟨hp⟩
  have h : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using hz)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) hd
  apply mul_left_cancel₀ h
  simpa only [two_mul] using e

lemma neg_mem {x : ZMod p} (hx : x ∈ seed p) : -x ∈ seed p := by
  simp only [seed, mem_insert, mem_union, mem_neg', neg_neg, neg_eq_zero] at hx ⊢
  tauto

lemma balanced (hp : 3 ≤ p) :
    ∀ x ∈ seed p, ∃ y ∈ seed p, ∃ z ∈ seed p, x+x = y+z ∧ y ≠ x := by
  haveI : Fact (1 < p) := ⟨by omega⟩
  have hp0 : p ≠ 0 := by omega
  have lpos : 0 < Nat.log 2 p :=
    (Nat.le_log_iff_pow_le (by decide : 1 < (2 : ℕ)) hp0).mpr (by omega : 2^1 ≤ p)
  have htop : p / 2^(Nat.log 2 p) = 1 := by
    have pos : 0 < 2^(Nat.log 2 p) := by positivity
    apply Nat.le_antisymm
    · apply Nat.lt_succ_iff.mp
      apply (Nat.div_lt_iff_lt_mul pos).mpr
      simpa only [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
    · exact (Nat.le_div_iff_mul_le pos).mpr (by simpa only [one_mul] using Nat.pow_log_le_self 2 hp0)
  have one : (1 : ZMod p) ∈ pos p := by
    simpa [htop] using pos_mem (p := p) lpos le_rfl
  have positive (x : ZMod p) (hx : x ∈ pos p) :
      ∃ y ∈ seed p, ∃ z ∈ seed p, x+x = y+z ∧ y ≠ x := by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    obtain ⟨hi0, hil⟩ := mem_erase.mp hi
    obtain _|i := i
    · contradiction
    let q := p / 2^i
    have low : 2 ≤ q := (Nat.le_div_iff_mul_le (by positivity)).mpr (by
      rw [mul_comm, ← pow_succ]
      exact (Nat.pow_le_pow_right (by decide) (show i+1 ≤ Nat.log 2 p by
        simpa using Nat.lt_succ_iff.mp (mem_range.mp hil))).trans
        (Nat.pow_log_le_self _ (by omega)))
    have eq : p / 2^(i+1) = q / 2 := by rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have qmem : (q : ZMod p) ∈ seed p := by
      by_cases he : i = 0
      · simpa [q, he] using zero_mem p
      exact mem_insert_of_mem (mem_union_left _ (pos_mem (Nat.pos_of_ne_zero he)
        (by have := mem_range.mp hil; omega)))
    have zmem : -((q%2 : ℕ) : ZMod p) ∈ seed p := by
      apply neg_mem
      rcases (show q%2 = 0 ∨ q%2 = 1 by omega) with h|h
      · simpa [h] using zero_mem p
      simpa [h, seed] using (mem_insert_of_mem (mem_union_left (-pos p) one) :
        (1 : ZMod p) ∈ seed p)
    have qle : q ≤ p := Nat.div_le_self _ _
    refine ⟨q, qmem, _, zmem, ?_, ?_⟩
    · rw [eq, ← sub_eq_add_neg, eq_sub_iff_add_eq, ← Nat.cast_add, ← Nat.cast_add]
      exact congrArg (Nat.cast : ℕ → ZMod p) (by omega)
    · intro e
      rw [eq, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show q/2 < p by omega)] at e
      rcases qle.eq_or_lt with h|h
      · rw [h, Nat.mod_self] at e
        omega
      · rw [Nat.mod_eq_of_lt h] at e
        omega
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · have member : (1 : ZMod p) ∈ seed p := mem_insert_of_mem (mem_union_left _ one)
    exact ⟨1, member, -1, neg_mem member, by simp, one_ne_zero⟩
  rcases mem_union.mp hx with hx|hx
  · exact positive x hx
  obtain ⟨y, hy, rfl⟩ := mem_neg.mp hx
  obtain ⟨u, hu, v, hv, e, ne⟩ := positive y hy
  exact ⟨-u, neg_mem hu, -v, neg_mem hv, by rw [← neg_add, ← neg_add, e],
    fun h => ne (neg_injective h)⟩

end Spot.Inverse.Binary
