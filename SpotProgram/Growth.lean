module
public import SpotProgram.Counterexample
@[expose] public section

/-! Direct checks for the remaining branch. The original nodes form a
Sidon subset of the alphabet. The ambient prime is at most m^141. -/
namespace Spot.Chain
open Finset
open scoped Pointwise Classical
noncomputable section
variable {p m L : ℕ}

def point (p m t : ℕ) : ZMod p := node p m t

lemma point_mem {t : ℕ} (ht : t < m) : point p m t ∈ alphabet p m L := by
  have hb := visit (p:=p) ht (Nat.zero_le (L+1))
  have hz := cast_mem (p:=p) (low_digit (zero_low p m L))
  simpa only [Nat.cast_zero,add_zero,site,alphabet,point] using
    add_mem_add (add_mem_add hb hz) hz

namespace Scale
variable (s : Scale p m L)
include s

theorem node_pairs {a b c d : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) (hd : d < m)
    (he : point p m a + point p m b = point p m c + point p m d) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have read (t : ℕ) : Reads p (width m) (freq m 0) (node p m t)
      (mark m t) (11*unitErr p) :=
    (s.node_reads (by decide : 0 < 13) t).mono (by omega)
  simpa only [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc,
    Nat.mod_eq_of_lt hd] using s.decode (read a) (read b) (read c) (read d) he

lemma big : m ≤ (alphabet p m L).card := by
  suffices (range m).card ≤ (alphabet p m L).card by simpa using this
  refine card_le_card_of_injOn (point p m) (fun _ ht => point_mem (mem_range.mp ht)) ?_
  intro a ha b hb he
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have := s.node_pairs ha' ha' hb' hb' (by rw [he])
  tauto

theorem both :
    m^2 ≤ 9*(alphabet p m L + alphabet p m L).card ∧
    m^2 ≤ 9*(alphabet p m L - alphabet p m L).card := by
  let k := m/2
  let I := range k ×ˢ range k
  have pair {x : ℕ × ℕ} (hx : x ∈ I) : x.1 < k ∧ k ≤ x.2+k ∧ x.2+k < m ∧ x.1 < m := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hx
    have := mem_range.mp h₁
    have := mem_range.mp h₂
    unfold k at *
    omega
  have size : m^2 ≤ 9*I.card := by
    have h : m ≤ 3*k := by have := s.large; unfold k; omega
    rw [card_product,card_range]
    exact (Nat.pow_le_pow_left h 2).trans (le_of_eq (by ring))
  constructor
  · refine size.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
      (fun x => point p m x.1 + point p m (x.2+k)) ?_ ?_))
    · intro x hx
      have h := pair hx
      exact add_mem_add (point_mem h.2.2.2) (point_mem h.2.2.1)
    intro x hx y hy he
    have u := pair hx
    have v := pair hy
    have := s.node_pairs u.2.2.2 u.2.2.1 v.2.2.2 v.2.2.1 he
    apply Prod.ext <;> omega
  refine size.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
    (fun x => point p m x.1 - point p m (x.2+k)) ?_ ?_))
  · intro x hx
    have h := pair hx
    exact sub_mem_sub (point_mem h.2.2.2) (point_mem h.2.2.1)
  intro x hx y hy he
  have u := pair hx
  have v := pair hy
  have he' : point p m x.1 + point p m (y.2+k) = point p m y.1 + point p m (x.2+k) := by
    exact sub_eq_sub_iff_add_eq_add.mp he
  have := s.node_pairs u.2.2.2 v.2.2.1 v.2.2.2 u.2.2.1 he'
  apply Prod.ext <;> omega

open Real in
theorem slow (hp : p ≤ m^141) (k : ℕ) (hk : 1 ≤ k) :
    log ((k • alphabet p m L).card : ℝ) ≤
      564 * √((k:ℝ)*⌈√((alphabet p m L).card:ℝ)⌉₊) := by
  let A := alphabet p m L
  have : NeZero p := ⟨s.ppos.ne'⟩
  have ha : A.Nonempty := card_pos.mp (s.pos.trans_le s.big)
  have hn : 0 < ((k • A).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Finset.Nonempty.nsmul (n:=k) ha))
  have upper : (k • A).card ≤ m^141 := by
    apply le_trans _ hp
    simpa only [ZMod.card] using card_le_univ (k • A)
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr s.pos
  have hlog := log_le_sub_one_of_pos (sqrt_pos.mpr (sqrt_pos.mpr hm))
  rw [log_sqrt (sqrt_nonneg _),log_sqrt hm.le] at hlog
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₁ : √(m:ℝ) ≤ √(A.card:ℝ) := sqrt_le_sqrt (Nat.cast_le.mpr s.big)
  have h₂ : √(A.card:ℝ) ≤ (⌈√(A.card:ℝ)⌉₊:ℝ) := Nat.le_ceil _
  have h₃ := sqrt_le_sqrt ((h₁.trans h₂).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) hk'))
  apply (log_le_log hn (show ((k • A).card : ℝ) ≤ (m:ℝ)^141 by exact_mod_cast upper)).trans
  rw [log_pow]
  change (141:ℕ) * log (m:ℝ) ≤ 564 * √((k:ℝ)*⌈√(A.card:ℝ)⌉₊)
  push_cast
  linarith

end Scale
end
end Spot.Chain
