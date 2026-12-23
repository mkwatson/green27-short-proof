module
public import SpotProgram.Blueprint
@[expose] public section

namespace Spot.Chain
open Finset
noncomputable section

/-- m cells, L+1 permitted jump sizes. -/
structure Scale (p m L : ℕ) : Prop where
  large : 10000 ≤ m
  dyad : ∃ r : ℕ, m = 2^r
  room : 10000 * (L+2) * m^131 ≤ p
  top : p ≤ m*2^L

def jump (p m i : ℕ) := (p-1)/(m*2^i)+1
def radix (m : ℕ) := m^10
def width (m : ℕ) := m^5
def freq (m j : ℕ) := m * radix m ^ (j+1)
def unitErr (p : ℕ) := p/1000

variable {p m L i j : ℕ}

lemma jump_pos (p m i) : 0 < jump p m i := Nat.succ_pos _

lemma jump_step (p m i : ℕ) :
    jump p m i = 2*jump p m (i+1) ∨ jump p m i + 1 = 2*jump p m (i+1) := by
  unfold jump
  rw [pow_succ,← mul_assoc,← Nat.div_div_eq_div_mul (p-1) (m*2^i) 2]
  omega

lemma jump_le (p m i) : jump p m i ≤ jump p m 0 := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => have := jump_step p m i; omega

namespace Scale
variable (s : Scale p m L)
include s

lemma pos : 0 < m := by have := s.large; omega
lemma many : 10000*m ≤ p := by
  calc
    10000*m ≤ 10000*(L+2)*m^131 := Nat.mul_le_mul (by omega)
      (by simpa using Nat.pow_le_pow_right s.pos (show 1 ≤ 131 by decide))
    _ ≤ p := s.room

lemma ppos : 0 < p := by have := s.pos; have := s.many; omega

lemma round (i : ℕ) : p ≤ m*2^i*jump p m i ∧ m*2^i*jump p m i < p + m*2^i := by
  have hm : 0 < m*2^i := Nat.mul_pos s.pos (by positivity)
  have ha := Nat.div_mul_le_self (p-1) (m*2^i)
  have hb := Nat.lt_div_mul_add (a:=p-1) hm
  rw [Nat.mul_comm ((p-1)/(m*2^i))] at ha hb
  unfold jump
  rw [mul_add,mul_one]
  have := s.ppos
  omega

lemma head : p ≤ m*jump p m 0 ∧ m*jump p m 0 < p+m := by simpa using s.round 0

lemma tiny : 100 * jump p m 0 < p := by
  have h := Nat.mul_le_mul_right (jump p m 0) s.large
  have := s.head
  have := s.many
  have := s.ppos
  omega

lemma last : jump p m L = 1 := by
  have hp := s.ppos
  have hh := s.top
  unfold jump
  rw [Nat.div_eq_of_lt (show p-1 < m*2^L by omega)]

lemma capacity (hj : j < 13) : (L+2)*freq m j ≤ unitErr p := by
  have h : freq m j ≤ m^131 := by
    rw [freq,radix,← pow_mul,← pow_succ']
    exact Nat.pow_le_pow_right s.pos (by omega)
  have h' := Nat.mul_le_mul_left (10000*(L+2)) h
  rw [mul_assoc] at h'
  have := s.room
  unfold unitErr
  omega

lemma freq_le (hj : j < 13) : freq m j ≤ unitErr p :=
  (Nat.le_mul_of_pos_left _ (by omega : 0 < L+2)).trans (s.capacity hj)

lemma narrow {x : ℕ} (hx : m*x ≤ p) : x ≤ unitErr p := by
  have := Nat.mul_le_mul_right x s.large
  unfold unitErr
  omega

end Scale

/-- The transition index i can obscure only one of the thirteen windows. -/
def dimmed (m i : ℕ) :=
  (range 13).filter fun j => ¬ m*2^i*width m ∣ freq m j ∧ ¬ m*freq m j ≤ m*2^i

lemma Scale.dimmed_le (s : Scale p m L) (i : ℕ) : (dimmed m i).card ≤ 1 := by
  obtain ⟨r,hr⟩ := s.dyad
  have sep {j k : ℕ} (hj : j ∈ dimmed m i) (hk : k ∈ dimmed m i) (hlt : j < k) :
      False := by
    have lo := (mem_filter.mp hj).2.2
    have hi := (mem_filter.mp hk).2.1
    simp only [freq,radix,width,hr,← pow_mul,← pow_add] at lo hi
    have h₁ : i < r + r*10*(j+1) := by
      by_contra! h
      exact lo (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    apply hi
    apply pow_dvd_pow
    have : r*10*(j+1) ≤ r*10*k := Nat.mul_le_mul_left _ hlt
    rw [Nat.mul_add (r*10) k]
    omega
  apply card_le_one.mpr
  intro j hj k hk
  rcases lt_trichotomy j k with h|h|h
  · exact (sep hj hk h).elim
  · exact h
  exact (sep hk hj h).elim

lemma freq_dvd (m j : ℕ) : width m ∣ freq m j := by
  have h : width m ∣ radix m := pow_dvd_pow m (by decide : 5 ≤ 10)
  rw [freq,pow_succ]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h _) _

end
end Spot.Chain
