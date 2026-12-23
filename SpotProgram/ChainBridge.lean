module
public import SpotProgram.Code
@[expose] public section

/-! Join successive coded nodes greedily. Each prefix still reads as the
left node at sufficiently fine frequencies. At coarser frequencies it is
already close enough to the right node. -/
namespace Spot.Chain
open Finset
open scoped Classical
noncomputable section
variable {p m L t i j : ℕ}

def site (p m t : ℕ) : ℕ → ℕ
  | 0 => node p m t
  | i+1 =>
      let x := site p m t i
      if x + jump p m i ≤ node p m (t+1) then x + jump p m i else x

lemma site_step (p m t i : ℕ) : site p m t (i+1) = site p m t i ∨
    site p m t (i+1) = site p m t i + jump p m i := by
  rw [site]; split <;> simp

namespace Scale
variable (s : Scale p m L)
include s

lemma bounds (t i : ℕ) :
    node p m t ≤ site p m t i ∧ site p m t i ≤ node p m (t+1) ∧
    node p m (t+1) < site p m t i + 2*jump p m i := by
  induction i with
  | zero =>
    rw [site]
    exact ⟨le_rfl,(s.node_gap t).1.le,(s.node_gap t).2⟩
  | succ i ih =>
    have := jump_step p m i
    rw [site]; split <;> omega

lemma finish (t : ℕ) : site p m t (L+1) = node p m (t+1) := by
  have h := s.bounds t L
  rw [site]; rw [s.last] at *
  split <;> omega

lemma major (h : m*2^i*width m ∣ freq m j) :
    Reads p (width m) (freq m j) (jump p m i) 0 (freq m j) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨lo,hi⟩ := s.round i
  apply Reads.nat k
  · rw [hk]
    nlinarith only [Nat.mul_le_mul_right (width m*k) lo,Nat.zero_le (m*2^i*width m*k)]
  · rw [hk]
    nlinarith only [Nat.mul_le_mul_right (width m*k) hi.le]

lemma minor (hj : j < 13) (h : m*freq m j ≤ m*2^i) :
    freq m j * jump p m i ≤ 2*unitErr p := by
  have hf := s.freq_le hj
  have hr := (s.round i).2
  have h' := Nat.mul_le_mul_right (jump p m i-1) h
  have he := jump_pos p m i
  rw [Nat.mul_sub,Nat.mul_sub, mul_one,mul_one] at h'
  have h₀ : m*(freq m j*jump p m i - freq m j) ≤ p := by
    rw [Nat.mul_sub,← mul_assoc]
    omega
  have hh := s.narrow h₀
  omega

lemma fine (t : ℕ) (hj : j < 13) (h : m*2^i*width m ∣ freq m j) :
    Reads p (width m) (freq m j) (site p m t i) (mark m t)
      (unitErr p + i * freq m j) := by
  induction i with
  | zero => simpa [site] using s.node_reads hj t
  | succ i ih =>
    have h' : m*2^i*width m ∣ freq m j := dvd_trans
      (mul_dvd_mul_right (mul_dvd_mul_left _ (pow_dvd_pow 2 (Nat.le_succ i))) _) h
    rcases site_step p m t i with he|he
    · rw [he]
      exact (ih h').mono (by rw [add_mul,one_mul]; omega)
    rw [he]
    simpa only [add_mul,one_mul,add_zero,add_assoc] using (ih h').add (s.major h')

lemma site_reads (t : ℕ) (hi : i ≤ L+1) (hj : j < 13) (hg : j ∉ dimmed m i) :
    ∃ a, (a=t ∨ a=t+1) ∧
      Reads p (width m) (freq m j) (site p m t i) (mark m a) (5*unitErr p) := by
  by_cases h : m*2^i*width m ∣ freq m j
  · refine ⟨t,Or.inl rfl,(s.fine t hj h).mono ?_⟩
    have := (Nat.mul_le_mul_right (freq m j) (hi.trans (Nat.le_succ _))).trans (s.capacity hj)
    omega
  have h' : m*freq m j ≤ m*2^i := by
    by_contra hn
    exact hg (mem_filter.mpr ⟨mem_range.mpr hj,h,hn⟩)
  obtain ⟨_,hy,hr⟩ := s.bounds t i
  have h₁ := Nat.mul_le_mul_left (freq m j) hr.le
  rw [mul_add,mul_left_comm (freq m j) 2] at h₁
  have h₂ := s.minor hj h'
  refine ⟨t+1,Or.inr rfl,?_⟩
  exact ((s.node_reads hj (t+1)).close (D:=4*unitErr p) hy (by omega)).mono (by omega)

end Scale
end
end Spot.Chain
