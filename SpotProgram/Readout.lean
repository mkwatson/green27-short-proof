module
public import SpotProgram.Alphabet
@[expose] public section

/-! Each point has a fixed integer representative and a fixed cell.
Only the choice of left or right endpoint may depend on the window. -/
namespace Spot.Chain
open Finset
open scoped Pointwise Classical
noncomputable section
variable {p m L i j x : ℕ}

structure Label (p m : ℕ) (z : ZMod p) where
  y : ℕ
  cast : (y : ZMod p) = z
  t : ℕ
  mem : t < m
  lo : p*t ≤ m*y + p
  hi : m*y ≤ p*t + 4*p
  lost : Finset ℕ
  size : lost.card ≤ 3
  read : ∀ j < 13, j ∉ lost → ∃ a, (a=t ∨ a=t+1) ∧
    Reads p (width m) (freq m j) y (mark m a) (11*unitErr p)

namespace Scale
variable (s : Scale p m L)
include s

lemma jump_reads (hj : j < 13) (hg : j ∉ dimmed m i) :
    Reads p (width m) (freq m j) (jump p m i) 0 (2*unitErr p) := by
  by_cases h : m*2^i*width m ∣ freq m j
  · exact (s.major h).mono (by have := s.freq_le hj; omega)
  have h' : m*freq m j ≤ m*2^i := by
    by_contra hn
    exact hg (mem_filter.mpr ⟨mem_range.mpr hj,h,hn⟩)
  apply Reads.nat 0
  · simp
  simpa using s.minor hj h'

lemma low_reads (hx : x ∈ low p m L) :
    ∃ U : Finset ℕ, U.card ≤ 1 ∧ ∀ j < 13, j ∉ U →
      Reads p (width m) (freq m j) x 0 (2*unitErr p) := by
  rcases mem_insert.mp hx with rfl|h
  · exact ⟨∅,by simp,fun _ _ _ => Reads.nat 0 (by simp) (by simp)⟩
  obtain ⟨i,_,rfl⟩ := mem_steps.mp h
  exact ⟨_,s.dimmed_le i,fun _ hj hg => s.jump_reads hj hg⟩

lemma digit_reads (hx : x ∈ digits p m L) :
    ∃ U : Finset ℕ, U.card ≤ 1 ∧ ∀ j < 13, j ∉ U →
      Reads p (width m) (freq m j) x 0 (3*unitErr p) := by
  rcases mem_union.mp hx with h|h
  · obtain ⟨U,c,r⟩ := s.low_reads h
    exact ⟨U,c,fun j hj hg => (r j hj hg).mono (by omega)⟩
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨U,c,r⟩ := s.low_reads hv
  refine ⟨U,c,fun j hj hg => ?_⟩
  have h₀ : m*2^0*width m ∣ freq m j := by
    rw [pow_zero,mul_one,freq,pow_succ]
    exact mul_dvd_mul_left m (dvd_mul_of_dvd_right (pow_dvd_pow m (by decide : 5 ≤ 10)) _)
  exact (((s.major h₀).mono (s.freq_le hj)).sub (r j hj hg) (low_le hv)).mono (by omega)

lemma label {z : ZMod p} (hz : z ∈ alphabet p m L) : Nonempty (Label p m z) := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hz
  obtain ⟨b,hb,a,ha,rfl⟩ := mem_add.mp hu
  obtain ⟨k,hk,rfl⟩ := mem_reduce.mp hb
  obtain ⟨x,hx,rfl⟩ := mem_reduce.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_reduce.mp hv
  obtain ⟨t,ht,i,hi,rfl⟩ := mem_path.mp hk
  obtain ⟨U,cu,ru⟩ := s.digit_reads hx
  obtain ⟨V,cv,rv⟩ := s.digit_reads hy
  have hb := s.bounds t i
  have h₁ := s.node_bounds t
  have h₂ := s.node_bounds (t+1)
  rw [mul_add,mul_one] at h₂
  have hm := s.many
  have sx := (Nat.mul_le_mul_left m (digit_le hx)).trans s.head.2.le
  have sy := (Nat.mul_le_mul_left m (digit_le hy)).trans s.head.2.le
  have sl := Nat.mul_le_mul_left m hb.1
  have sh := Nat.mul_le_mul_left m hb.2.1
  refine ⟨⟨site p m t i+x+y,by push_cast; rfl,t,ht,?_,?_,dimmed m i ∪ U ∪ V,?_,?_⟩⟩
  · rw [mul_add,mul_add]; omega
  · rw [mul_add,mul_add]; unfold unitErr at h₂; omega
  · have := card_union_le (dimmed m i) U
    have := card_union_le (dimmed m i ∪ U) V
    have := s.dimmed_le i
    omega
  intro j hj hg
  simp only [mem_union,not_or] at hg
  obtain ⟨a,e,h⟩ := s.site_reads t hi hj hg.1.1
  refine ⟨a,e,?_⟩
  have r := (h.add (ru j hj hg.1.2)).add (rv j hj hg.2)
  simp only [add_zero] at r
  exact r.mono (by omega)

lemma decode {x y z w a b c d : ℕ}
    (h₁ : Reads p (width m) (freq m j) x (mark m a) (11*unitErr p))
    (h₂ : Reads p (width m) (freq m j) y (mark m b) (11*unitErr p))
    (h₃ : Reads p (width m) (freq m j) z (mark m c) (11*unitErr p))
    (h₄ : Reads p (width m) (freq m j) w (mark m d) (11*unitErr p))
    (he : (x:ZMod p) + y = z + w) :
    (a%m=c%m ∧ b%m=d%m) ∨ (a%m=d%m ∧ b%m=c%m) := by
  have narrow (u v : ℕ) : mark m u + mark m v < width m := by
    have := s.space u
    have := s.space v
    omega
  apply s.sidon
  apply (h₁.add h₂).agree (h₃.add h₄) (freq_dvd m j) (narrow ..) (narrow ..)
  · have := s.ppos
    unfold unitErr
    omega
  rwa [Nat.cast_add,Nat.cast_add]

end Scale
end
end Spot.Chain
