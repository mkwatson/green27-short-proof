module
public import SpotProgram.Nus
public import SpotProgram.Cut
@[expose] public section

/-! There is no constant in the Blueprint RANK′ statement. -/
namespace Spot.Chain
open Finset Filter
open scoped Pointwise Topology
noncomputable section

lemma grow (B : ℕ) : ∃ r : ℕ, 0 < r ∧ B*(140*r+2)^9 < 2^r := by
  let M := (B+1)*142^9
  have hm : 0 < (M:ℝ) := by unfold M; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 9 (by norm_num : (1:ℝ) < 2)
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (one_div_pos.mpr hm)))).exists
  change (r:ℝ)^9 / 2^r < 1/(M:ℝ) at h
  rw [div_lt_div_iff₀ (by positivity) hm,one_mul,mul_comm] at h
  have h' : M*r^9 < 2^r := by exact_mod_cast h
  refine ⟨r,hr,lt_of_le_of_lt ?_ h'⟩
  unfold M
  rw [mul_assoc,← mul_pow]
  exact Nat.mul_le_mul (Nat.le_succ B) (Nat.pow_le_pow_left (by omega) _)

theorem parameters (B : ℕ) :
    ∃ r p : ℕ, 0 < r ∧ p.Prime ∧ Scale p (2^r) (140*r) ∧
      (2^r)^140 < p ∧ B*(140*r+2)^9 < 2^r := by
  obtain ⟨r,hr,hg⟩ := grow (B+10000)
  let m := 2^r
  let L := 140*r
  change (B+10000)*(L+2)^9 < m at hg
  have h₁ : 10000*(L+2) < m :=
    lt_of_le_of_lt (Nat.mul_le_mul (by omega : 10000 ≤ B+10000)
      (by simpa using Nat.pow_le_pow_right (by omega : 0 < L+2) (show 1 ≤ 9 by decide))) hg
  have hm : 10000 ≤ m := by omega
  obtain ⟨p,hp,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (m^140) (pow_ne_zero _ (by omega))
  have hL : 2^L = m^140 := by rw [show L=r*140 by unfold L; omega,pow_mul]
  refine ⟨r,p,hr,hp,⟨hm,⟨r,rfl⟩,?_,?_⟩,lo,
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hg⟩
  · calc
      10000*(L+2)*m^131 ≤ m*m^131 := Nat.mul_le_mul_right _ h₁.le
      _ ≤ m^140 := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ p := lo.le
  · change p ≤ m*2^L
    rw [hL]
    exact hi.trans (Nat.mul_le_mul_right _ (by omega))

lemma ratio {N m L b : ℕ} (hn : N ≤ 4*m*(L+2)^3)
    (h : 4*b^2*(L+2)^9 < m) : (b:ℝ)*Real.sqrt N < m := by
  have hl : (L+2)^3 ≤ (L+2)^9 := Nat.pow_le_pow_right (by omega) (by decide)
  have hs : b^2*N < m^2 := calc
    b^2*N ≤ b^2*(4*m*(L+2)^3) := Nat.mul_le_mul_left _ hn
    _ = m*(4*b^2*(L+2)^3) := by ring
    _ ≤ m*(4*b^2*(L+2)^9) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)
    _ < m*m := Nat.mul_lt_mul_of_pos_left h (by omega)
    _ = m^2 := by ring
  have hsq : ((b:ℝ)*Real.sqrt N)^2 < (m:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hs
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _) hsq

theorem family (b : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ ∃ A : Finset (ZMod p), 2 ≤ A.card ∧
      Green27.NoUniqueSums A ∧ ∀ S ⊆ A,
        (S.card:ℝ) ≤ b * Real.sqrt A.card → Rectifiable S := by
  obtain ⟨r,p,_,hp,s,_,h⟩ := parameters (4*b^2)
  have high := ratio (card_alphabet p (2^r) (140*r)) h
  refine ⟨p,hp,?_,_,s.two,s.nus,fun S hs he => s.rectify hs ?_⟩
  · have := s.many
    have := s.large
    omega
  exact_mod_cast he.trans_lt high

end
end Spot.Chain

namespace Spot.Blueprint
theorem not_rank' : ¬ RANK' := by
  rintro ⟨C,hC⟩
  obtain ⟨b,hb⟩ := exists_nat_gt C
  obtain ⟨p,hp,h3,A,h2,hA,small⟩ := Chain.family b
  obtain ⟨S,hs,bad,sz⟩ := hC p hp h3 A h2 hA
  exact bad (small S hs (sz.trans (mul_le_mul_of_nonneg_right hb.le (Real.sqrt_nonneg _))))
end Spot.Blueprint
