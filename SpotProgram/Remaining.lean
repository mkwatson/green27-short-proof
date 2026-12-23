module
public import SpotProgram.Growth
@[expose] public section

/-! The three failures of square-root bounds hold simultaneously,
even under the all-length slow growth estimate. -/
namespace Spot.Chain
open Finset Real
open scoped Pointwise
noncomputable section

lemma large_double {b n m L d : ℕ} (hb : 5184*b^2*(L+2)^9 < m)
    (hn : n ≤ 4*m*(L+2)^3) (hd : m^2 ≤ 9*d) :
    b*(n:ℝ)*√(n:ℝ) < d := by
  have hm : 0 < m := by omega
  have h : 81*(b^2*n^3) < 81*d^2 := calc
    81*(b^2*n^3) ≤ 81*(b^2*(4*m*(L+2)^3)^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn 3))
    _ = m^3*(5184*b^2*(L+2)^9) := by ring
    _ < m^3*m := Nat.mul_lt_mul_of_pos_left hb (by positivity)
    _ = (m^2)^2 := by ring
    _ ≤ (9*d)^2 := Nat.pow_le_pow_left hd 2
    _ = 81*d^2 := by ring
  have h' : b^2*n^3 < d^2 := by omega
  apply lt_of_pow_lt_pow_left₀ 2 (Nat.cast_nonneg _)
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  calc
    ((b:ℝ)*n)^2 * n = (b:ℝ)^2*n^3 := by ring
    _ < (d:ℝ)^2 := by exact_mod_cast h'

/-- Sizes go to infinity. All the same sets refute the desired bound,
have both large signed sumsets and satisfy the specified slow profile. -/
theorem remaining (b : ℕ) :
    ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ b < A.card ∧
      Green27.NoUniqueSums A ∧
      b*(A.card:ℝ)*√(A.card:ℝ) < (A+A).card ∧
      b*(A.card:ℝ)*√(A.card:ℝ) < (A-A).card ∧
      (∀ k : ℕ, 1 ≤ k → log ((k • A).card:ℝ) ≤ 564 * √((k:ℝ)*⌈√(A.card:ℝ)⌉₊)) ∧
      (∀ S ⊆ A, (S.card:ℝ) ≤ b * √(A.card:ℝ) → Rectifiable S) ∧
      (∀ S ⊆ A, ¬ Rectifiable S → A.card ≤ 4*S.card*(140*Nat.log 2 A.card+2)^3) := by
  obtain ⟨r,p,_,hp,s,_,h⟩ := parameters (5184*b^2 + b)
  let m := 2^r
  let L := 140*r
  let A := alphabet p m L
  have hN : A.card ≤ 4*m*(L+2)^3 := card_alphabet ..
  have hsize : m ≤ A.card := s.big
  change (5184*b^2 + b)*(L+2)^9 < m at h
  have h₁ : 5184*b^2*(L+2)^9 < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h
  have h₂ : 4*b^2*(L+2)^9 < m :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h
  have h₃ : b < m := calc
    b ≤ (5184*b^2 + b)*1 := by omega
    _ ≤ (5184*b^2 + b)*(L+2)^9 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    _ < m := h
  have hpm : p ≤ m^141 := by
    have he : 2^L = m^140 := by rw [show L=r*140 by unfold L; omega,pow_mul]
    rw [show (141:ℕ)=140+1 by decide,pow_succ',← he]
    exact s.top
  refine ⟨p,hp,?_,A,s.two,h₃.trans_le hsize,s.nus,large_double h₁ hN s.both.1,
    large_double h₁ hN s.both.2,s.slow hpm,?_,?_⟩
  · have := s.many
    have := s.large
    omega
  · intro S hs he
    apply s.rectify hs
    exact_mod_cast he.trans_lt (ratio hN h₂)
  intro S hs hn
  have hm : m ≤ S.card := le_of_not_gt (fun h => hn (s.rectify hs h))
  have hr : r ≤ Nat.log 2 A.card := Nat.le_log_of_pow_le (by decide) hsize
  exact hN.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hm)
    (Nat.pow_le_pow_left (show L+2 ≤ 140*Nat.log 2 A.card+2 by unfold L; omega) 3))

end
end Spot.Chain
