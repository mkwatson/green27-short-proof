module

public import SpotProgram.Slices
public import SpotProgram.ColorProfile

@[expose] public section

/-!
# The prime lower bound from the Pascal slice and group profile bounds

A small closed rectangle gives a sumset bound by counting multisets. If
all small rectangles admit exits, the profile theorem gives a sumset bound
for the whole set. The same Pascal bound applies to both rectangles.
-/

namespace Green27.Color

open Finset Real
open scoped Pointwise

/-- With an absolute constant, every nonempty prime-field set with a second
unordered representation for each pair sum has at least c (log p)^2 elements. -/
theorem prime_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
        ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) →
      c * (Real.log p) ^ 2 ≤ A.card := by
  classical
  obtain ⟨C, _, hgrowth⟩ := profile.{0}
  let L : ℕ := 8 + ⌈exp (2 * C)⌉₊
  have hL8 : 8 ≤ L := by dsimp [L]; omega
  have hLexp : exp (2 * C) ≤ (L : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (by dsimp [L]; omega))
  have hLreal : (8 : ℝ) ≤ L := by exact_mod_cast hL8
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  let M : ℝ := ((L : ℝ) + 1) * Real.log L
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨((2 * M) ^ 2)⁻¹, by positivity, ?_⟩
  intro p hp A hn ha
  let _ : Fact p.Prime := ⟨hp⟩
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  let k := K A.card
  have hk : 0 < k := K_pos (card_pos.mpr hn)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hrectangle : ∃ U ⊆ A, ∃ V ⊆ A,
      U.Nonempty ∧ V.Nonempty ∧ ¬ HasExit A U V ∧ (k • (U ∪ V)).card ≤ L ^ k := by
    by_cases hescape : Escapes A k
    · refine ⟨A, subset_rfl, A, subset_rfl, hn, hn, ?_, ?_⟩
      · rintro ⟨a, haA, b, hbA, u, hu, v, hv, heq, hdiff⟩
        exact hdiff (.inl ⟨hu, hv⟩)
      · rw [union_self]
        have hE : E A k ≤ 2 * C * k := by
          have h := hgrowth (ZMod p) A hn hescape k hk le_rfl
          change E A k ≤ C * k * (2 + Real.log ((k : ℝ) / k)) at h
          rw [div_self hkR.ne', Real.log_one, add_zero] at h
          calc
            E A k ≤ C * k * 2 := h
            _ = 2 * C * k := by ring
        have hcard : 0 < ((k • A).card : ℝ) :=
          Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul hn))
        have h : ((k • A).card : ℝ) ≤ (L : ℝ) ^ k := by
          calc
            ((k • A).card : ℝ) = exp (E A k) := (exp_log hcard).symm
            _ ≤ exp (2 * C * k) := exp_le_exp.mpr hE
            _ = (exp (2 * C)) ^ k := by rw [mul_comm (2 * C), Real.exp_nat_mul]
            _ ≤ (L : ℝ) ^ k := pow_le_pow_left₀ (exp_pos _).le hLexp _
        exact_mod_cast h
    · change ¬ (∀ U ⊆ A, ∀ V ⊆ A, U.Nonempty → V.Nonempty →
        U.card < k → V.card < k → HasExit A U V) at hescape
      push Not at hescape
      obtain ⟨U, hUA, V, hVA, hU, hV, hUk, hVk, hclosed⟩ := hescape
      exact ⟨U, hUA, V, hVA, hU, hV, hclosed,
        (small_sumsets hUk.le hVk.le).trans (Nat.pow_le_pow_left hL8 _)⟩
  obtain ⟨U, hUA, V, hVA, hU, hV, hclosed, hsize⟩ := hrectangle
  -- Every second representation can be ordered inside the closed rectangle.
  have hordered : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c := by
    intro a haU b hbV
    obtain ⟨u, hu, v, hv, heq, hdiff⟩ := ha a (hUA haU) b (hVA hbV)
    have hin : (u ∈ U ∧ v ∈ V) ∨ (v ∈ U ∧ u ∈ V) := by
      by_contra h
      exact hclosed ⟨a, haU, b, hbV, u, hu, v, hv, heq, h⟩
    rcases hin with ⟨huU, hvV⟩ | ⟨hvU, huV⟩
    · refine ⟨u, huU, v, hvV, heq, ?_⟩
      intro h
      exact hdiff (.inl ⟨h, add_left_cancel (by simpa only [h] using heq)⟩)
    · have heq' : a + b = v + u := by simpa only [add_comm u v] using heq
      refine ⟨v, hvU, u, huV, heq', ?_⟩
      intro h
      exact hdiff (.inr ⟨h, add_left_cancel (by simpa only [h] using heq')⟩)
  have hpascal := pascal_bound hU hV hordered hk hsize
  have hpascalR : (p : ℝ) ≤ ((k • (U ∪ V)).card : ℝ) ^ (L + 1) := by
    exact_mod_cast hpascal
  have hcard : 0 < ((k • (U ∪ V)).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ((hU.mono subset_union_left).nsmul))
  have hsizeR : ((k • (U ∪ V)).card : ℝ) ≤ (L : ℝ) ^ k := by exact_mod_cast hsize
  have hlogSize := Real.log_le_log hcard hsizeR
  rw [Real.log_pow] at hlogSize
  have hlogp : Real.log p ≤ M * k := by
    calc
      Real.log p ≤ Real.log (((k • (U ∪ V)).card : ℝ) ^ (L + 1)) :=
        Real.log_le_log hpR hpascalR
      _ = ((L + 1 : ℕ) : ℝ) * Real.log (k • (U ∪ V)).card := Real.log_pow _ _
      _ ≤ ((L + 1 : ℕ) : ℝ) * (k * Real.log L) :=
        mul_le_mul_of_nonneg_left hlogSize (Nat.cast_nonneg _)
      _ = M * k := by dsimp [M]; push_cast; ring
  have hsqrt : Real.log p ≤ (2 * M) * √(A.card : ℝ) :=
    (hlogp.trans (mul_le_mul_of_nonneg_left (K_le (card_pos.mpr hn)) hM.le)).trans_eq (by ring)
  have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg p) hsqrt 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2 * M) ^ 2)).mpr hs

end Green27.Color
