module

public import SpotProgram.Constant.Slices
public import SpotProgram.Constant.HankelBound

@[expose] public section

/-!
# The prime lower bound from the Hankel rank and group profile bounds

A small closed rectangle gives a sumset bound by counting multisets. If
all small rectangles admit exits, the long count applies to the whole set.
Hankel rank growth in two equal halves forces the long sumset to contain a full orbit.
-/

namespace Green27.Constant.Color

open Finset Real
open scoped Pointwise

noncomputable def primeLowerConstant : ℝ := ((1121192 : ℝ)^2)⁻¹

theorem primeLowerConstant_pos : 0 < primeLowerConstant := by
  unfold primeLowerConstant
  positivity

private lemma small_order {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {U V : Finset G} {k : ℕ} (hk : 0 < k) (hU : U.Nonempty) (hV : V.Nonempty)
    (hUk : U.card ≤ k) (hVk : V.card ≤ k)
    (h : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c) :
    log (Nat.card G).minFac ≤ 3*k :=
  Hankel.small_closed hU hV h hk hUk hVk

/-- The long sumset simultaneously bounds the rank and contains the orbit. -/
private lemma full_order {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {A : Finset G} (ha : A.Nonempty) (hu : Escapes A (K A.card)) (hk : 65536 ≤ K A.card)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧ a ≠ c) :
    log (Nat.card G).minFac ≤ 1121174*K A.card := by
  let t := K A.card
  have ht : 0 < t := K_pos (card_pos.mpr ha)
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hE : E A (2^21*t) ≤ 1121174*t := long_profile ha hu.few hk
  rw [show 2^21*t = 2^20*t+2^20*t by ring] at hE
  apply Hankel.two_blocks ha h (k:=2^20*t) (by omega) hE
  push_cast
  linarith only [ht']

theorem group_lower_explicit {G : Type*} [AddCommGroup G] [Finite G]
    (A : Finset G) (hn : A.Nonempty)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    primeLowerConstant * (Real.log (Nat.card G).minFac)^2 ≤ A.card := by
  classical
  have ordered (U : Finset G) (hUA : U ⊆ A) (V : Finset G) (hVA : V ⊆ A)
      (hclosed : ¬ HasExit A U V) :
      ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c := by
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
  have hall := ordered A (Subset.refl _) A (Subset.refl _) (by
    rintro ⟨a,_,b,_,u,hu,v,hv,_,hdiff⟩
    exact hdiff (.inl ⟨hu,hv⟩))
  have hk := K_pos (card_pos.mpr hn)
  have hK := K_le (card_pos.mpr hn)
  have hs : log (Nat.card G).minFac ≤ 1121192*√(A.card:ℝ) := by
    by_cases ht : 65536 ≤ K A.card
    · by_cases he : Escapes A (K A.card)
      · have h1 := full_order hn he ht hall
        have h2 : (K A.card:ℝ) < √(A.card:ℝ)+1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
        have h3 : (65536:ℝ) ≤ K A.card := by exact_mod_cast ht
        linarith only [h1,h2,h3]
      · change ¬ (∀ U ⊆ A, ∀ V ⊆ A, U.Nonempty → V.Nonempty →
          U.card < K A.card → V.card < K A.card → HasExit A U V) at he
        push Not at he
        obtain ⟨U,hUA,V,hVA,hU,hV,hUk,hVk,hclosed⟩ := he
        have h1 := small_order hk hU hV hUk.le hVk.le (ordered U hUA V hVA hclosed)
        linarith only [h1,hK,sqrt_nonneg (A.card:ℝ)]
    · have h1 := small_order (card_pos.mpr hn) hn hn le_rfl le_rfl hall
      have h2 : A.card ≤ 65536*K A.card := (card_le_K_sq _).trans (by
        rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
      have h3 : (A.card:ℝ) ≤ 65536*K A.card := by exact_mod_cast h2
      linarith only [h1,h3,hK,sqrt_nonneg (A.card:ℝ)]
  have hsq := pow_le_pow_left₀ (log_natCast_nonneg _) hs 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at hsq
  unfold primeLowerConstant
  exact (inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 1121192^2)).mpr hsq

theorem prime_lower_explicit (p : ℕ) (hp : p.Prime) (A : Finset (ZMod p)) (hn : A.Nonempty)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    primeLowerConstant * (Real.log p)^2 ≤ A.card := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.card_zmod, hp.minFac_eq] using group_lower_explicit A hn ha

/-- With an absolute constant, every nonempty prime-field set with a second
unordered representation for each pair sum has at least c (log p)^2 elements. -/
theorem prime_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
        ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) →
      c * (Real.log p) ^ 2 ≤ A.card :=
  ⟨primeLowerConstant, primeLowerConstant_pos, prime_lower_explicit⟩

end Green27.Constant.Color
