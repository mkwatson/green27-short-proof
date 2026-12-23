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

-- This is the coefficient used in the original explicit theorem.
-- Its degree and residual budget are the values before the independent port.
noncomputable def profileConstant : ℝ :=
  2 * (10 + log 4 + (4 * ((2:ℝ)^112)^(16*(9942+2))) *
    (3 + log (400000 * 8909824 * (2:ℝ)^112 + 2))) + 44800

noncomputable def orderFactor : ℝ :=
  2 * profileConstant * ((⌈exp (2*profileConstant)⌉₊:ℝ)+1)

noncomputable def primeLowerConstant : ℝ := ((2*orderFactor)^2)⁻¹

private lemma profile_slack : boundedProfileConstant + 1 ≤ profileConstant := by
  have degree_le : degree finalDegree ≤ 16*(9942+2) := by
    norm_num [degree, finalDegree, Radius.exponent, Radius.bits, height]
  have rounds_le : (rounds finalDegree 112 : ℝ) ≤ 8909824 := by
    norm_num [rounds, finalDegree, Radius.exponent, Radius.bits, height]
  have hpow : ((2:ℝ)^112)^(degree finalDegree) ≤ ((2:ℝ)^112)^(16*(9942+2)) :=
    pow_le_pow_right₀ (by norm_num) degree_le
  have hlog : log (4096*(rounds finalDegree 112:ℝ)*(2:ℝ)^112+2) ≤
      log (400000*8909824*(2:ℝ)^112+2) := by
    apply log_le_log (by positivity)
    gcongr <;> norm_num
  have hpos : 0 ≤ log (4096*(rounds finalDegree 112:ℝ)*(2:ℝ)^112+2) := by
    apply log_nonneg
    have h : 0 ≤ 4096*(rounds finalDegree 112:ℝ)*(2:ℝ)^112 := by positivity
    linarith
  have haux : auxCost finalDegree 112 ≤ (4 * ((2:ℝ)^112)^(16*(9942+2))) *
    (3 + log (400000*8909824*(2:ℝ)^112+2)) := by
    unfold auxCost
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul _ (add_le_add le_rfl hlog) (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  unfold boundedProfileConstant growthConstant profileConstant
  rw [show (3:ℝ)+1 = 4 by norm_num]
  linarith only [haux]

theorem primeLowerConstant_pos : 0 < primeLowerConstant := by
  have h : 0 < profileConstant := by linarith [profile_slack, boundedProfileConstant_ge]
  unfold primeLowerConstant orderFactor
  positivity

theorem group_lower_explicit {G : Type*} [AddCommGroup G] [Finite G]
    (A : Finset G) (hn : A.Nonempty)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    primeLowerConstant * (Real.log (Nat.card G).minFac)^2 ≤ A.card := by
  classical
  let C := boundedProfileConstant
  let L : ℕ := ⌈exp (2 * C)⌉₊
  have hC : 400 ≤ C := boundedProfileConstant_ge
  have hLexp : exp (2 * C) ≤ (L : ℝ) := Nat.le_ceil _
  have hLreal : (8 : ℝ) ≤ L := by
    linarith only [hC, hLexp, add_one_le_exp (2*C)]
  have hL8 : 8 ≤ L := by exact_mod_cast hLreal
  have hlogL : 0 < Real.log L := Real.log_pos (by linarith)
  have hProfile : C + 1 ≤ profileConstant := profile_slack
  have hLmax : (L:ℝ) ≤ ⌈exp (2*profileConstant)⌉₊ := by
    exact_mod_cast Nat.ceil_mono (exp_le_exp.mpr (by linarith : 2*C ≤ 2*profileConstant))
  have hLlog : log L ≤ 2 * profileConstant := by
    rw [← log_exp (2 * profileConstant)]
    apply log_le_log (by positivity)
    have h1 : 1 ≤ exp (2*C) := one_le_exp (by linarith)
    have h2 : 2 ≤ exp (1:ℝ) := by linarith only [add_one_le_exp (1:ℝ)]
    calc
      (L:ℝ) ≤ exp (2*C)+1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
      _ ≤ exp (2*C)*exp 1 := by nlinarith only [h1, h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
      _ = exp (2*C+1) := (exp_add _ _).symm
      _ ≤ exp (2*profileConstant) := exp_le_exp.mpr (by linarith)
  let M : ℝ := ((L : ℝ) + 1) * Real.log L
  have hM : 0 < M := by dsimp [M]; positivity
  have hMmax : M ≤ orderFactor := by
    unfold M orderFactor
    rw [mul_comm (2 * profileConstant)]
    exact mul_le_mul (add_le_add hLmax le_rfl) hLlog hlogL.le (by positivity)
  let p := (Nat.card G).minFac
  change primeLowerConstant * (Real.log p)^2 ≤ A.card
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.minFac_pos _)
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
          have h := bounded_few_profile G A hn hescape.few k hk le_rfl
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
  have hpascal := pascal_order hU hV hordered hk hsize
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
  have hsqrt' : Real.log p ≤ (2 * orderFactor) * √(A.card : ℝ) :=
    hsqrt.trans (by gcongr)
  have hOrder : 0 < orderFactor := hM.trans_le hMmax
  have hs := pow_le_pow_left₀ (Real.log_natCast_nonneg p) hsqrt' 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2 * orderFactor) ^ 2)).mpr hs

theorem prime_lower_explicit (p : ℕ) (hp : p.Prime) (A : Finset (ZMod p)) (hn : A.Nonempty)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    primeLowerConstant * (Real.log p)^2 ≤ A.card := by
  haveI : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.card_zmod, hp.minFac_eq] using group_lower_explicit A hn ha

/-- With an absolute constant, every nonempty prime-field set with a second
unordered representation for each pair sum has at least c (log p)^2 elements. -/
theorem prime_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
        ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) →
      c * (Real.log p) ^ 2 ≤ A.card :=
  ⟨primeLowerConstant, primeLowerConstant_pos, prime_lower_explicit⟩

end Green27.Color
