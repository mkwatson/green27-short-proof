module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Pointwise
open Real Finset

noncomputable section

namespace Green27.Constant

variable {G : Type*}

private theorem log_nat_mono {a b : ℕ} (hab : a ≤ b) : log a ≤ log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

public theorem log_mono {A B : Finset G} (h : A ⊆ B) : log A.card ≤ log B.card :=
  log_nat_mono (Finset.card_le_card h)

variable [AddCommGroup G] [DecidableEq G]

@[expose] public def E (A : Finset G) (t : ℕ) : ℝ := log (t • A).card

public theorem E_le (A : Finset G) (hn : A.Nonempty) (t : ℕ) :
    E A t ≤ (t : ℝ) * log A.card := by
  have hpos : 0 < (t • A).card := Finset.card_pos.mpr (Finset.Nonempty.nsmul hn)
  calc
    E A t ≤ log ((A.card ^ t : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Finset.card_nsmul_le)
    _ = (t : ℝ) * log A.card := by rw [Nat.cast_pow, Real.log_pow]

public theorem log_add (A B : Finset G) :
    log (A + B).card ≤ log A.card + log B.card := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using Real.log_natCast_nonneg B.card
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simpa using Real.log_natCast_nonneg A.card
  calc
    log (A + B).card ≤ log ((A.card * B.card : ℕ) : ℝ) :=
      log_nat_mono Finset.card_add_le
    _ = log A.card + log B.card := by
      rw [Nat.cast_mul, Real.log_mul]
      · exact_mod_cast hA.card_ne_zero
      · exact_mod_cast hB.card_ne_zero

public theorem log_sum {ι : Type*} (s : Finset ι) (f : ι → Finset G) :
    log (∑ i ∈ s, f i).card ≤ ∑ i ∈ s, log (f i).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (log_add (f i) (∑ j ∈ s, f j)).trans (add_le_add (le_refl _) ih)

-- Each sum comes from a multiset of t elements of Q.
public theorem card_nsmul_le_choose (Q : Finset G) (t : ℕ) :
    (t • Q).card ≤ (Q.card + t).choose t := by
  let sumSym : Sym Q t → G := fun s => ((s : Multiset Q).map Subtype.val).sum
  have hsub : t • Q ⊆ Finset.univ.image sumSym := by
    intro x hx
    obtain ⟨f, hf⟩ := Finset.mem_nsmul.mp hx
    let s : Sym Q t := Sym.mk (↑(List.ofFn f)) (by simp)
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ _, by
      simpa [sumSym, s, List.map_ofFn, Function.comp_def] using hf⟩
  calc
    (t • Q).card ≤ (Finset.univ.image sumSym).card := Finset.card_le_card hsub
    _ ≤ Fintype.card (Sym Q t) := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := sumSym))
    _ = (Q.card + t - 1).choose t := by rw [Sym.card_sym_eq_choose, Fintype.card_coe]
    _ ≤ (Q.card + t).choose t := Nat.choose_le_choose t (Nat.sub_le _ _)

/-- Two sets of size at most `k` have at most `8^k` sums of length `k` in their union. -/
public theorem small_sumsets {U V : Finset G} {k : ℕ} (hu : U.card ≤ k) (hv : V.card ≤ k) :
    (k • (U ∪ V)).card ≤ 8 ^ k := by
  have htop : (U ∪ V).card + k ≤ 3 * k := by
    have hcard := Finset.card_union_le U V
    omega
  calc
    (k • (U ∪ V)).card ≤ ((U ∪ V).card + k).choose k := card_nsmul_le_choose _ _
    _ ≤ 2 ^ ((U ∪ V).card + k) := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ (3 * k) := Nat.pow_le_pow_right (by decide) htop
    _ = (2 ^ 3 : ℕ) ^ k := pow_mul _ _ _
    _ = 8 ^ k := rfl

public theorem mark_count (Q : Finset G) (t : ℕ) :
    E Q t ≤ Q.card * Real.log ((Q.card + t + 1 : ℕ) : ℝ) := by
  have hbin := card_nsmul_le_choose Q t
  rw [← Nat.choose_symm_add] at hbin
  have hpow : (Q.card + t) ^ Q.card ≤ (Q.card + t + 1) ^ Q.card :=
    Nat.pow_le_pow_left (Nat.le_succ _) _
  calc
    E Q t ≤ log (((Q.card + t + 1) ^ Q.card : ℕ) : ℝ) :=
      log_nat_mono (hbin.trans ((Nat.choose_le_pow _ _).trans hpow))
    _ = Q.card * Real.log ((Q.card + t + 1 : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]

public theorem representatives_exact (Q : Finset G) {t : ℕ} {C h : ℝ}
    (ht : 1 ≤ t) (hc : 1 ≤ C) (hh : 1 ≤ h) (hQ : (Q.card : ℝ) ≤ C * t * h ^ 2) :
    E Q t ≤ t * (1 + log (C + 1) + 2 * log h) := by
  let u : ℝ := (C + 1) * h ^ 2
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hh2 : 1 ≤ h ^ 2 := one_le_pow₀ hh
  have hu : 1 ≤ u := one_le_mul_of_one_le_of_one_le (by linarith) hh2
  have htop : ((Q.card + t : ℕ) : ℝ) ≤ u * t := by
    calc
      ((Q.card + t : ℕ) : ℝ) = (Q.card : ℝ) + (t : ℝ) := Nat.cast_add _ _
      _ ≤ C * t * h ^ 2 + t := add_le_add hQ (le_refl _)
      _ ≤ C * t * h ^ 2 + h ^ 2 * t :=
        add_le_add (le_refl _) (le_mul_of_one_le_left ht0.le hh2)
      _ = u * t := by dsimp [u]; ring
  have hbound : ((t • Q).card : ℝ) ≤ u ^ t * exp t := by
    calc
      ((t • Q).card : ℝ) ≤ ((Q.card + t).choose t : ℝ) := by
        exact_mod_cast card_nsmul_le_choose Q t
      _ ≤ (((Q.card + t : ℕ) : ℝ) ^ t) / (t.factorial : ℝ) :=
        Nat.choose_le_pow_div t (Q.card + t)
      _ ≤ (((u * t) ^ t) / (t.factorial : ℝ)) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) htop _) (by positivity)
      _ = u ^ t * ((t : ℝ) ^ t / (t.factorial : ℝ)) := by rw [mul_pow, mul_div_assoc]
      _ ≤ u ^ t * exp t :=
        mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (t : ℝ) ht0.le t)
          (pow_nonneg (by linarith) _)
  have hlogC : 0 ≤ log (C + 1) := Real.log_nonneg (by linarith)
  have hlogh : 0 ≤ log h := Real.log_nonneg hh
  have hrough : E Q t ≤ log (u ^ t * exp t) := by
    by_cases hempty : (t • Q).card = 0
    · have huExp : 1 ≤ u ^ t * exp t :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (Real.one_le_exp ht0.le)
      simpa [E, hempty] using Real.log_nonneg huExp
    · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hempty) hbound
  have huLog : log u = log (C + 1) + 2 * log h := by
    dsimp [u]
    rw [Real.log_mul (by linarith) (by linarith), Real.log_pow]
    norm_num
  rw [Real.log_mul (pow_ne_zero _ (by linarith)) (Real.exp_ne_zero _), Real.log_pow,
    Real.log_exp, huLog] at hrough
  refine hrough.trans ?_
  calc
    (t : ℝ) * (log (C + 1) + 2 * log h) + t ≤
        t * (1 + log (C + 1) + 2 * log h) := by exact le_of_eq (by ring)

public theorem representatives_bound (Q : Finset G) {t : ℕ} {C h : ℝ}
    (ht : 1 ≤ t) (hc : 1 ≤ C) (hh : 1 ≤ h) (hQ : (Q.card : ℝ) ≤ C * t * h ^ 2) :
    E Q t ≤ (3 + log (C + 1)) * t * (1 + log h) := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hlogC : 0 ≤ log (C + 1) := Real.log_nonneg (by linarith)
  have hlogh : 0 ≤ log h := Real.log_nonneg hh
  calc
    _ ≤ t * (1 + log (C + 1) + 2 * log h) := representatives_exact Q ht hc hh hQ
    _ ≤ t * ((3 + log (C + 1)) * (1 + log h)) := by
      apply mul_le_mul_of_nonneg_left _ ht0.le
      nlinarith [mul_nonneg hlogC hlogh]
    _ = (3 + log (C + 1)) * t * (1 + log h) := by ring

end Green27.Constant
