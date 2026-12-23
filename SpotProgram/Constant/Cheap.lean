module

public import SpotProgram.Constant.RadiusCost
public import SpotProgram.Constant.ColorCost
public import SpotProgram.Constant.SmallCost

@[expose] public section

namespace Green27.Constant.Color

open Finset Real Atlas Tableaux
open scoped Pointwise

noncomputable section

def height : ℕ := 4

def finalDegree : ℕ := Radius.exponent height

def lengthExponent (b : ℕ) : ℕ := degree b + 1

def errorLength (b t : ℕ) : ℕ := t^(lengthExponent b)

def threshold (b : ℕ) : ℝ :=
  (2048 + (lengthExponent b : ℝ) + (Radius.bits height : ℝ))/12

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {n : ℕ}

def offsets (d : First A n) (P : Finset G) : Finset G :=
  Radius.volume height (top n) • (early d + signed P)

theorem offset_base (d : First A n) (P : Finset G) : early d ⊆ offsets d P := by
  have hzero : 0 ∈ early d + signed P := by
    simpa using add_mem_add (early_zero d) (signed_zero P)
  have hvolume : 1 ≤ Radius.volume height (top n) :=
    one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
  calc
    early d ⊆ early d + signed P := by
      intro x hx
      simpa using add_mem_add hx (signed_zero P)
    _ = 1 • (early d + signed P) := (one_nsmul _).symm
    _ ⊆ offsets d P := nsmul_subset_nsmul (Subset.refl _) hzero hvolume

theorem error_cost {J t b : ℕ} {P : Finset G} (d : First A n) (reg : Window n t J)
    (hm : threshold b ≤ gauge n) (hP : (P.card : ℝ) ≤ gauge n ^ 110) :
    (((Ico J (top n)).card : ℝ) + 1) * E (offsets d P) (errorLength b t) ≤ t := by
  let x := gauge n
  let D : ℝ := degreeCut n
  let Q := signed (d.p.P ∪ P)
  have hx : 160 ≤ x := by
    have hb : 0 ≤ (lengthExponent b : ℝ) := Nat.cast_nonneg _
    have hh : 0 ≤ (Radius.bits height : ℝ) := Nat.cast_nonneg _
    unfold threshold at hm
    linarith only [hm, hb, hh]
  have hx0 : 0 ≤ x := zero_le_one.trans reg.one

  -- The initial marks are limited by the minimum cover's budget.
  have hD : x^138 ≤ D := Nat.le_ceil _
  have hD0 : 0 < D := (pow_pos (zero_lt_one.trans_le reg.one) 138).trans_le hD
  have hbudget : D * (d.p.P.card : ℝ) ≤ D + 4*n := by
    dsimp [D]
    exact_mod_cast d.p.budget
  have hmul : 4 * (n : ℝ) ≤ D * (4 * x^118) := by
    calc
      4 * (n : ℝ) = x^138 * (4 * x^118) := by
        rw [← gauge_pow reg.positive]
        change 4 * x^256 = _
        ring
      _ ≤ D * (4 * x^118) := mul_le_mul_of_nonneg_right hD (by positivity)
  have hp : (d.p.P.card : ℝ) ≤ 1 + 4*x^118 := by
    apply (mul_le_mul_iff_right₀ hD0).mp
    nlinarith only [hbudget, hmul]
  have hcard : Q.card ≤ 1 + 2*(d.p.P.card + P.card) := by
    have hsign := signed_card (d.p.P ∪ P)
    have hzero : 0 ∈ Q := signed_zero _
    have hQ := card_erase_add_one hzero
    have hUnion := card_union_le d.p.P P
    change (Q.erase 0).card ≤ 2 * (d.p.P ∪ P).card at hsign
    omega
  have hcardR : (Q.card : ℝ) ≤ 1 + 2*((d.p.P.card : ℝ) + P.card) := by exact_mod_cast hcard
  have hpowers : x^110 ≤ x^118 := pow_le_pow_right₀ reg.one (by decide)
  have hpow1 : 1 ≤ x^118 := one_le_pow₀ reg.one
  have hsq : x ≤ x^2 := le_self_pow₀ reg.one (by decide : 2 ≠ 0)
  have hQ : (Q.card : ℝ) ≤ x^120 := by
    have hp' : (P.card : ℝ) ≤ x^118 := hP.trans hpowers
    calc
      (Q.card : ℝ) ≤ 13 * x^118 := by linarith only [hcardR, hp, hp', hpow1]
      _ ≤ x^2 * x^118 :=
        mul_le_mul_of_nonneg_right (by linarith only [hx, hsq]) (pow_nonneg hx0 _)
      _ = x^120 := (pow_add x 2 118).symm

  -- All offsets are bounded-length sums from the one set of signed marks.
  have hPbase : d.p.P ⊆ Q := fun _ ha => mem_signed (mem_union_left _ ha)
  have hPneg : -d.p.P ⊆ Q := by
    intro z hz
    have hneg := neg_mem_neg (hPbase (mem_neg'.mp hz))
    simpa only [neg_neg, show -Q = Q from symm _] using hneg
  have hPsign : signed P ⊆ Q := by
    intro z hz
    change z ∈ signed (d.p.P ∪ P)
    simp only [signed, mem_insert, mem_union, mem_neg'] at hz ⊢
    exact hz.imp_right (Or.imp Or.inr Or.inr)
  have hdiff : d.p.P-d.p.P ⊆ 2 • Q := by
    rw [sub_eq_add_neg, two_nsmul]
    exact add_subset_add hPbase hPneg
  have hearly : early d ⊆ (16*d.p.r) • Q := by
    calc
      early d = (8*d.p.r) • (d.p.P-d.p.P) := by rw [early, Net.errors_eq, ← mul_nsmul, mul_comm]
      _ ⊆ (8*d.p.r) • (2 • Q) := nsmul_subset_nsmul_left hdiff
      _ = (16*d.p.r) • Q := by
        rw [← mul_nsmul, show 2*(8*d.p.r) = 16*d.p.r by ring]
  have hsum : early d + signed P ⊆ (16*d.p.r+1) • Q := by
    rw [add_nsmul, one_nsmul]
    exact add_subset_add hearly hPsign
  let L := errorLength b t * Radius.volume height (top n) * (16*d.p.r+1)
  have hsub : errorLength b t • offsets d P ⊆ L • Q := by
    calc
      _ ⊆ errorLength b t • (Radius.volume height (top n) • ((16*d.p.r+1) • Q)) :=
        nsmul_subset_nsmul_left (nsmul_subset_nsmul_left hsum)
      _ = L • Q := by
        rw [← mul_nsmul, ← mul_nsmul]
        unfold L
        simp only [mul_comm]
  have hlog : E (offsets d P) (errorLength b t) ≤ E Q L := log_mono hsub
  have hI : ((Ico J (top n)).card : ℝ) + 1 ≤ (top n : ℝ) + 1 := by
    have hh : (Ico J (top n)).card ≤ top n := by rw [Nat.card_Ico]; exact Nat.sub_le _ _
    have hh' : ((Ico J (top n)).card : ℝ) ≤ top n := by exact_mod_cast hh
    linarith only [hh']
  calc
    _ ≤ ((top n : ℝ) + 1) * ((Q.card : ℝ) * log ((Q.card + L + 1 : ℕ) : ℝ)) :=
      mul_le_mul hI (hlog.trans (mark_count Q L)) (log_natCast_nonneg _) (by positivity)
    _ ≤ t := small_cost reg ((div_le_iff₀ (by norm_num : (0:ℝ)<12)).mp hm |>.trans_eq (mul_comm _ _)) d.p.r_pos d.p.depth hQ

end

end Green27.Constant.Color
