import Staircase.TrailIteration

open Finset Real Filter
open scoped Pointwise

namespace Green27.M4.Trail
noncomputable section

/-- PROVED. Sparse merging pays for the digit expansion and the number
of iterations with two factors of the inverse gain. -/
theorem iterate_sparse_from (j : ℕ) {law : TableLaw} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (ht : SparseFor law α δ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      A.Nonempty → 4 ≤ A.card → ∀ x : ℝ,
      (∀ B : Parts A, B.H j + 1 < x → law G A.card B.R B.E) →
      x ≤ C' * ((A.card : ℝ)^(α+2*δ) * log (2*A.card)^4) := by
  obtain ⟨c, C, η, hC, hη, hη1, step⟩ := ht
  let K0 : ℝ := 2 * ((c : ℝ)+3) / η
  have hK0 : 0 < K0 := by dsimp only [K0]; positivity
  let D : ℝ := (K0+(j:ℝ)+3)^2 * C
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨(D+1), by positivity, ?_⟩
  intro G _ _ A ha hn x localLaw
  let n := A.card
  let L : ℝ := log (2*n)
  let budget : ℝ := (n : ℝ)^(α+2*δ) * L^4
  change x ≤ (D+1) * budget
  have hn2 : 2 ≤ n := by unfold n; omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL1 : 1 ≤ L := log_two_mul hn2
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hbudget : 1 ≤ budget := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hn1 (by positivity)) (one_le_pow₀ hL1)
  by_contra! hbig
  let U : ℝ := (n : ℝ)^δ
  have hU1 : 1 ≤ U := Real.one_le_rpow hn1 hδ.le
  have hU : 0 < U := zero_lt_one.trans_le hU1
  let rate : ℝ := η / U
  have hrate : 0 < rate := div_pos hη hU
  have hrate1 : rate ≤ 1 := (div_le_iff₀ hU).mpr (by simpa using hη1.trans hU1)
  let q : ℝ := 1-rate/2
  have hq : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  let K : ℝ := K0 * U
  have hK : 0 < K := mul_pos hK0 hU
  have hlogq : rate/2 ≤ -log q := by
    have he : q - 1 = -(rate/2) := by dsimp only [q]; ring
    linarith only [log_le_sub_one_of_pos hq, he]
  have hscale : ((c+2 : ℕ) : ℝ) + 1 ≤ K * -log q := calc
    _ = K * (rate/2) := by
      dsimp only [K, K0, rate]
      push_cast
      field_simp [hη.ne', hU.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogq hK.le
  let P : ℝ := (K+(j:ℝ)+3) * C * (n : ℝ)^α * L^3
  have hP : 0 < P := by dsimp only [P]; positivity
  have hKbound : K + (j:ℝ) + 3 ≤ (K0+(j:ℝ)+3) * U := by
    dsimp only [K]
    nlinarith only [hU1, mul_le_mul_of_nonneg_left hU1 (Nat.cast_nonneg (α:=ℝ) j)]
  have htotal : P * (scale_from j K n : ℝ) ≤ D * budget := calc
    _ ≤ P * ((K+(j:ℝ)+3) * L) := mul_le_mul_of_nonneg_left
      ((by linarith : (scale_from j K n : ℝ) ≤ (scale_from j K n : ℝ)+2).trans
        (scale_bound_from j hK hn2 (by omega) le_rfl)) hP.le
    _ = (K+(j:ℝ)+3)^2 * C * (n : ℝ)^α * L^4 := by dsimp only [P]; ring
    _ ≤ ((K0+(j:ℝ)+3)*U)^2 * C * (n : ℝ)^α * L^4 := by gcongr
    _ = D * budget := by
      have hUpow : U^2 = (n : ℝ)^(2*δ) := by
        dsimp only [U]
        rw [pow_two, ← Real.rpow_add hn0, two_mul]
      rw [mul_pow, hUpow]
      dsimp only [D, budget]
      rw [Real.rpow_add hn0]
      ring
  let Good (B : Parts A) :=
    B.H (scale_from j K B.R.card) + P * (scale_from j K B.R.card : ℝ) ≤ P * (scale_from j K n : ℝ)
  have hgood : Good (partsInit ha) := by
    unfold Good
    rw [partsInit_zero, zero_add]
    exact le_rfl
  let Fits (m : ℕ) := ∃ B : Parts A, Good B ∧ B.R.card = m
  classical
  have hex : ∃ m, Fits m := ⟨_, _, hgood, rfl⟩
  obtain ⟨B, hB, hmin⟩ := Nat.find_spec hex
  unfold Good at hB
  have hpos := B.pos ha
  have hR : B.R.card ≤ n := card_le_card B.sub
  have hj : B.H j ≤ D * budget := by
    have hm := B.H_mono hn (show j ≤ scale_from j K B.R.card by unfold scale_from; omega)
    have hp0 := mul_nonneg hP.le (Nat.cast_nonneg (scale_from j K B.R.card))
    linarith only [hm, hp0, hB, htotal]
  have hmid : B.H j + 1 < x := by linarith only [hj,hbudget,hbig]
  obtain ⟨D', X, Z, hd, hx, hsize, htouch, hcov, hlog⟩ :=
    step G n hn B.R B.E hpos hR B.zero B.size (localLaw B hmid)
  obtain ⟨V, hv, hcard, hdom⟩ := dominate hx htouch
  obtain ⟨B', hr, he⟩ := new_parts B ha hv hdom
  have hdec : (B'.R.card : ℝ) ≤ q * B.R.card := by
    have hcard' : (V.card : ℝ)*2 + X.card ≤ (B.R.card : ℝ)*2 := by exact_mod_cast hcard
    have hsize' : rate * (B.R.card : ℝ) ≤ X.card := hsize
    have hrq : q * (B.R.card : ℝ) = B.R.card - rate * B.R.card / 2 := by
      dsimp only [q]
      ring
    rw [hr, hrq]
    linarith only [hcard', hsize']
  have hlt : B'.R.card < B.R.card := Nat.cast_lt (α := ℝ) |>.mp
    (hdec.trans_lt (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hpos) hq1))
  apply Nat.find_min hex (show B'.R.card < Nat.find hex by omega)
  refine ⟨B', ?_, rfl⟩
  let a := scale_from j K B'.R.card
  have hpos' := B'.pos ha
  have hdrop : a + (c+2) ≤ scale_from j K B.R.card := scale_drop_from j hK hq hscale hpos' hdec
  have hmono := B.H_mono hn hdrop
  have hd' : D'.card ≤ n^2 := by
    rw [sq]
    exact (card_le_card hd).trans (card_sub_le.trans (Nat.mul_le_mul hR hR))
  have hstep : B'.H a ≤ B.H (a+(c+2)) + ((a : ℝ)+1) * log Z.card :=
    digit_cost hn hd' hcov he a
  have ha' : (a : ℝ) + 2 ≤ (K+(j:ℝ)+3) * L := scale_bound_from j hK hn2 hpos' (card_le_card B'.sub)
  have hpay : ((a : ℝ)+1) * log Z.card ≤ P := calc
    _ ≤ ((K+(j:ℝ)+3)*L) * (C * (n : ℝ)^α * L^2) := mul_le_mul
      (by linarith only [ha']) hlog (log_natCast_nonneg _) (by positivity)
    _ = _ := by dsimp only [P]; ring
  have hcastdrop : (a : ℝ) + 1 ≤ (scale_from j K B.R.card : ℝ) := by
    exact_mod_cast (show a+1 ≤ scale_from j K B.R.card by omega)
  have hspend := mul_le_mul_of_nonneg_left hcastdrop hP.le
  rw [mul_add, mul_one] at hspend
  change B'.H a + P * (a : ℝ) ≤ P * (scale_from j K n : ℝ)
  linarith only [hB, hmono, hstep, hpay, hspend]

lemma log_fourth_absorb {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, C * log (2*n)^4 ≤ (n : ℝ)^γ := by
  have hC' : 0 < 16*C := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop ((4 : ℕ) : ℝ) hγ).bound (inv_pos.mpr hC')
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop (2 : ℕ)]
    with n hlog hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hlog2 : log (2*n) ≤ 2 * log n := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) hn']
  change ‖log (n : ℝ) ^ ((4 : ℕ) : ℝ)‖ ≤ (16*C)⁻¹ * ‖(n : ℝ)^γ‖ at hlog
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (log_natCast_nonneg n) _),
    Real.norm_of_nonneg (by positivity)] at hlog
  have hl0 : 0 ≤ log (2*n) := log_nonneg (by linarith only [hn'])
  calc
    _ ≤ C * (2 * log n)^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hlog2 4) hC.le
    _ = (16*C) * (log n)^4 := by ring
    _ ≤ _ := (le_inv_mul_iff₀ hC').mp hlog

end
end Green27.M4.Trail
