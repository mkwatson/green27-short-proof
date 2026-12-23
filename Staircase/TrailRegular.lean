import Staircase.M4Scores
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter Real

namespace Green27.M4.Trail

/-- PROVED. Partition the sample by the dyadic sizes of its original fibers
for all tests at once and retain a largest class. -/
theorem dyadic_regularize {ι W β : Type*} [Fintype ι] [DecidableEq β]
    (S : Finset W) (f : ι → W → β) (hS : S.Nonempty) {m C : ℕ}
    (hm : 2 ≤ m) (hcard : S.card ≤ m^C) :
    ∃ T ⊆ S, T.Nonempty ∧
      S.card ≤ (1+C*(Nat.log 2 m+1))^(Fintype.card ι) * T.card ∧
      ∀ i b, (T.image (f i)).card * (T.filter fun w => f i w = b).card ≤ 2*S.card := by
  classical
  let J := 1+C*(Nat.log 2 m+1)
  let mult (i : ι) (b : β) := (S.filter fun w => f i w = b).card
  have hpow : S.card < 2^J := calc
    _ ≤ m^C := hcard
    _ ≤ (2^(Nat.log 2 m+1))^C :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m).le _
    _ = 2^(C*(Nat.log 2 m+1)) := by rw [← pow_mul, Nat.mul_comm]
    _ < _ := by
      rw [show J = C*(Nat.log 2 m+1)+1 by dsimp only [J]; omega, pow_succ]
      have hp : 0 < 2^(C*(Nat.log 2 m+1)) := by positivity
      omega
  let key (w : W) (i : ι) : Fin J := ⟨Nat.log 2 (mult i (f i w)), by
    by_cases hzero : mult i (f i w) = 0
    · rw [hzero, Nat.log_zero_right]
      dsimp only [J]
      omega
    · exact Nat.log_lt_of_lt_pow hzero ((card_le_card (filter_subset _ S)).trans_lt hpow)⟩
  let cell (a : ι → Fin J) := S.filter fun w => key w = a
  obtain ⟨w₀, hw₀⟩ := hS
  have hU : (univ : Finset (ι → Fin J)).Nonempty := ⟨key w₀, mem_univ _⟩
  obtain ⟨a, _, hmax⟩ := (univ : Finset (ι → Fin J)).exists_max_image
    (fun a => (cell a).card) hU
  let T := cell a
  have hsub : T ⊆ S := filter_subset _ _
  have hT : T.Nonempty := card_pos.mp ((card_pos.mpr
    (show (cell (key w₀)).Nonempty from ⟨w₀, mem_filter.mpr ⟨hw₀, rfl⟩⟩)).trans_le
      (hmax (key w₀) (mem_univ _)))
  have hsize : S.card ≤ J^(Fintype.card ι) * T.card := calc
    _ = ∑ a : ι → Fin J, (cell a).card :=
      card_eq_sum_card_fiberwise (f := key) (fun _ _ => mem_univ _)
    _ ≤ ∑ _a : ι → Fin J, T.card := sum_le_sum hmax
    _ = _ := by simp [Fintype.card_fun, Fintype.card_fin]
  refine ⟨T, hsub, hT, hsize, ?_⟩
  intro i b
  let d := 2^(a i).val
  have hdyadic (z : β) (hz : z ∈ T.image (f i)) : d ≤ mult i z ∧ mult i z ≤ 2*d := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    obtain ⟨hwS, hwkey⟩ := mem_filter.mp hw
    have hpos : 0 < mult i (f i w) := card_pos.mpr ⟨w, mem_filter.mpr ⟨hwS, rfl⟩⟩
    have hlog : Nat.log 2 (mult i (f i w)) = (a i).val :=
      congrArg (fun g : ι → Fin J => (g i).val) hwkey
    have hlow := Nat.pow_log_le_self 2 hpos.ne'
    have hhigh := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (mult i (f i w))
    rw [hlog] at hlow hhigh
    exact ⟨hlow, by simpa [d, pow_succ'] using hhigh.le⟩
  have himage : (T.image (f i)).card * d ≤ S.card := calc
    _ = ∑ _z ∈ T.image (f i), d := by simp
    _ ≤ ∑ z ∈ T.image (f i), mult i z := sum_le_sum fun z hz => (hdyadic z hz).1
    _ ≤ _ := by
      unfold mult
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_le_card (filter_subset _ _)
  by_cases hb : b ∈ T.image (f i)
  · have hfibre : (T.filter fun w => f i w = b).card ≤ 2*d :=
      (card_le_card (filter_subset_filter _ hsub)).trans (hdyadic b hb).2
    calc
      _ ≤ (T.image (f i)).card * (2*d) := Nat.mul_le_mul_left _ hfibre
      _ = 2 * ((T.image (f i)).card*d) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ himage
  · have hn : ¬ (T.filter fun w => f i w = b).Nonempty := by
      rintro ⟨w, hw⟩
      exact hb (mem_image.mpr ⟨w, (mem_filter.mp hw).1, (mem_filter.mp hw).2⟩)
    simp [not_nonempty_iff_eq_empty.mp hn]

/-- PROVED. For a fixed number of tests and fixed polynomial size bound,
the loss from dyadic regularization grows slower than every positive power. -/
theorem dyadic_loss_eventually (C D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, (2 : ℝ) * ((1+C*(Nat.log 2 m+1) : ℕ) : ℝ)^D ≤ (m : ℝ)^ε := by
  let K : ℝ := 2 * (1+3*(C : ℝ))^D
  have hK : 0 < K := by dsimp only [K]; positivity
  have hasymptotic := (isLittleO_log_rpow_rpow_atTop ((D : ℕ) : ℝ) hε).bound (inv_pos.mpr hK)
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hasymptotic,
    hlog.eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (0 : ℕ)] with m ha hl hm
  change 1 ≤ log (m : ℝ) at hl
  change ‖log (m : ℝ) ^ ((D : ℕ) : ℝ)‖ ≤ K⁻¹ * ‖(m : ℝ)^ε‖ at ha
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (log_natCast_nonneg m) _),
    Real.norm_of_nonneg (by positivity)] at ha
  have hhalf : (1 : ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (x := (2 : ℝ)⁻¹) (by norm_num)
    rw [log_inv] at h
    linarith
  have hlogNat : (Nat.log 2 m : ℝ) ≤ 2 * log m := by
    have hpow : (2 : ℝ)^(Nat.log 2 m) ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 hm.ne'
    have h := log_le_log (by positivity) hpow
    rw [log_pow] at h
    linarith only [h, mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (Nat.log 2 m))]
  have hinner : ((1+C*(Nat.log 2 m+1) : ℕ) : ℝ) ≤ (1+3*(C : ℝ)) * log m := by
    push_cast
    have h := mul_le_mul_of_nonneg_left
      (by linarith only [hlogNat, hl] : (Nat.log 2 m : ℝ)+1 ≤ 3*log m) (Nat.cast_nonneg (α := ℝ) C)
    linarith only [h, hl]
  calc
    _ ≤ 2 * ((1+3*(C : ℝ)) * log m)^D :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hinner D) (by norm_num)
    _ = K * log m ^ D := by rw [mul_pow]; dsimp only [K]; ring
    _ ≤ _ := (le_inv_mul_iff₀ hK).mp ha

end Green27.M4.Trail
