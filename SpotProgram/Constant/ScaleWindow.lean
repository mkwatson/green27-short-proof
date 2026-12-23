module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Green27.Constant

open Finset Real

noncomputable def K (n : ℕ) : ℕ := ⌈√(n : ℝ)⌉₊

noncomputable def density (k t : ℕ) : ℝ := (k : ℝ)^2 / t

noncomputable def gauge (n : ℕ) : ℝ := exp (log n / 256)

noncomputable def degreeCut (n : ℕ) : ℕ := ⌈gauge n ^ 138⌉₊

noncomputable def top (n : ℕ) : ℕ := Nat.log 2 ⌊gauge n ^ 10⌋₊ + 1

theorem K_le_self (n : ℕ) : K n ≤ n := by
  by_cases hn : n = 0
  · simp [hn, K]
  apply Nat.ceil_le.mpr
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  simpa only [pow_one] using pow_le_pow_right₀ h (show 1 ≤ 2 by decide)

theorem K_pos {n : ℕ} (hn : 0 < n) : 0 < K n :=
  Nat.ceil_pos.mpr (sqrt_pos.mpr (by exact_mod_cast hn))

theorem K_le {n : ℕ} (hn : 0 < n) : (K n : ℝ) ≤ 2 * √(n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn.ne'
  have hs : (1 : ℝ) ≤ √(n : ℝ) := by simpa using sqrt_le_sqrt hn'
  have hceil : (K n : ℝ) < √(n : ℝ) + 1 := Nat.ceil_lt_add_one (sqrt_nonneg _)
  linarith only [hs, hceil]

theorem card_le_K_sq (n : ℕ) : n ≤ K n ^ 2 := by
  have h := pow_le_pow_left₀ (sqrt_nonneg (n : ℝ)) (Nat.le_ceil (√(n : ℝ))) 2
  rw [sq_sqrt (Nat.cast_nonneg _)] at h
  exact_mod_cast h

private theorem gauge_pos (n : ℕ) : 0 < gauge n := exp_pos _

theorem gauge_pow {n : ℕ} (hn : 0 < n) : gauge n ^ 256 = n := by
  rw [gauge, ← exp_nat_mul]
  convert exp_log (show (0 : ℝ) < n by exact_mod_cast hn) using 2
  ring

private theorem sqrt_eq_gauge {n : ℕ} (hn : 0 < n) : √(n : ℝ) = gauge n ^ 128 := by
  have h : (gauge n ^ 128)^2 = (n : ℝ) := by
    rw [← pow_mul]
    exact gauge_pow hn
  rw [← h, sqrt_sq (pow_nonneg (gauge_pos n).le _)]

/-- The range of lengths and scales used at the first failure of the sumset bound. -/
structure Window (n t J : ℕ) : Prop where
  positive : 0 < n
  large : 128 ≤ gauge n
  log_le : log n ≤ 8 * gauge n
  bottom : ((2^J : ℕ) : ℝ) ≤ gauge n ^ 10
  tpos : 1 ≤ t
  length : t ≤ K n
  ratio : (K n : ℝ) / t ≤ gauge n ^ 2

namespace Window

variable {n t J : ℕ} (h : Window n t J)
include h

theorem one : 1 ≤ gauge n := (by norm_num : (1 : ℝ) ≤ 128).trans h.large

theorem k_lower : gauge n ^ 128 ≤ (K n : ℝ) := by
  rw [← sqrt_eq_gauge h.positive]
  exact Nat.le_ceil _

theorem d_upper : density (K n) t ≤ 2 * gauge n ^ 130 := by
  have hk := K_le h.positive
  rw [sqrt_eq_gauge h.positive] at hk
  calc
    density (K n) t = ((K n : ℝ) / t) * K n := by unfold density; ring
    _ ≤ gauge n ^ 2 * (2 * gauge n ^ 128) :=
      mul_le_mul h.ratio hk (by positivity) (by positivity)
    _ = 2 * gauge n ^ 130 := by ring

theorem k_le_d : (K n : ℝ) ≤ density (K n) t := by
  have ht : (0 : ℝ) < t := by exact_mod_cast Nat.zero_lt_one.trans_le h.tpos
  have htk : (t : ℝ) ≤ K n := by exact_mod_cast h.length
  apply (le_div_iff₀ ht).mpr
  simpa only [pow_two] using mul_le_mul_of_nonneg_left htk (Nat.cast_nonneg (K n))

theorem t_lower : gauge n ^ 126 ≤ (t : ℝ) := by
  have ht : (0 : ℝ) < t := by exact_mod_cast Nat.zero_lt_one.trans_le h.tpos
  have hg : 0 < gauge n ^ 2 := pow_pos (gauge_pos n) _
  apply (mul_le_mul_iff_right₀ hg).mp
  calc
    gauge n ^ 2 * gauge n ^ 126 = gauge n ^ 128 := (pow_add (gauge n) 2 126).symm
    _ ≤ K n := h.k_lower
    _ ≤ gauge n ^ 2 * (t : ℝ) := by
      simpa only [mul_comm] using (div_le_iff₀ ht).mp h.ratio

theorem t_large : 128 ≤ t := by
  have hg : gauge n ≤ gauge n ^ 126 :=
    le_self_pow₀ h.one (by decide : 126 ≠ 0)
  exact_mod_cast h.large.trans (hg.trans h.t_lower)

theorem j_lt : J < top n := by
  have hfloor := Nat.le_floor h.bottom
  exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide : 1 < 2) hfloor)

theorem scale {j : ℕ} (hj : j < top n) : 2^j ≤ t ∧ (2 : ℝ)^j ≤ gauge n ^ 10 := by
  have hfloor : 1 ≤ ⌊gauge n ^ 10⌋₊ := by
    apply Nat.le_floor
    simpa using (one_le_pow₀ h.one : (1 : ℝ) ≤ gauge n ^ 10)
  have hj' : j ≤ Nat.log 2 ⌊gauge n ^ 10⌋₊ := Nat.le_of_lt_succ hj
  have hd := Nat.pow_le_of_le_log (Nat.ne_of_gt hfloor) hj'
  have hr : (2 : ℝ)^j ≤ gauge n ^ 10 := by
    have hc : (2 : ℝ)^j ≤ (⌊gauge n ^ 10⌋₊ : ℕ) := by exact_mod_cast hd
    exact hc.trans (Nat.floor_le (pow_nonneg (gauge_pos n).le _))
  have ht := hr.trans ((pow_le_pow_right₀ h.one (by decide : 10 ≤ 126)).trans h.t_lower)
  exact ⟨by exact_mod_cast ht, hr⟩

theorem cut : degreeCut n ≤ 2^(top n) * K n := by
  have hlt : ⌊gauge n ^ 10⌋₊ < 2^(top n) :=
    Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have hg : gauge n ^ 10 ≤ ((2^(top n) : ℕ) : ℝ) :=
    ((Nat.floor_lt (pow_nonneg (gauge_pos n).le _)).mp hlt).le
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hg
  apply Nat.ceil_le.mpr
  push_cast
  calc
    gauge n ^ 138 = gauge n ^ 10 * gauge n ^ 128 := pow_add (gauge n) 10 128
    _ ≤ (2 : ℝ)^(top n) * K n := by
      apply mul_le_mul hg h.k_lower (pow_nonneg (gauge_pos n).le _) (by positivity)

theorem levels : (top n : ℝ) ≤ 3 * gauge n := by
  let j := Nat.log 2 ⌊gauge n ^ 10⌋₊
  have hj : j < top n := Nat.lt_succ_self j
  have hpower := Real.log_le_log (show 0 < (2 : ℝ)^j by positivity) (h.scale hj).2
  rw [log_pow, log_pow] at hpower
  norm_num at hpower
  have hlog := log_le_sub_one_of_pos (div_pos (gauge_pos n) (by norm_num : (0 : ℝ) < 128))
  have h128 : log (128 : ℝ) = 7 * log 2 := by
    rw [show (128 : ℝ) = 2 ^ (7 : ℕ) by norm_num, log_pow]
    norm_num
  rw [log_div (gauge_pos n).ne' (by norm_num), h128] at hlog
  have hhalf : (1 : ℝ) / 2 ≤ log 2 := by
    have he := log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [log_div one_ne_zero (by norm_num), log_one] at he
    linarith only [he]
  have hlog2 : log 2 ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hjlog := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg j)
  change (↑(j+1) : ℝ) ≤ 3 * gauge n
  push_cast
  linarith only [h.large, hpower, hlog, hjlog, hlog2]

end Window

theorem window_large (J : ℕ) (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t, 1 ≤ t → t ≤ K n →
      (K n : ℝ) / t ≤ gauge n ^ 2 → Window n t J ∧ C ≤ gauge n := by
  let M : ℝ := max 512 (max C ((2^J : ℕ) : ℝ))
  let N : ℕ := ⌈exp (256 * M)⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (exp_pos _)
  refine ⟨N, fun n hn t ht hk hr => ?_⟩
  let z : ℝ := log n / 256
  have hexp : exp (256 * M) ≤ (n : ℝ) :=
    (Nat.le_ceil (exp (256 * M))).trans (by exact_mod_cast hn)
  have hlog := Real.log_le_log (exp_pos _) hexp
  rw [log_exp] at hlog
  have hM : M ≤ z := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).mpr
    linarith only [hlog]
  have hz : 512 ≤ z := (le_max_left _ _).trans hM
  have hzg : z ≤ gauge n := by
    change z ≤ exp z
    linarith only [add_one_le_exp z]
  have hx : 0 ≤ z := by linarith only [hz]
  have hprod := mul_nonneg hx (show 0 ≤ z - 512 by linarith only [hz])
  have hquad := quadratic_le_exp_of_nonneg hx
  have hzlog : log n = 256 * z := by unfold z; ring
  have hlogg : log n ≤ gauge n := by
    rw [hzlog]
    change 256 * z ≤ exp z
    nlinarith only [hx, hprod, hquad]
  have hMg := hM.trans hzg
  have hlarge := hz.trans hzg
  have hmax : max C ((2^J : ℕ) : ℝ) ≤ gauge n := (le_max_right _ _).trans hMg
  exact ⟨⟨hN.trans_le hn, (by norm_num : (128 : ℝ) ≤ 512).trans (hz.trans hzg),
    (by linarith only [hlogg,hlarge]), ((le_max_right _ _).trans hmax).trans (le_self_pow₀ (by linarith only [hlarge]) (by decide)), ht, hk, hr⟩, (le_max_left _ _).trans hmax⟩

end Green27.Constant
