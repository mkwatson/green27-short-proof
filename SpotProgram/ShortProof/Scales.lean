module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Green27.ShortProof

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

/-- The range of lengths and scales used at the maximizing length. -/
structure Window (n t J : ℕ) : Prop where
  positive : 0 < n
  large : 128 ≤ gauge n
  log_le : log n ≤ gauge n
  bottom : ((2^J : ℕ) : ℝ) ≤ gauge n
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

theorem j_lt : J < top n := by
  have hg : gauge n ≤ gauge n ^ 10 := le_self_pow₀ h.one (by decide : 10 ≠ 0)
  have hfloor := Nat.le_floor (h.bottom.trans hg)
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
  have hlog : log (gauge n) ≤ gauge n / 256 := by
    rw [gauge,log_exp]
    exact div_le_div_of_nonneg_right h.log_le (by norm_num)
  have hhalf : (1 : ℝ) / 2 ≤ log 2 := by
    have he := log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [log_div one_ne_zero (by norm_num), log_one] at he
    linarith only [he]
  have hjlog := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg j)
  change (↑(j+1) : ℝ) ≤ 3 * gauge n
  push_cast
  linarith only [h.large, hpower, hlog, hjlog]

end Window

end Green27.ShortProof

namespace Green27.ShortProof

open Real

/-- Bound the total cost of coefficients of the marked letters across the scale levels. -/
theorem small_cost {N t J r a b d : ℕ} (reg : Window N t J)
    (hl : 1000000 + (b : ℝ) + (d : ℝ) ≤ gauge N)
    (hr1 : 1 ≤ r) (hr : log r ≤ (4 + 2 * log N) * (1024 * log N + 1))
    (ha : (a : ℝ) ≤ gauge N ^ 120) :
    ((top N : ℝ) + 1) *
      ((a : ℝ) * log ((a + t^b * 2^(1+d*top N) * (16*r+1) + 1 : ℕ) : ℝ)) ≤ t := by
  let x := gauge N
  let e : ℕ := 1 + d * top N
  let z : ℕ := a + t^b * 2^e * (16*r+1) + 1
  change ((top N : ℝ) + 1) * ((a : ℝ) * log (z : ℝ)) ≤ t
  have hb0 : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hx : 1000000 ≤ x := by linarith only [hl, hb0, hd0]
  have hb : (b : ℝ) ≤ x := by linarith only [hl, hd0]
  have hd : (d : ℝ) ≤ x := by linarith only [hl, hb0]
  have hx1 : 1 ≤ x := reg.one
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast reg.tpos
  have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht1
  have hz1 : (1 : ℝ) ≤ z := by
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le (a + t^b * 2^e * (16*r+1))))
  have hzlog0 := log_nonneg hz1

  -- Bound the coefficient count by a product whose logarithm splits into four costs.
  let m : ℝ := (t : ℝ)^b * (2 : ℝ)^e
  let y : ℝ := r
  have hm1 : 1 ≤ m := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ ht1) (one_le_pow₀ (by norm_num))
  have hy1 : 1 ≤ y := by
    change (1 : ℝ) ≤ (r : ℝ)
    exact_mod_cast hr1
  have hm0 : 0 < m := zero_lt_one.trans_le hm1
  have hy0 : 0 < y := zero_lt_one.trans_le hy1
  have hp1 : 1 ≤ m * (17*y) :=
    one_le_mul_of_one_le_of_one_le hm1 (by linarith only [hy1])
  have hzb : (z : ℝ) ≤ ((a : ℝ) + 2) * (m * (17*y)) := by
    dsimp [z]
    push_cast
    change (a : ℝ) + m * (16*y+1) + 1 ≤ _
    have hm := mul_le_mul_of_nonneg_left
      (show 16*y+1 ≤ 17*y by linarith only [hy1]) hm0.le
    have hlinks := mul_le_mul_of_nonneg_left hp1 (show 0 ≤ (a : ℝ) + 1 by positivity)
    linarith only [hm, hlinks]
  have hlog := log_le_log (zero_lt_one.trans_le hz1) hzb
  have hsplit :
      log (((a : ℝ) + 2) * (m * (17*y))) =
        log ((a : ℝ) + 2) + (b : ℝ) * log t + (e : ℝ) * log 2 + log 17 + log r := by
    rw [log_mul (by positivity) (by positivity), log_mul hm0.ne' (by positivity),
      log_mul (by norm_num : (17 : ℝ) ≠ 0) hy0.ne']
    unfold m y
    rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
    ring
  rw [hsplit] at hlog

  have ha2 : (a : ℝ) + 2 ≤ x ^ 121 := by
    have hp : 1 ≤ x ^ 120 := one_le_pow₀ hx1
    calc
      (a : ℝ) + 2 ≤ 3 * x^120 := by linarith only [ha, hp]
      _ ≤ x * x^120 := mul_le_mul_of_nonneg_right (by linarith only [hx]) (pow_nonneg hx0 _)
      _ = x^121 := (pow_succ' x 120).symm
  have hloga : log ((a : ℝ) + 2) ≤ 121 * x := by
    have hh := log_le_log (by positivity : 0 < (a : ℝ) + 2) ha2
    rw [log_pow] at hh
    norm_num at hh
    linarith only [hh, log_le_sub_one_of_pos (zero_lt_one.trans_le hx1)]
  have hlogt : log t ≤ x :=
    (log_le_log ht0 (by exact_mod_cast reg.length.trans (K_le_self N))).trans reg.log_le
  have hbits := mul_le_mul hb hlogt (log_nonneg ht1) hx0
  have he : (e : ℝ) ≤ 1 + 3 * x^2 := by
    have hh := mul_le_mul hd reg.levels (Nat.cast_nonneg (top N)) hx0
    dsimp [e]
    push_cast
    nlinarith only [hh]
  have hlog2 : log 2 ≤ 2 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hloge := mul_le_mul he hlog2 (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  have hlog17 : log 17 ≤ 17 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17)]
  have hlogN0 : 0 ≤ log N := log_nonneg (by exact_mod_cast Nat.one_le_of_lt reg.positive)
  have hlogr : log r ≤ 6150 * x^2 := by
    have hf : 4 + 2 * log N ≤ 6*x := by linarith only [reg.log_le, hx1]
    have hg : 1024 * log N + 1 ≤ 1025*x := by linarith only [reg.log_le, hx1]
    have hm := mul_le_mul hf hg (by positivity) (by positivity)
    nlinarith only [hr, hm]
  have hxsq : x ≤ x^2 := le_self_pow₀ hx1 (by decide : 2 ≠ 0)
  have hxsq1 : 1 ≤ x^2 := one_le_pow₀ hx1
  have hzlog : log (z : ℝ) ≤ x^4 := by
    calc
      log (z : ℝ) ≤ 50000 * x^2 := by
        nlinarith only [hlog, hloga, hbits, hloge, hlog17, hlogr, hxsq, hxsq1]
      _ ≤ x^2 * x^2 :=
        mul_le_mul_of_nonneg_right (by linarith only [hx, hxsq]) (pow_nonneg hx0 _)
      _ = x^4 := by ring
  have htop : (top N : ℝ) + 1 ≤ x^2 := by
    have hh := mul_le_mul_of_nonneg_right (show 4 ≤ x by linarith only [hx]) hx0
    nlinarith only [reg.levels, hh, hx1]
  have hag := mul_le_mul ha hzlog hzlog0 (pow_nonneg hx0 120)
  calc
    ((top N : ℝ)+1) * ((a : ℝ) * log (z : ℝ)) ≤ x^2 * (x^120 * x^4) :=
      mul_le_mul htop hag (by positivity) (pow_nonneg hx0 2)
    _ = x^126 := by ring
    _ ≤ t := reg.t_lower

end Green27.ShortProof
