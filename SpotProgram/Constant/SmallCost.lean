module

public import SpotProgram.Constant.ScaleWindow

@[expose] public section

namespace Green27.Constant

open Real

/-- Bound the total cost of coefficients of the marked letters across the scale levels. -/
theorem small_cost {N t J r a b d : ℕ} (reg : Window N t J)
    (hl : 2048 + (b : ℝ) + (d : ℝ) ≤ 12 * gauge N)
    (hr1 : 1 ≤ r) (hr : log r ≤ (4 + 2 * log N) * (40 * log N + 1))
    (ha : (a : ℝ) ≤ gauge N ^ 120) :
    ((top N : ℝ) + 1) *
      ((a : ℝ) * log ((a + t^b * 2^(1+d*top N) * (16*r+1) + 1 : ℕ) : ℝ)) ≤ t := by
  let x := gauge N
  let e : ℕ := 1 + d * top N
  let z : ℕ := a + t^b * 2^e * (16*r+1) + 1
  change ((top N : ℝ) + 1) * ((a : ℝ) * log (z : ℝ)) ≤ t
  have hb0 : 0 ≤ (b : ℝ) := Nat.cast_nonneg _
  have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hx : 160 ≤ x := by linarith only [hl, hb0, hd0]
  have hb : (b : ℝ) ≤ 12*x := by linarith only [hl, hd0]
  have hd : (d : ℝ) ≤ 12*x := by linarith only [hl, hb0]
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
  have hlogt : log t ≤ 8*x :=
    (log_le_log ht0 (by exact_mod_cast reg.length.trans (K_le_self N))).trans reg.log_le
  have hbits := mul_le_mul hb hlogt (log_nonneg ht1) (by positivity)
  have he : (e : ℝ) ≤ 1 + 36 * x^2 := by
    have hh := mul_le_mul hd reg.levels (Nat.cast_nonneg (top N)) (by positivity)
    dsimp [e]
    push_cast
    nlinarith only [hh]
  have hlog2 : log 2 ≤ 2 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hloge := mul_le_mul he hlog2 (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) (by positivity)
  have hlog17 : log 17 ≤ 17 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 17)]
  have hlogN0 : 0 ≤ log N := log_nonneg (by exact_mod_cast Nat.one_le_of_lt reg.positive)
  have hlogr : log r ≤ 8800 * x^2 := by
    have hf : 4 + 2 * log N ≤ 17*x := by linarith only [reg.log_le, hx]
    have hg : 40 * log N + 1 ≤ 513*x := by linarith only [reg.log_le, hx]
    have hm := mul_le_mul hf hg (by positivity) (by positivity)
    nlinarith only [hr, hm]
  have hxsq : x ≤ x^2 := le_self_pow₀ hx1 (by decide : 2 ≠ 0)
  have hxsq1 : 1 ≤ x^2 := one_le_pow₀ hx1
  have hzlog : log (z : ℝ) ≤ x^4 := by
    calc
      log (z : ℝ) ≤ 10000 * x^2 := by
        nlinarith only [hlog, hloga, hbits, hloge, hlog17, hlogr, hxsq, hxsq1]
      _ ≤ x^2 * x^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hx, sq_nonneg (x-160)]) (pow_nonneg hx0 _)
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

end Green27.Constant
