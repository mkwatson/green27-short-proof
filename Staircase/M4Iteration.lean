import Staircase.Support
open Finset Real
open scoped Pointwise
namespace Green27.M4
noncomputable section

def scale_from (j : ℕ) (K : ℝ) (m : ℕ) := j + ⌈K * log m⌉₊
def cost (n m : ℕ) := (m:ℝ) ^ (2/5:ℝ) * log (2*n)^5

lemma log_two_mul {n : ℕ} (hn : 2 ≤ n) : 1 ≤ log (2*n) := by
  have h := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at h
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  rw [log_mul (by norm_num) (by linarith)]
  norm_num at h
  linarith [log_le_log (by norm_num) hn']

lemma scale_drop_from (j : ℕ) {m m' d : ℕ} {q K : ℝ} (hk : 0 < K) (hq : 0 < q)
    (hK : (d:ℝ)+1 ≤ K * -log q) (hm : 0 < m') (h : (m':ℝ) ≤ q*m) :
    scale_from j K m' + d ≤ scale_from j K m := by
  have hm' : (0:ℝ) < m' := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := pos_of_mul_pos_right (hm'.trans_le h) hq.le
  have hh := log_le_log hm' h
  rw [log_mul hq.ne' hm0.ne'] at hh
  have hx := Nat.ceil_lt_add_one (mul_nonneg hk.le (log_natCast_nonneg m'))
  have hy := Nat.le_ceil (K * log m)
  have hh' : ⌈K * log m'⌉₊ + d ≤ ⌈K * log m⌉₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_add]
    linarith [mul_le_mul_of_nonneg_left hh hk.le]
  unfold scale_from
  omega

lemma scale_bound_from (j : ℕ) {n m : ℕ} {K : ℝ} (hk : 0 < K) (hn : 2 ≤ n) (hm : 0 < m)
    (hmn : m ≤ n) : (scale_from j K m : ℝ) + 2 ≤ (K + (j:ℝ) + 3) * log (2*n) := by
  have hx := Nat.ceil_lt_add_one (mul_nonneg hk.le (log_natCast_nonneg m))
  have hmn' : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hu := log_le_log (Nat.cast_pos.mpr hm) (show (m:ℝ) ≤ 2*n by linarith)
  unfold scale_from
  push_cast
  nlinarith only [hx, mul_le_mul_of_nonneg_left hu hk.le, log_two_mul hn,
    mul_le_mul_of_nonneg_left (log_two_mul hn) (Nat.cast_nonneg (α:=ℝ) j)]

/-! The original scale starts at 16. -/
def scale (K : ℝ) (m : ℕ) := 16 + ⌈K * log m⌉₊

lemma scale_drop {m m' d : ℕ} {q K : ℝ} (hk : 0 < K) (hq : 0 < q)
    (hK : (d:ℝ)+1 ≤ K * -log q) (hm : 0 < m') (h : (m':ℝ) ≤ q*m) :
    scale K m' + d ≤ scale K m :=
  scale_drop_from 16 hk hq hK hm h

lemma scale_bound {n m : ℕ} {K : ℝ} (hk : 0 < K) (hn : 2 ≤ n) (hm : 0 < m)
    (hmn : m ≤ n) : (scale K m : ℝ) + 2 ≤ (K + 19) * log (2*n) := by
  simpa only [scale, scale_from, Nat.cast_ofNat, add_assoc, show (16:ℝ) + 3 = 19 by norm_num] using
    scale_bound_from 16 hk hn hm hmn

end
end Green27.M4
