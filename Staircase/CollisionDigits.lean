import Staircase.M4Cost

open Finset Real

namespace Green27.M4

lemma power_ball_log {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : Finset G) {n : ℕ} (hn : 2 ≤ n) (e : ℕ) :
    log (ball (n^e) P).card ≤ (2*(P.card : ℝ)+1) * ((e : ℝ)+1) * log (2*n) := by
  have hpos := card_pos.mpr (show (ball (n^e) P).Nonempty from ⟨0, zero_ball ..⟩)
  have hpow : 1 ≤ n^e := one_le_pow₀ (by omega)
  have hu : n^e + 1 ≤ (2*n)^(e+1) := by
    calc
      n^e + 1 ≤ 2 * n^e := by omega
      _ ≤ (2*n) * n^e := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2*n) * (2*n)^e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (2*n)^(e+1) := (pow_succ' _ _).symm
  have hb := (small_ball_card P (n^e)).trans (Nat.pow_le_pow_left hu _)
  apply (log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hb)).trans
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  push_cast
  exact le_of_eq (by ring)

end Green27.M4
