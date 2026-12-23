module

public import SpotProgram.InverseColumns

@[expose] public section

/-!
# Scale and counting bounds for the free columns

The integer logarithm controls the side lengths and the number of possible
traces of a small external sumset.
-/
namespace Spot.Inverse
open Finset Green27 Spot.Inverse.Frame
open scoped Pointwise Classical
noncomputable section
variable {m p l : ℕ}

lemma scale_choice {e : ℕ} (he₁ : 1 ≤ e) (he₂ : e ≤ 13) (hl : 128^e ≤ l) :
    ∃ m : ℕ, 128 ≤ m ∧ m^e ≤ l ∧ l+1 ≤ 2*m^e := by
  have he : ∃ j : ℕ, l < (j+1)^e := ⟨l,(Nat.lt_succ_self _).trans_le
    ((pow_one _).symm.le.trans (Nat.pow_le_pow_right (Nat.succ_pos _) he₁))⟩
  let m := Nat.find he
  have hm : l < (m+1)^e := Nat.find_spec he
  have h₁ : 128 ≤ m := by
    by_contra! h
    exact hm.not_ge ((Nat.pow_le_pow_left h _).trans hl)
  have h₂ : m^e ≤ l := by
    by_contra! h
    have hx : m ≤ m-1 := Nat.find_min' he (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)])
    omega
  refine ⟨m,h₁,h₂,hm.trans_le ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 32^e)
  rw [← mul_pow]
  exact (Nat.pow_le_pow_left (by omega : 32*(m+1) ≤ 33*m) e).trans (by
    rw [mul_pow,← mul_assoc]
    apply Nat.mul_le_mul_right
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 32^(13-e))
    calc
      _ ≤ 33^e * 33^(13-e) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 33^13 := by rw [← pow_add,Nat.add_sub_of_le he₂]
      _ ≤ 32^13 * 2 := by decide
      _ = _ := by rw [mul_right_comm (32^e),← pow_add,Nat.add_sub_of_le he₂])

lemma room (hm : 128 ≤ m) (hp : p.Prime) (hl : m^6 ≤ Nat.log 2 p) :
    m^12*m^4 < p := by
  have h : 16*m ≤ m^6 := by
    calc
      _ ≤ m^2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  rw [← pow_add]
  apply (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide : 12+4 ≠ 0)).trans_le
  rw [← pow_mul,mul_comm m]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (h.trans hl)).trans
    (Nat.pow_log_le_self _ hp.ne_zero)

lemma word_budget (hm : 128 ≤ m) :
    (((m^12*m^4)^(m^7) * (m^12)^(m^8/16)) * (m^11)^(m^8)) < (m^12)^(m^8) := by
  rw [← pow_add,← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_add,← pow_add]
  apply Nat.pow_lt_pow_right (by omega : 1 < m)
  have h : 128*m^7 ≤ m^8 := (Nat.mul_le_mul_right _ hm).trans_eq (by ring)
  have h₀ : 0 < m^8 := pow_pos (by omega) _
  omega

lemma column_budget (hm : 128 ≤ m) :
    2*((m^7)^2*2) + (m^8/16)*m^4 ≤ m^11*m^4 := by
  have h₁ : m^8 ≤ m^10 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ 2*((m^7)^2*2) + m^10*m^4 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.div_le_self _ _).trans h₁)) _
    _ = 5*m^14 := by ring
    _ ≤ m*m^14 := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end
end Spot.Inverse
