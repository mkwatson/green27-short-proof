import Staircase.Coordinates
import HFold.General

open Finset

namespace HFold.Table

variable {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G] {h : ℕ}

private lemma bin_bounds {k a b q : ℕ} (hq : 0 < q) (he : k * a / q = k * b / q) :
    -(q : ℤ) < (k : ℤ) * ((a : ℤ) - b) ∧ (k : ℤ) * ((a : ℤ) - b) < q := by
  have ha := Nat.div_mul_le_self (k * a) q
  have hb := Nat.div_mul_le_self (k * b) q
  have hau := Nat.lt_div_mul_add (a := k * a) hq
  have hbu := Nat.lt_div_mul_add (a := k * b) hq
  rw [he] at ha hau
  have hal : (↑(k * b / q * q : ℕ) : ℤ) ≤ (k : ℤ) * a := by exact_mod_cast ha
  have hbl : (↑(k * b / q * q : ℕ) : ℤ) ≤ (k : ℤ) * b := by exact_mod_cast hb
  have hau' : (k : ℤ) * a < (↑(k * b / q * q : ℕ) : ℤ) + q := by exact_mod_cast hau
  have hbu' : (k : ℤ) * b < (↑(k * b / q * q : ℕ) : ℤ) + q := by exact_mod_cast hbu
  rw [mul_sub]
  constructor <;> linarith only [hal, hbl, hau', hbu']

lemma separate_pair {S : Finset G} (hh : 2 ≤ h)
    (hS : (2 * h) ^ S.card < (Nat.card G).minFac) {x y : S} (hxy : x ≠ y) :
    ∃ w : S → ℤ, w x ≠ w y ∧ ∀ u v : Fin h → S,
      (∑ i, (u i).val) = (∑ i, (v i).val) → (∑ i, w (u i)) = ∑ i, w (v i) := by
  classical
  have hne : x.val ≠ y.val := fun e => hxy (Subtype.ext e)
  obtain ⟨q, hq, f, hf⟩ := Green27.Rectangle.coordinate hne
  have hq0 : 0 < q := by omega
  let : NeZero q := ⟨hq0.ne'⟩
  let : Nonempty (Fin h) := ⟨⟨0, by omega⟩⟩
  let P := (Nat.card G).minFac
  let bin : Fin P → S → Fin (2 * h) := fun a z =>
    ⟨(2 * h) * (a.val • f z.val).val / q,
      (Nat.div_lt_iff_lt_mul hq0).mpr
        (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by omega))⟩
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using hS)
  obtain ⟨a, b, hab, hbin⟩ : ∃ a b : Fin P, b.val < a.val ∧ bin a = bin b := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨j, i, hlt, he.symm⟩
    · exact ⟨i, j, hlt, he⟩
  let m := a.val - b.val
  let w : S → ℤ := fun z => ((a.val • f z.val).val : ℤ) - (b.val • f z.val).val
  have hcast (z : S) : (w z : ZMod q) = m • f z.val := by
    simp only [w, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    apply sub_eq_iff_eq_add.mpr
    rw [← add_nsmul, Nat.sub_add_cancel hab.le]
  have bound (z : S) :
      -(q : ℤ) < (↑(2 * h : ℕ) : ℤ) * w z ∧ (↑(2 * h : ℕ) : ℤ) * w z < q :=
    bin_bounds hq0 (congrArg Fin.val (congrFun hbin z))
  refine ⟨w, ?_, ?_⟩
  · intro heq
    have hzero : m • f (x.val - y.val) = 0 := by
      rw [map_sub, smul_sub, ← hcast, ← hcast, heq, sub_self]
    have hone : addOrderOf (f (x.val - y.val)) ≠ 1 := by
      rw [Ne, AddMonoid.addOrderOf_eq_one_iff, map_sub, sub_eq_zero]
      exact hf
    have hpos := addOrderOf_pos (f (x.val - y.val))
    have hdvd : addOrderOf (f (x.val - y.val)) ∣ Nat.card G :=
      addOrderOf_dvd_of_nsmul_eq_zero (by rw [← map_nsmul, card_nsmul_eq_zero', map_zero])
    have hm : P ≤ m := (Nat.minFac_le_of_dvd (by omega) hdvd).trans
      (addOrderOf_le_of_nsmul_eq_zero (Nat.sub_pos_of_lt hab) hzero)
    exact a.isLt.not_ge (hm.trans (Nat.sub_le _ _))
  · intro u v heq
    have cast_sum (z : Fin h → S) :
        (↑(∑ i, w (z i)) : ZMod q) = m • f (∑ i, (z i).val) := by
      simp only [Int.cast_sum, hcast, map_sum, smul_sum]
    have hd : (q : ℤ) ∣ ((∑ i, w (u i)) - ∑ i, w (v i)) := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
      rw [Int.cast_sub, cast_sum, cast_sum, heq, sub_self]
    have sum_bounds (z : Fin h → S) :
        -(q : ℤ) < 2 * (∑ i, w (z i)) ∧ 2 * (∑ i, w (z i)) < q := by
      have hscale : (∑ i, (↑(2 * h : ℕ) : ℤ) * w (z i)) =
          (h : ℤ) * (2 * (∑ i, w (z i))) := by
        rw [← Finset.mul_sum]
        push_cast
        ring
      have hlo : (h : ℤ) * -(q : ℤ) < (h : ℤ) * (2 * (∑ i, w (z i))) := by
        rw [← hscale]
        calc
          _ = ∑ _ : Fin h, -(q : ℤ) := by simp
          _ < _ := sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (bound (z i)).1)
      have hhi : (h : ℤ) * (2 * (∑ i, w (z i))) < (h : ℤ) * q := by
        rw [← hscale]
        calc
          _ < ∑ _ : Fin h, (q : ℤ) :=
            sum_lt_sum_of_nonempty univ_nonempty (fun i _ => (bound (z i)).2)
          _ = _ := by simp
      have hh0 : (0 : ℤ) ≤ h := by positivity
      exact ⟨lt_of_not_ge (fun hn => hlo.not_ge (mul_le_mul_of_nonneg_left hn hh0)),
        lt_of_not_ge (fun hn => hhi.not_ge (mul_le_mul_of_nonneg_left hn hh0))⟩
    apply sub_eq_zero.mp
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by
      obtain ⟨hu₁, hu₂⟩ := sum_bounds u
      obtain ⟨hv₁, hv₂⟩ := sum_bounds v
      omega)


end HFold.Table
