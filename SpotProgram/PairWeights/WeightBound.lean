module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-! A size bound for integer certificates. Rounding all entries along
one line gives a short proof that no large coefficients are needed. -/
namespace Green27.PairWeights.Balance
open Finset

variable {I J G : Type*} [Fintype J] [AddCommGroup G]

def combine (r : J → G) : (J → ℤ) →+ G where
  toFun w := ∑ j, w j • r j
  map_zero' := by simp
  map_add' w v := by simp [add_smul, sum_add_distrib]

theorem combine_apply (r : J → I → ℤ) (w : J → ℤ) (i : I) :
    combine r w i = ∑ j, w j * r j i := by
  change (∑ j, w j • r j) i = _
  simp only [sum_apply, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_id]

lemma rem_bound (x : ℤ) {m : ℤ} (hm : 0 < m) :
    0 ≤ x - m * (x / m) ∧ x - m * (x / m) < m := by
  rw [← Int.emod_def]
  exact ⟨Int.emod_nonneg x hm.ne',Int.emod_lt_of_pos x hm⟩

/-- Removing any nonempty interval in the rounded path reduces the
maximum possible absolute value, including on negative coordinates. -/
private lemma shorten {m a b x : ℤ} (hm : 0 < m) (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ m) (hx : |x| ≤ m) :
    |x - (b*x/m - a*x/m)| < m := by
  have ra := rem_bound (a*x) hm
  have rb := rem_bound (b*x) hm
  have lo : 0 ≤ m-(b-a) := by omega
  have hi : m-(b-a) ≤ m-1 := by omega
  have left := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 lo
  have right := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 lo
  have top := mul_le_mul_of_nonneg_right hi hm.le
  apply abs_lt.mpr
  constructor
  · apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [left,top,rb.1,ra.2]
  · apply lt_of_mul_lt_mul_left _ hm.le
    linarith only [right,top,ra.1,rb.2]

lemma residual {r : J → I → ℤ} (hr : ∀ j i, |r j i| ≤ 2)
    {d : I → ℤ} (hd : ∀ i, |d i| ≤ 1) {w : J → ℤ} {q : ℕ}
    (eq : combine r w = q • d) {m : ℤ} (hm : 0 < m) (t : ℤ) (i : I) :
    |combine r (fun j => t*w j/m) i - t*(q:ℤ)/m * d i| ≤ 2*(Fintype.card J:ℤ)+1 := by
  let err (z : ℤ) := t*z - m*(t*z/m)
  have cost (z : ℤ) : |err z| ≤ m := by
    have e := rem_bound (t*z) hm
    exact (abs_of_nonneg e.1).trans_le e.2.le
  have hq : |err q * d i| ≤ m := by
    rw [abs_mul]
    exact (mul_le_mul (cost q) (hd i) (abs_nonneg _) hm.le).trans_eq (mul_one _)
  have hw : |∑ j, err (w j) * r j i| ≤ (Fintype.card J : ℤ)*(m*2) := by
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _j : J, m*2 := sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (cost _) (hr j i) (abs_nonneg _) hm.le
      _ = _ := by simp
  have src := congrFun eq i
  rw [combine_apply,Pi.smul_apply,nsmul_eq_mul] at src
  have identity : m * (combine r (fun j => t*w j/m) i - t*(q:ℤ)/m * d i) =
      err q * d i - ∑ j, err (w j) * r j i := by
    rw [combine_apply]
    simp only [err, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, src]
    ring
  apply le_of_mul_le_mul_left _ hm
  rw [show ∀ z : ℤ, m * |z| = |m*z| from fun z => by rw [abs_mul,abs_of_pos hm], identity]
  rw [abs_le] at hq hw ⊢
  constructor <;> linarith only [hq,hw]

/-- For r columns with entries of magnitude at most 2 and a target q·d
with unit coordinates, one can use coefficients below (q+1)(4r+3)^n. -/
theorem small_lift [Fintype I] {r : J → I → ℤ} (hr : ∀ j i, |r j i| ≤ 2)
    {d : I → ℤ} (hd : ∀ i, |d i| ≤ 1) {q : ℕ}
    (h : ∃ w, combine r w = q • d) :
    ∃ w, combine r w = q • d ∧ ∀ j,
      (w j).natAbs < (q+1) * (4 * Fintype.card J + 3) ^ Fintype.card I := by
  classical
  have feasible : ∃ m : ℕ, ∃ w, combine r w = q • d ∧ ∀ j, (w j).natAbs ≤ m := by
    obtain ⟨w,hw⟩ := h
    exact ⟨univ.sup (fun j => (w j).natAbs),w,hw,fun j =>
      le_sup (f := fun j => (w j).natAbs) (mem_univ j)⟩
  let m := Nat.find feasible
  obtain ⟨w,hw,le⟩ := Nat.find_spec feasible
  suffices m < (q+1) * (4 * Fintype.card J + 3) ^ Fintype.card I from
    ⟨w,hw,fun j => (le j).trans_lt this⟩
  by_contra! big
  have pos : 0 < m := lt_of_lt_of_le (by positivity) big
  have hm : (0:ℤ) < m := by exact_mod_cast pos
  let R : ℤ := 2*(Fintype.card J:ℤ)+1
  let box := Icc (-R) R
  let path (t : Fin (m+1)) (j : J) := (t.val:ℤ)*w j / m
  let z (t : Fin (m+1)) := (t.val:ℤ)*q / m
  have hz (t : Fin (m+1)) : z t ∈ Icc (0:ℤ) q := by
    have ht : (t.val:ℤ) ≤ m := by omega
    refine mem_Icc.mpr ⟨Int.ediv_nonneg (by positivity) hm.le,?_⟩
    exact Int.ediv_le_of_le_mul hm (by rw [mul_comm (q:ℤ)]; gcongr)
  let code (t : Fin (m+1)) : (Icc (0:ℤ) q) × (I → box) :=
    (⟨z t,hz t⟩,fun i => ⟨combine r (path t) i - z t*d i,
      mem_Icc.mpr (abs_le.mp (residual hr hd hw hm t.val i))⟩)
  obtain ⟨a,b,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code (by
    have hc : box.card = 4 * Fintype.card J + 3 := by
      rw [show box = Icc (-R) R from rfl,Int.card_Icc]
      unfold R
      omega
    have hz' : (Icc (0:ℤ) q).card = q+1 := by rw [Int.card_Icc]; omega
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,
      Fintype.card_fin,hc,hz']
    exact Nat.lt_succ_of_le big)
  have reduce (a b : Fin (m+1)) (lt : a < b) (same : code a = code b) : False := by
    have hzab : z a = z b := congrArg (fun c => c.1.val) same
    have same_balance : combine r (path a) = combine r (path b) := by
      funext i
      have e : combine r (path a) i - z a*d i = combine r (path b) i - z b*d i :=
        congrArg (fun c => (c.2 i).val) same
      rw [hzab] at e
      exact sub_left_inj.mp e
    apply Nat.find_min feasible (show m-1 < m by omega)
    refine ⟨w - (path b - path a), by rw [map_sub,map_sub,same_balance,sub_self,sub_zero,hw],?_⟩
    intro j
    have hj : |w j| ≤ (m:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast le j
    have hlt : (a.val:ℤ) < b.val := by exact_mod_cast (show a.val < b.val from lt)
    have cut := shorten hm (Int.natCast_nonneg a.val) hlt (by omega) hj
    rw [← Int.natCast_natAbs] at cut
    simp only [Pi.sub_apply,path]
    omega
  exact (lt_or_gt_of_ne ne).elim (fun lt => reduce _ _ lt eq) (fun lt => reduce _ _ lt eq.symm)

end Green27.PairWeights.Balance
