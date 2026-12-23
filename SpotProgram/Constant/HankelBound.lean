module

public import SpotProgram.Constant.Hankel
public import SpotProgram.Constant.LongCover
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Nat.Choose.Central

/-! The rank exit, including the orbit step in arbitrary finite abelian groups. -/
@[expose] public section
namespace Green27.Constant.Hankel
open Finset Real Color
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
  {k m n : ℕ} {A B C : Finset G}

/-- Only the left alphabet contributes to the row bound. -/
theorem orbit_order
    (hB : B.Nonempty) (hC : C.Nonempty) (h : Closed B C) (hm : 0 < m)
    (hsize : (m • B).card < (m+n).choose m) :
    (Nat.card G).minFac ≤ (m • B + n • C).card := by
  classical
  let family : Set (Finset G) :=
    {U | U ⊆ B ∧ U.Nonempty ∧ ∃ V ⊆ C, V.Nonempty ∧ Closed U V}
  obtain ⟨U,⟨hUB,hU,V,hVC,hV,hUV⟩,hmin⟩ :=
    Finset.isWellFounded_ssubset.has_min family ⟨B,Subset.rfl,hB,C,Subset.rfl,hC,h⟩
  have hsmall : Minimal U V := ⟨hUV,fun X hX hx Y hY hy hxy =>
    hmin X ⟨hX.1.trans hUB,hx,Y,hY.trans hVC,hy,hxy⟩ hX⟩
  obtain ⟨v,hv⟩ := hV
  obtain ⟨w,hw⟩ := hU
  obtain ⟨r,hr,_,_,_,hwr⟩ := hUV w hw v hv
  have hs := saturate hsmall hw hm
    (lt_of_le_of_lt (card_le_card (nsmul_subset_nsmul_left hUB)) hsize)
  let S := m • U + n • V
  let z := m • w + n • v
  have orbit (i : ℕ) : z + i • (r-w) ∈ S := by
    induction i with
    | zero =>
      simpa [z,S] using add_mem_add (nsmul_mem_nsmul (n:=m) hw) (nsmul_mem_nsmul (n:=n) hv)
    | succ i ih =>
      have he := add_mem_add (hs _ ih) hr
      rw [add_right_comm, ← succ_nsmul, Nat.sub_add_cancel hm] at he
      rw [succ_nsmul, ← add_assoc, show z+i • (r-w)+(r-w) = z+i • (r-w)-w+r by abel]
      exact he
  let M := addOrderOf (r-w)
  have hm : M ≠ 1 := by
    intro e
    exact (sub_ne_zero.mpr hwr.symm) (AddMonoid.addOrderOf_eq_one_iff.mp e)
  let f (i : Fin M) : S := ⟨z+i.val • (r-w), orbit _⟩
  have ordered {i j : Fin M} (le : i.val ≤ j.val)
      (eq : i.val • (r-w) = j.val • (r-w)) : i = j := by
    have hzero : (j.val-i.val) • (r-w) = 0 := by
      apply add_right_cancel (b := i.val • (r-w))
      rw [← add_nsmul, Nat.sub_add_cancel le, eq, zero_add]
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hzero
    have hz := Nat.eq_zero_of_dvd_of_lt hdvd ((Nat.sub_le _ _).trans_lt j.isLt)
    exact Fin.ext (by omega)
  have hf : Function.Injective f := by
    intro i j e
    have eq := add_left_cancel (congrArg Subtype.val e)
    rcases le_total i.val j.val with le | ge
    · exact ordered le eq
    · exact (ordered ge eq.symm).symm
  have hcnt : M ≤ S.card := by
    simpa using Fintype.card_le_of_injective f hf
  have hminFac : (Nat.card G).minFac ≤ M :=
    Nat.minFac_le_of_dvd (by have hpos : 0 < M := addOrderOf_pos _; omega) (addOrderOf_dvd_natCard (r-w))
  have hsub : S ⊆ m • B + n • C :=
    add_subset_add (nsmul_subset_nsmul_left hUB) (nsmul_subset_nsmul_left hVC)
  exact hminFac.trans (hcnt.trans (card_le_card hsub))

/-- Use one row per left letter. The binomial is k+1, while only
the right alphabet needs a multiset count. -/
theorem small_closed (hb : B.Nonempty) (hc : C.Nonempty) (h : Closed B C)
    (hk : 0 < k) (hB : B.card ≤ k) (hC : C.card ≤ k) :
    log (Nat.card G).minFac ≤ 3*k := by
  have hrow : (1 • B).card < (1+k).choose 1 := by
    rw [one_nsmul,Nat.choose_one_right]
    omega
  have ho := orbit_order hb hc h (by decide : 0 < 1) hrow
  rw [one_nsmul] at ho
  have hh : (k • C).card ≤ 2^(2*k) := by
    apply (card_nsmul_le_choose C k).trans
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have htop := ho.trans (card_add_le.trans (Nat.mul_le_mul hB hh))
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _)) (Nat.cast_le.mpr htop)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (Nat.cast_pos.mpr hk).ne'
    (by positivity),log_pow] at hl
  push_cast at hl
  linarith only [hl,log_le_sub_one_of_pos (Nat.cast_pos.mpr hk : (0:ℝ)<k),
    mul_le_mul_of_nonneg_left log_two_bound (Nat.cast_nonneg k),Nat.cast_nonneg (α:=ℝ) k]

/-- Retain the whole base four up to a linear denominator. -/
lemma central (k : ℕ) : 4^k ≤ (2*k+1)*((2*k).choose k) := by
  change 4^k ≤ (2*k+1)*Nat.centralBinom k
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      4^(k+1) = 4 * 4^k := pow_succ' _ _
      _ ≤ 4 * ((2*k+1)*Nat.centralBinom k) := Nat.mul_le_mul_left _ ih
      _ = 2 * ((k+1)*Nat.centralBinom (k+1)) := by
        rw [Nat.succ_mul_centralBinom_succ]
        ring
      _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

lemma log_two_lower : (2:ℝ)/3 ≤ log 2 := by
  have he := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<23/24)
  have hh := log_le_log (by norm_num : (0:ℝ)<1/2) (by norm_num : (1:ℝ)/2 ≤ (23/24)^16)
  rw [log_div (by norm_num) (by norm_num),log_one,log_pow] at hh
  norm_num at hh
  linarith only [hh,he]

lemma central_cost (hk : 1000 ≤ k) :
    log (2*(k:ℝ)+1) + 5/4*k < (k:ℝ)*log 4 := by
  have hk' : (1000:ℝ) ≤ k := by exact_mod_cast hk
  have h := log_le_sub_one_of_pos (by positivity : (0:ℝ)<(2*k+1)/64)
  rw [log_div (by positivity) (by norm_num),show (64:ℝ)=2^6 by norm_num,log_pow] at h
  rw [show (4:ℝ)=2^2 by norm_num,log_pow]
  push_cast at h ⊢
  linarith only [h,hk',log_two_bound,
    mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg k)]

theorem two_blocks {D : ℝ} (hn : A.Nonempty) (h : Closed A A) (hk : 1000 ≤ k)
    (he : E A (k+k) ≤ D) (hD : D ≤ 5/4*(k:ℝ)) :
    log (Nat.card G).minFac ≤ D := by
  have hmono : (k • A).card ≤ ((k+k) • A).card := by
    obtain ⟨a,ha⟩ := (hn.nsmul : (k • A).Nonempty)
    rw [add_nsmul]
    calc
      _ = (k • A + {a}).card := (card_add_singleton _ _).symm
      _ ≤ _ := card_le_card (add_subset_add (Subset.refl _) (singleton_subset_iff.mpr ha))
  have hsize : (k • A).card < (k+k).choose k := by
    by_contra! hle
    rw [← two_mul] at hle
    have hh := (central k).trans (Nat.mul_le_mul_left _ (hle.trans hmono))
    have ht := log_le_log (by positivity : (0:ℝ) < ((4^k : ℕ):ℝ)) (Nat.cast_le.mpr hh)
    push_cast at ht
    have hp : (0:ℝ) < ((k+k) • A).card := Nat.cast_pos.mpr (card_pos.mpr hn.nsmul)
    rw [log_pow,log_mul (by positivity) hp.ne'] at ht
    unfold E at he
    linarith only [ht,he,hD,central_cost hk]
  have ho := orbit_order hn hn h (by omega) hsize
  rw [← add_nsmul] at ho
  exact (log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _))
    (Nat.cast_le (α:=ℝ) |>.mpr ho)).trans he

end
end Green27.Constant.Hankel
