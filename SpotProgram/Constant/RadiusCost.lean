module

public import SpotProgram.Constant.ShiftRadii

@[expose] public section

/-! Sum the radii of the levels using each alphabet with their geometric
weights. The residual alphabet has only the single term i=0. -/
namespace Green27.Constant.Radius
open Finset Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} {N J t : ℕ} {d : First A N}

def price (b H J k : ℕ) := ∑ i ∈ range (H+1) with index J i = k, 2 * b^i

lemma power_sum (b H : ℕ) : ∑ i ∈ range (H+1), b^i ≤ (b+1)^H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ,pow_succ (b+1),pow_succ b,mul_add,mul_one,add_comm _ ((b+1)^H)]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

lemma price_le (b H J k : ℕ) : price b H J k ≤ 2*(b+1)^(k-6) := by
  have hs : ((range (H+1)).filter fun i => index J i = k) ⊆ range (k-6+1) := by
    intro i hi
    have h := (mem_filter.mp hi).2
    unfold index at h
    exact mem_range.mpr (by omega)
  rw [price,← mul_sum]
  exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset hs).trans (power_sum _ _))

def bits (r : ℕ) := if r = 4 then 20 else 3+5*r
def volume (r H : ℕ) := 2^(1+bits r*H)
def exponent (r : ℕ) := bits r + (bits r + 10) / 9

lemma next_pow (r H : ℕ) : (power r+1)^H * 2 ≤ volume r H := by
  have hb : power r+1 ≤ 2^bits r := by
    by_cases h : r = 4
    · subst r
      decide
    rw [bits,ite_eq_right h,show 3+5*r=2+5*r+1 by omega,pow_succ]
    have hm : power r ≤ 2^(2+5*r) := by
      rw [power,pow_add,pow_mul]
      exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) _)
    have := one_le_pow₀ (n:=2+5*r) (by decide : 1 ≤ (2:ℕ))
    omega
  rw [volume,add_comm 1,pow_succ,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)

lemma price_short (H J k : ℕ) :
    price (power 4) H J k*2 ≤ 2^(20*(k-6)+2) := by
  calc
    _ ≤ 2 * ((power 4+1)^(k-6)*2) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (price_le _ _ _ _)
    _ ≤ 2 * volume 4 (k-6) := Nat.mul_le_mul_left _ (next_pow _ _)
    _ = _ := by rw [volume,← pow_succ',show bits 4 = 20 by rfl]; congr 1; omega

lemma total_bound (s : Layout d t J) (P : Finset G) (r : ℕ) (hj : 9 ≤ J) (hJ : J < top N) :
    total (base s) (power r) (top N-7) 0 P ⊆
      volume r (top N) • (early d + signed P) + 2 • signed s.X +
      ∑ k ∈ Ico J (top N), (price (power r) (top N-7) J k*2) • shifts d t k := by
  let b := power r
  let H := top N-7
  let S := Ico J (top N)
  have hm : ∀ i ∈ range (H+1), index J i ∈ S := by
    intro i hi
    rw [mem_range] at hi
    apply mem_Ico.mpr
    unfold index
    unfold H at hi
    omega
  have rearrange :
      (∑ i ∈ range (H+1), b^i • (2 • shifts d t (index J i))) =
        ∑ k ∈ S, price b H J k • shifts d t k := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun k _ => ?_
    rw [price,sum_smul]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2, mul_nsmul]
  have hvol : volume r H ≤ volume r (top N) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  change 2 • (b^H • (0 + signed P) +
    ∑ i ∈ range (H+1), b^i • radius s i) ⊆
    volume r (top N) • (early d + signed P) + 2 • signed s.X +
      ∑ k ∈ S, (price b H J k*2) • shifts d t k
  rw [zero_add]
  simp only [radius,nsmul_add,sum_add_distrib]
  rw [rearrange]
  have hx : (∑ i ∈ range (H+1), b^i • (if i=0 then signed s.X else 0)) = signed s.X := by
    simp [smul_ite]
  rw [hx]
  have he : (∑ i ∈ range (H+1), b^i • early d) =
      (∑ i ∈ range (H+1), b^i) • early d := sum_smul.symm
  rw [he,smul_sum,← add_assoc,← add_assoc,add_comm (2 • (b^H • signed P))]
  simp only [← mul_nsmul]
  exact add_subset_add (add_subset_add (add_subset_add
    (nsmul_subset_nsmul (Subset.refl _) (early_zero _)
      ((Nat.mul_le_mul_right _ (power_sum _ _)).trans ((next_pow _ H).trans hvol)))
    (nsmul_subset_nsmul (Subset.refl _) (Color.signed_zero _)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ b) _)).trans ((next_pow _ H).trans hvol))))
    (Subset.refl _)) (Subset.refl _)

end
end Green27.Constant.Radius
