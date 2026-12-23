import HFold.BlockStep

open Finset Green27 Real
open scoped Pointwise
namespace HFold

private lemma step_pow (a t d : ℕ) :
    a^d * (a+t + d*t) ≤ (a+t)^d * (a+t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (a+t) ih,Nat.zero_le (a^d * ((1+d)*t^2))]

private lemma shrink_pow {a m s : ℕ} (f : ℕ) (hm : 0 < m) (ha : m + s*a ≤ s*m) :
    a^(s*f) * f ≤ m^(s*f) := by
  have ham : a ≤ m := by
    by_contra! h
    have := Nat.mul_le_mul_left s h.le
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ham
  have h : (a+t)*f ≤ a+t+s*f*t := by
    nlinarith only [Nat.mul_le_mul_right f ha, Nat.zero_le (a+t)]
  apply Nat.le_of_mul_le_mul_right _ hm
  rw [mul_assoc,mul_comm f]
  exact (Nat.mul_le_mul_left _ h).trans (step_pow ..)

private lemma shrink_sqrt {a m L : ℕ} (hm : 0 < m) (ha : m + 4*L*a ≤ 4*L*m) :
    (L:ℝ) * K m + 16 * L^2 * √(a:ℝ) ≤ 16 * L^2 * √(m:ℝ) := by
  have ht : (m:ℝ) + 4*L*a ≤ 4*L*m := by exact_mod_cast ha
  have e : 2*√(a:ℝ)*√(m:ℝ) ≤ a + (m:ℝ) := by
    nlinarith [sq_nonneg (√(a:ℝ)-√(m:ℝ)),sq_sqrt (Nat.cast_nonneg a),sq_sqrt (Nat.cast_nonneg m)]
  have h : √(m:ℝ) + 8*L*√(a:ℝ) ≤ 8*L*√(m:ℝ) := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr (Nat.cast_pos.mpr hm))
    nlinarith only [ht,mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ 4*L),
      sq_sqrt (Nat.cast_nonneg m),congrArg (fun z : ℝ => (L:ℝ)*z) (sq_sqrt (Nat.cast_nonneg m))]
  nlinarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg L),
    mul_le_mul_of_nonneg_left (K_le hm) (Nat.cast_nonneg L)]

def degree (h L : ℕ) := 4*L*factor h L

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h L : ℕ}

/-- Run the mergers with any initial offset alphabet. All generator
counts are charged to the decrease of the square root of the block count. -/
theorem iterate (hh : 2 ≤ h) (hL : 0 < L) (hl : LinkBound h (blockCost h) L)
    (A : Finset G) (ha : A.Nonempty) (hu : Table.Exits A h (K A.card))
    (b : G → G) (F : Finset G) (hf : Closed F)
    (hoff : ∀ a ∈ A, a - b a ∈ F) :
    ∃ V : Finset G, Closed V ∧
      (V.card : ℝ) ≤ 2*(2*(K A.card : ℝ)+4*h)+1 + 16*L^2*√((A.image b).card:ℝ) ∧
      A ⊆ (2 * (A.image b).card ^ degree h L) • (F ∪ V) := by
  have hm := card_pos.mpr (ha.image b)
  by_cases small : (A.image b).card ≤ 2*K A.card + 4*h
  · let V := symmSet (A.image b)
    have v := symm_closed (A.image b)
    refine ⟨V,v,?_,?_⟩
    · have hv : V.card ≤ 2*(2*K A.card + 4*h)+1 :=
        (symm_card _).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 small) _)
      exact le_add_of_le_of_nonneg (by exact_mod_cast hv) (by positivity)
    · have he : 2 ≤ 2 * (A.image b).card ^ degree h L := Nat.le_mul_of_pos_right _ (by positivity)
      intro a h
      apply nsmul_subset_nsmul_right (mem_union_left V hf.1) he
      rw [two_nsmul]
      exact mem_add.mpr ⟨_,mem_union_left _ (hoff a h),_,mem_union_right _
        (symm_mem (mem_image_of_mem b h)),sub_add_cancel _ _⟩
  · obtain ⟨c,U,hU,us,shrink,move⟩ := merge_step hh hL hl A hu b (by omega) F hf hoff
    have dec : (A.image c).card < (A.image b).card := by
      by_contra! h
      have := Nat.mul_le_mul_left (4*L) h
      omega
    obtain ⟨V,hV,vs,cov⟩ := iterate hh hL hl A ha hu c _
      ((hf.union hU).mul (factor h L)) move
    refine ⟨U ∪ V,hU.union hV,?_,?_⟩
    · have uc : (U.card:ℝ) ≤ L * (K (A.image b).card:ℝ) := by exact_mod_cast us
      have un : ((U ∪ V).card:ℝ) ≤ U.card + (V.card:ℝ) := by exact_mod_cast card_union_le U V
      linarith only [un,vs,uc,shrink_sqrt hm shrink]
    · let B := F ∪ (U ∪ V)
      have zB : 0 ∈ B := mem_union_left _ hf.1
      have sub : factor h L • (F ∪ U) ∪ V ⊆ factor h L • B :=
        union_subset (nsmul_subset_nsmul_left (union_subset_union (Subset.refl F) subset_union_left))
          ((Subset.trans subset_union_right subset_union_right).trans (one_in zB (by unfold factor;omega)))
      apply cov.trans
      apply (nsmul_subset_nsmul_left sub).trans
      rw [← mul_smul,mul_assoc]
      exact nsmul_subset_nsmul_right zB (Nat.mul_le_mul_left 2 (shrink_pow _ hm shrink))
termination_by (A.image b).card

end HFold
