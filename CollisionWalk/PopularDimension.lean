import Staircase.M4High
import CollisionWalk.ExactMoves
import SpotProgram.SumCounts
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Additive.Dissociation

/-! Dimension of a family of differences with many disjoint witnesses.
Count short sums of the residual directions in their own alphabet. -/
open Finset Real Green27.M4
open scoped Pointwise
namespace Green27.Walk
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

private lemma contract (m : ℕ) :
    (1 - 1 / (2 * (2 * (2^1 * 2:ℝ))))^256 * m < ((m / 65536 : ℕ) : ℝ) + 1 := by
  have pow : (1 - 1 / (2 * (2 * (2^1 * 2:ℝ))))^256 ≤ 1 / 65536 := by
    rw [show 256 = 16 * 16 by decide,pow_mul]
    apply le_trans (b := ((1:ℝ)/2)^16)
    · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    · norm_num
  have lt : (m:ℝ) < ((m / 65536 : ℕ) : ℝ) * 65536 + 65536 := by
    exact_mod_cast Nat.lt_div_mul_add (a:=m) (show 0 < 65536 by decide)
  exact (mul_le_mul_of_nonneg_right pow (Nat.cast_nonneg m)).trans_lt (by linarith)

private lemma residual_cost (D : Finset G) :
    514 * E (insert 0 D) (D.card / 65536) ≤ (D.card:ℝ) / 4 := by
  let b := D.card / 65536
  by_cases hb : b = 0
  · change 514 * E _ b ≤ _
    simp [E,hb]
    positivity
  have hb' : 1 ≤ b := by omega
  have small : (insert 0 D).card ≤ 131072*b := by
    have hi := card_insert_le 0 D
    unfold b at *
    omega
  have cost := representatives_bound (insert 0 D) (C:=131072) (h:=1) hb'
    (by norm_num) le_rfl (by simpa using (show ((insert 0 D).card:ℝ) ≤ 131072*b by
      exact_mod_cast small))
  rw [log_one,add_zero,mul_one] at cost
  have lg : log ((131072:ℝ)+1) ≤ 18 := by
    have le := log_le_log (by norm_num : (0:ℝ) < 131072+1)
      (by norm_num : (131072:ℝ)+1 ≤ 2^18)
    rw [log_pow] at le
    norm_num at le ⊢
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have bd : (b:ℝ)*65536 ≤ D.card := by exact_mod_cast Nat.div_mul_le_self D.card 65536
  change 514 * E _ b ≤ _
  linarith [mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg (α:=ℝ) b),Nat.cast_nonneg (α:=ℝ) b]

private lemma subset_sum_mem {U Q : Finset G} (h : U ⊆ Q) : ∑ x ∈ U, x ∈ U.card • Q := by
  induction U using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [card_insert_of_notMem hx,succ_nsmul,sum_insert hx,add_comm x]
    exact add_mem_add (ih (fun y hy => h (mem_insert_of_mem hy))) (h (mem_insert_self _ _))

private lemma all_subsets (D : Finset G) (hd : AddDissociated (D : Set G)) :
    2^D.card ≤ (D.card • insert 0 D).card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun S => ∑ x ∈ S, x)
  · intro S hS
    have hs := mem_powerset.mp hS
    exact nsmul_subset_nsmul_right (mem_insert_self _ _) (card_le_card hs)
      (subset_sum_mem (hs.trans (subset_insert _ _)))
  · intro S hS T hT e
    exact hd (coe_subset.mpr (mem_powerset.mp hS)) (coe_subset.mpr (mem_powerset.mp hT)) e

variable {α : Type*} [Fintype α] [DecidableEq α] {l k : ℕ}

/-- A single common alphabet suffices, even with repeated values in its reading. -/
private lemma match_cover [NeZero k] [NeZero l] [Nonempty α] (v : α → G) (D : Finset G)
    (size : Fintype.card α ≤ k*l)
    (rows : ∀ d ∈ D, ∃ x y : Fin l ↪ α, ∀ i, v (x i) - v (y i) = d) :
    E (insert 0 D) D.card ≤ 65792 * E (univ.image v) k +
      514 * E (insert 0 D) (D.card / 65536) := by
  let Q := insert 0 D
  let U := univ.image v
  let law := ((flat α).iid k).iid 1
  let S : Many.Lists k 1 α → G := Many.value v
  have hS (z) : S z ∈ k • U := by
    simp only [S,Many.value,Fin.sum_univ_one]
    exact mem_nsmul.mpr ⟨fun i => ⟨v (z 0 i),mem_image_of_mem _ (mem_univ _)⟩,
      by rw [List.sum_ofFn]⟩
  have hz : 0 ∈ Q := mem_insert_self _ _
  have side (f : Fin l ↪ α) : Many.Spread (Law.uniform l) (flat α)
      (fun i _ => f i : Fin l → Fin 1 → α) k 2 := by
    apply spread_single f size
    intro x
    apply le_trans _ (by decide : 1 ≤ (2:ℕ))
    apply card_le_one.mpr
    intro i hi j hj
    exact f.injective ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have ins (d) (hd : d ∈ Q) (ne : d ≠ 0) :
      Nonempty (Insertion law S ({0}:Set G) d (2 * (2^1 * 2))) := by
    obtain ⟨x,y,e⟩ := rows d ((mem_insert.mp hd).resolve_left ne)
    refine ⟨Many.insertion v _ d (side y) (side x) ?_⟩
    intro i
    simp [e i]
  let rate : ℝ := 1 / (2 * (2 * (2^1 * 2)))
  have flow : ∀ d ∈ Q.erase 0, Nonempty (Flow law S ({0}:Set G) d rate) := by
    intro d hd
    obtain ⟨e⟩ := ins d (mem_of_mem_erase hd) (mem_erase.mp hd).1
    exact ⟨e.flow (by norm_num)⟩
  obtain ⟨Z,subZ,price⟩ := exact_cover law S Q (k • U) rate (by norm_num [rate])
    hz hS flow D.card (D.card/65536) 256 (contract D.card)
  have pos : (0:ℝ) < (D.card • Q).card :=
    Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hz⟩))
  have pt := card_pos.mpr (Nonempty.nsmul (n:=k) (univ_nonempty.image v))
  have pb := card_pos.mpr (Nonempty.nsmul (n:=D.card / 65536) (show Q.Nonempty from ⟨0,hz⟩))
  have hprice := (card_le_card subZ).trans price
  have le := log_le_log pos (Nat.cast_le.mpr hprice)
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity),
    log_pow, log_pow] at le
  norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.cast_ofNat] at le
  have lg : 0 ≤ E (insert 0 D) (D.card / 65536) := log_natCast_nonneg _
  change E (insert 0 D) D.card ≤ _
  change E (insert 0 D) D.card ≤
    65792 * E (univ.image v) k + 257 * E (insert 0 D) (D.card/65536) at le
  linarith only [le,lg]

/-- A dimension bound with the logarithm of the matching size. -/
theorem matching_dimension (v : α → G) (D : Finset G) (hl : 1 ≤ l)
    (hd : AddDissociated (D : Set G))
    (rows : ∀ d ∈ D, ∃ x y : Fin l ↪ α, ∀ i, v (x i) - v (y i) = d) :
    (l:ℝ) * D.card ≤ 2105344 * Fintype.card α * (1 + log l) := by
  have lg := log_natCast_nonneg l
  rcases D.eq_empty_or_nonempty with rfl|⟨d,hd'⟩
  · rw [card_empty,Nat.cast_zero,mul_zero]
    positivity
  obtain ⟨x,_,_⟩ := rows d hd'
  have ls : l ≤ Fintype.card α := by simpa using Fintype.card_le_of_injective x x.injective
  have : Nonempty α := Fintype.card_pos_iff.mp (hl.trans ls)
  let k := Fintype.card α / l + 1
  have hk : 1 ≤ k := Nat.succ_pos _
  have : NeZero k := ⟨by omega⟩
  have : NeZero l := ⟨by omega⟩
  have size : Fintype.card α ≤ k*l := by
    unfold k
    rw [add_mul,one_mul]
    exact (Nat.lt_div_mul_add (a:=Fintype.card α) hl).le
  have sk : (k:ℝ)*l ≤ 2 * Fintype.card α := by
    have le : k*l ≤ 2 * Fintype.card α := by
      unfold k
      rw [add_mul,one_mul]
      have := Nat.div_mul_le_self (Fintype.card α) l
      omega
    exact_mod_cast le
  have size' : ((univ.image v).card:ℝ) ≤ 1 * (k:ℝ) * (l:ℝ)^2 := by
    rw [one_mul]
    have le : (univ.image v).card ≤ k*l^2 :=
      card_image_le.trans (by rw [card_univ]; exact size.trans (Nat.mul_le_mul_left _
        (by rw [sq]; exact Nat.le_mul_of_pos_left _ hl)))
    exact_mod_cast le
  have top : E (univ.image v) k ≤ 4 * k * (1 + log l) := by
    have cost := representatives_bound _ hk le_rfl (by exact_mod_cast hl) size'
    apply cost.trans
    have a : 3 + log ((1:ℝ)+1) ≤ 4 := by
      linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1+1)]
    gcongr
  have lo : (D.card:ℝ) * log 2 ≤ E (insert 0 D) D.card := by
    have le := log_le_log (by positivity : (0:ℝ) < 2^D.card)
      (by exact_mod_cast all_subsets D hd : (2:ℝ)^D.card ≤ (D.card • insert 0 D).card)
    rwa [log_pow] at le
  have le : (D.card:ℝ) ≤ 1052672 * k * (1 + log l) := by
    have half := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith [log_two_gt_d9])
      (Nat.cast_nonneg D.card)
    linarith only [half,lo,match_cover v D size rows,residual_cost D,top]
  apply (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_right sk (show 0 ≤ 1 + log l by positivity)]

/-- In particular the two sides can be different sets and use different coefficients. -/
theorem popular_linear_dimension (A B D : Finset G) (f g : G → G)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hl : 1 ≤ l) (hd : AddDissociated (D : Set G))
    (pop : ∀ d ∈ D, l ≤ ((A ×ˢ B).filter fun p => f p.1 - g p.2 = d).card) :
    (l:ℝ) * D.card ≤ 2105344 * ((A.card:ℝ) + B.card) * (1 + log l) := by
  let v : A ⊕ B → G := Sum.elim (fun a => f a.val) (fun b => g b.val)
  rw [← Nat.cast_add,← Fintype.card_coe A,← Fintype.card_coe B,← Fintype.card_sum]
  apply matching_dimension v D hl hd
  intro d h
  obtain ⟨T,sub,ct⟩ := exists_subset_card_eq (pop d h)
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ct)).symm
  have mem (i) := mem_filter.mp (sub (e i).property)
  let a (i) : A := ⟨(e i).val.1,(mem_product.mp (mem i).1).1⟩
  let b (i) : B := ⟨(e i).val.2,(mem_product.mp (mem i).1).2⟩
  have eq (i) : f (a i).val - g (b i).val = d := (mem i).2
  have inj {i j} (ha : a i = a j) (hb : b i = b j) : i = j :=
    e.injective (Subtype.ext (Prod.ext (congrArg Subtype.val ha) (congrArg Subtype.val hb)))
  refine ⟨⟨fun i => Sum.inl (a i),?_⟩,⟨fun i => Sum.inr (b i),?_⟩,eq⟩
  · intro i j he
    have ha : a i = a j := Sum.inl.inj he
    apply inj ha
    have t := (eq i).trans (eq j).symm
    rw [ha] at t
    exact Subtype.ext (hg (sub_right_inj.mp t))
  · intro i j he
    have hb : b i = b j := Sum.inr.inj he
    refine inj ?_ hb
    have t := (eq i).trans (eq j).symm
    rw [hb] at t
    exact Subtype.ext (hf (sub_left_inj.mp t))

theorem popular_difference_dimension (A B D : Finset G) (hl : 1 ≤ l)
    (hd : AddDissociated (D : Set G))
    (pop : ∀ d ∈ D, l ≤ ((A ×ˢ B).filter fun p => p.1 - p.2 = d).card) :
    (l:ℝ) * D.card ≤ 2105344 * ((A.card:ℝ) + B.card) * (1 + log l) :=
  popular_linear_dimension A B D id id Function.injective_id Function.injective_id hl hd pop

theorem popular_double_dimension (A B D : Finset G) (odd : Odd (Nat.card G))
    (hl : 1 ≤ l) (hd : AddDissociated (D : Set G))
    (pop : ∀ d ∈ D, l ≤ ((A ×ˢ B).filter fun p => p.1 + 2 • p.2 = d).card) :
    (l:ℝ) * D.card ≤ 2105344 * ((A.card:ℝ) + B.card) * (1 + log l) := by
  apply popular_linear_dimension A B D id (fun b => -(b+b)) Function.injective_id _ hl hd
  · simpa only [id_eq,sub_neg_eq_add,two_nsmul] using pop
  · intro x y eq
    by_contra ne
    have ht : 2 • (x-y) = 0 := by rw [smul_sub,two_nsmul,two_nsmul,neg_injective eq,sub_self]
    have dvd := addOrderOf_dvd_of_nsmul_eq_zero ht
    have pos : 0 < addOrderOf (x-y) := Nat.pos_of_dvd_of_pos dvd (by decide)
    have neq : addOrderOf (x-y) ≠ 1 :=
      fun h => (sub_ne_zero.mpr ne) (AddMonoid.addOrderOf_eq_one_iff.mp h)
    have e : addOrderOf (x-y) = 2 := by
      have le := Nat.le_of_dvd (by decide : 0 < 2) dvd
      omega
    have two : 2 ∣ Nat.card G := by simpa only [e] using addOrderOf_dvd_natCard (x-y)
    exact odd.not_two_dvd_nat two

end Green27.Walk
