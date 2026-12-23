import HFold.Direction
import SpotProgram.ScaleWindow

open Finset Green27 Green27.Walk
open scoped Pointwise
namespace HFold
noncomputable section

variable {W ι G : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] {k C r h : ℕ}

def fiber (f : W → ι) (i : ι) := univ.filter fun w => f w = i

lemma fiber_bound (M : Finset ι) (I : W → Finset ι) (inj : Function.Injective I)
    (sub : ∀ w, I w ⊆ M) (size : ∀ w, (I w).card = r+1)
    (f : W → ι) (hf : ∀ w, f w ∈ I w) (i : ι) :
    (fiber f i).card ≤ M.card ^ r := by
  have mem (w) (hw : w ∈ fiber f i) : i ∈ I w := (mem_filter.mp hw).2 ▸ hf w
  apply le_trans _ (Nat.choose_le_pow M.card r)
  rw [← card_powersetCard]
  apply card_le_card_of_injOn (fun w => (I w).erase i)
  · intro w hw
    exact mem_powersetCard.mpr ⟨(erase_subset _ _).trans (sub w),
      by rw [card_erase_of_mem (mem w hw),size,Nat.add_sub_cancel]⟩
  · intro a ha b hb e
    apply inj
    exact (insert_erase (mem a ha)).symm.trans
      ((congrArg (insert i) e).trans (insert_erase (mem b hb)))

lemma sources {m : ℕ} (M : Finset ι) (f : W → ι) (hf : ∀ w, f w ∈ M)
    (hm : M.card ≤ m) (pos : 0 < m) (bound : ∀ i, (fiber f i).card ≤ m ^ r)
    (mass : m ^ (r+1) ≤ C * Fintype.card W) :
    ∃ S ⊆ M, m ≤ (2*C) * S.card ∧
      ∀ i ∈ S, m ^ r ≤ (2*C) * (fiber f i).card := by
  let S := M.filter fun i => m ^ r ≤ (2*C) * (fiber f i).card
  refine ⟨S,filter_subset _ _,?_,fun _ hi => (mem_filter.mp hi).2⟩
  have total : Fintype.card W = ∑ i ∈ M, (fiber f i).card := by
    simpa only [fiber,card_univ] using
      (card_eq_sum_card_fiberwise (f := f) (s := univ) (t := M) fun w _ => hf w)
  have aggregate : 2*C * Fintype.card W ≤
      M.card * m^r + S.card * (2*C * m^r) := by
    rw [total,mul_sum]
    calc
      _ ≤ ∑ i ∈ M, (m^r + if m^r ≤ (2*C)*(fiber f i).card then
          2*C*m^r else 0) := by
        apply sum_le_sum
        intro i _
        split
        · exact (Nat.mul_le_mul_left (2*C) (bound i)).trans (Nat.le_add_left ..)
        · omega
      _ = _ := by rw [sum_add_distrib,← sum_filter,sum_const,sum_const]; simp [S]
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos r)
  rw [pow_succ] at mass
  nlinarith only [mass,aggregate,Nat.mul_le_mul_right (m^r) hm]

/-- The dense-table rule. C is measured against the number of active
blocks. The reference law uses all blocks, including the roots. -/
theorem round (M : Finset ι) (z : ι) (hz : z ∉ M) (v : ι → G) (E : Set G)
    (I : W → Finset ι) (Y : W → Multiset ι) (inj : Function.Injective I)
    (ty : Twice Y) (sub : ∀ w, I w ⊆ M) (size : ∀ w, (I w).card = r+1)
    (sizeY : ∀ w, (Y w).card = r+1) (away : ∀ w, ∀ i ∈ I w, i ∉ Y w)
    (he : ∀ w, Table.total v (I w).val - Table.total v (Y w) ∈ E)
    (pos : 0 < M.card) (hc : 1 ≤ C) (mass : M.card ^ (r+1) ≤ C * Fintype.card W)
    (hm : Fintype.card ι ≤ 3 * M.card) [Nonempty ι] [NeZero k] (hk : Fintype.card ι ≤ k^2) :
    ∃ S ⊆ M, M.card ≤ (2*C) * S.card ∧
      ∀ i ∈ S, ∃ u, i ≠ u ∧ Step v z E k r (3^r * (2*C)) (v i - v u) := by
  choose f hf using fun w => card_pos.mp (show 0 < (I w).card by rw [size]; omega)
  obtain ⟨S,hs,hmass,hd⟩ := sources M f (fun w => sub w (hf w)) le_rfl pos
    (fiber_bound M I inj sub size f hf) mass
  refine ⟨S,hs,hmass,?_⟩
  intro i hi
  have mem (w : fiber f i) : i ∈ (I w.val).val := by
    change i ∈ I w.val
    exact Eq.mp (congrArg (fun j => j ∈ I w.val) (mem_filter.mp w.property).2) (hf w.val)
  let X (w : fiber f i) := (I w.val).val.erase i
  have key (w : fiber f i) : i ::ₘ X w = (I w.val).val := Multiset.cons_erase (mem w)
  have hX : Function.Injective X := by
    intro a b e
    exact Subtype.ext (inj (val_inj.mp (by rw [← key a,← key b,e])))
  refine direction v z i (fun e => hz (e ▸ hs hi)) E X (fun w => Y w.val) ?_
    (fun w => sizeY _) (fun a b _ e _ => .inl (hX e)) ?_
    (fun w => away _ _ (mem w)) (by have : 0 < C := hc; exact Nat.one_le_iff_ne_zero.mpr (by positivity))
    ?_ hk ?_
  · intro w
    unfold X; rw [Multiset.card_erase_of_mem (mem w),card_val,size,Nat.pred_succ]
  · intro a b c e g
    exact (ty _ _ _ e g).imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
  · rw [Fintype.card_coe,mul_assoc]
    apply (Nat.pow_le_pow_left hm r).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (hd i hi)
  · intro w
    have eq := he w.val
    rw [← key w] at eq
    simpa only [Table.total,Multiset.map_cons,Multiset.sum_cons] using eq

end
end HFold
