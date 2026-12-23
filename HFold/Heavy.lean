import HFold.Peel

open Finset
open scoped Pointwise
namespace HFold
noncomputable section
variable {W ι G : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {k r C : ℕ}

structure Rows (W ι G : Type*) [AddCommGroup G] (x : ι → G) (M : Finset ι)
    (E : Finset G) (r : ℕ) where
  i : W → ι
  j : W → ι
  a : W → Fin r → ι
  b : W → Fin r → ι
  I : W → Multiset ι
  Y : W → Multiset ι
  in_eq : ∀ w, I w = i w ::ₘ (univ.val.map (a w))
  out_eq : ∀ w, Y w = j w ::ₘ (univ.val.map (b w))
  inj : Function.Injective I
  nd : ∀ w, (I w).Nodup
  twice : Twice Y
  sub : ∀ w, ∀ t ∈ I w, t ∈ M
  away : ∀ w, ∀ t ∈ I w, t ∉ Y w
  err : ∀ w, Table.total x (I w) - Table.total x (Y w) ∈ E

namespace Rows
variable {x : ι → G} {M : Finset ι} {E : Finset G} (R : Rows W ι G x M E r)

def tail (w : W) : Fin r ⊕ Fin r → ι := Sum.elim (R.a w) (R.b w)

lemma sizeI (w : W) : (R.I w).card = r+1 := by simp [R.in_eq]
lemma sizeY (w : W) : (R.Y w).card = r+1 := by simp [R.out_eq]

lemma heavy (hk : 0 < k) (hn : Fintype.card ι ≤ k^2)
    (T : Finset (Fin r ⊕ Fin r)) (D : Finset W)
    (mass : (k^2)^(r+1) ≤ C * D.card)
    (large : ∀ w ∈ D, 2*k^(2*r-T.card) < (same R.i R.tail T w).card) :
    ∃ (d : ℕ) (U : Finset G), 1 ≤ d ∧ d ≤ r ∧ U.card ≤ k ∧ Rich x M (E + symmSet U) k d C := by
  classical
  let A (w) := R.i w ::ₘ (T.toLeft.val.map (R.a w))
  let B (w) := T.toRight.val.map (R.b w)
  let d := T.toLeft.card + 1
  let e := T.toRight.card
  have ha (w) : (A w).card = d := by simp [A,d]
  have hb (w) : (B w).card = e := by simp [B,e]
  have la (w) : A w ≤ R.I w := by
    rw [R.in_eq]
    exact Multiset.cons_le_cons _ (Multiset.map_le_map (val_le_iff.mpr (subset_univ _)))
  have lb (w) : B w ≤ R.Y w := by
    rw [R.out_eq]
    exact le_trans (Multiset.map_le_map (val_le_iff.mpr (subset_univ _))) (Multiset.le_cons_self ..)
  have ti : Twice R.I := fun _ _ _ h _ => Or.inl (R.inj h)
  let cell (w) := univ.filter fun v => A v = A w ∧ B v = B w
  have high (w) (hw : w ∈ D) : 2*k^(2*r-T.card) < (cell w).card := by
    apply (large w hw).trans_le
    apply card_le_card
    intro v hv
    obtain ⟨_,eq,ag⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
    · unfold A
      rw [eq]
      exact congrArg (Multiset.cons _) (Multiset.map_congr rfl fun j h =>
        ag (.inl j) (mem_toLeft.mp h))
    · exact Multiset.map_congr rfl fun j h => ag (.inr j) (mem_toRight.mp h)
  obtain ⟨w,hw⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) mass))
  have hd : d ≤ r+1 := by unfold d; have := card_le_univ T.toLeft; simp at this; omega
  have he : e ≤ r := by simpa [e] using card_le_univ T.toRight
  have ht : T.card + 1 = d+e := by
    have h : T.toLeft.card + T.toRight.card = T.card := card_toLeft_add_card_toRight
    unfold d e; omega
  have eq : d = e := balance hd (by omega) ht hk
    ((high w hw).trans_le (residual_bound k hn R.I A R.sizeI ha la ti _ _
      (fun _ hv => (mem_filter.mp hv).2.1)))
    ((high w hw).trans_le (residual_bound k hn R.Y B R.sizeY hb lb R.twice _ _
      (fun _ hv => (mem_filter.mp hv).2.2)))
  have hd1 : 1 ≤ d := Nat.succ_pos _
  obtain ⟨u,hu⟩ := fixed_prefix hk hn D A ha mass hd
  let S := D.filter (fun w => A w = u)
  have fixed (w) (h : w ∈ S) : A w = u := (mem_filter.mp h).2
  have small : (S.image B).card ≤ k := by
    refine few_outputs hk hd1 hd A B S u fixed
      (residual_bound k hn R.I A R.sizeI ha la ti u _ (fun _ h => (mem_filter.mp h).2))
      ?_ (by omega)
    intro v hv
    rw [show 2*(r+1-d)-1 = 2*r-T.card by omega]
    exact (high v (mem_filter.mp hv).1).le
  obtain ⟨U,hU,hR⟩ := peel x M E R.I R.Y A B R.inj R.nd R.sub R.away R.sizeI R.sizeY
    R.err (d:=d) (by omega) ha (fun v => (hb v).trans eq.symm) la lb S u fixed small hu
  exact ⟨r+1-d,U,by omega,by omega,hU,hR⟩

end Rows
end
end HFold
