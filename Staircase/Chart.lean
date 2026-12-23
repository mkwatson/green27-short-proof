import Staircase.Support
import Staircase.GroupExits
import Mathlib.Logic.Equiv.Fin.Basic

/-! Rectification of a polynomial-length sumset. The two extra letters used
in the separation step are chosen separately for each pair of totals. -/
open Finset
open scoped Pointwise
namespace Green27.Coincidence
variable {X G H : Type} [AddCommGroup G] [AddCommGroup H] {b : ℕ}

def total (a : X → G) (u : Fin b → X) : G := ∑ i, a (u i)

/-- The diagram records both equalities and inequalities. -/
def diagram (b : ℕ) (a : X → G) (u v : Fin b → X) : Prop := total a u = total a v

def Same (b : ℕ) (a : X → G) (w : X → H) : Prop := diagram b a = diagram b w

lemma Same.injective {a : X → G} {w : X → H} (e : Same b a w)
    (hb : 0 < b) (ha : Function.Injective a) : Function.Injective w := by
  obtain _|b := b
  · omega
  intro x y eq
  let u : Fin (b+1) → X := Fin.cons x (fun _ => y)
  let v : Fin (b+1) → X := Fin.cons y (fun _ => y)
  have h : diagram (b+1) a u v := by
    rw [show diagram (b+1) a = _ from e]
    simp [diagram,total,u,v,Fin.sum_univ_succ,eq]
  apply ha
  simpa [diagram,total,u,v,Fin.sum_univ_succ] using h

/-- One integer map can separate every pair that is individually separable. -/
private lemma combine [Fintype X] {a : X → G}
    (pair : ∀ u v : Fin b → X, total a u ≠ total a v →
      ∃ z : X → ℤ, total z u ≠ total z v ∧
        ∀ i j : Fin b → X, total a i = total a j → total z i = total z j) :
    ∃ w : X → ℤ, Same b a w := by
  classical
  let W := (Fin b → X) × (Fin b → X)
  let δ (w : X → ℤ) (p : W) := total w p.1 - total w p.2
  let good (w : X → ℤ) := ∀ q : W, total a q.1 = total a q.2 → δ w q = 0
  have all (S : Finset W) : ∃ w : X → ℤ, good w ∧
      ∀ p ∈ S, δ w p = 0 → total a p.1 = total a p.2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp [good,δ,total],by simp⟩
    | @insert p S _ ih =>
      obtain ⟨w,hw,sep⟩ := ih
      by_cases eq : total a p.1 = total a p.2
      · refine ⟨w,hw,?_⟩
        intro q hq
        rcases mem_insert.mp hq with rfl|hq
        · exact fun _ => eq
        exact sep q hq
      obtain ⟨z,hz,keep⟩ := pair _ _ eq
      let M := (∑ q : W, |δ w q|) + 1
      have m (q : W) : |δ w q| < M := by
        have le := single_le_sum (f := fun j : W => |δ w j|)
          (fun j _ => abs_nonneg _) (mem_univ q)
        unfold M; omega
      have mp : 0 < M := (abs_nonneg _).trans_lt (m p)
      let r (x : X) := w x + M * z x
      have dr (q : W) : δ r q = δ w q + M * δ z q := by
        simp only [δ,total,r,sum_add_distrib,← mul_sum]
        ring
      refine ⟨r,?_,?_⟩
      · intro q e
        rw [dr,hw q e,show δ z q = 0 from sub_eq_zero.mpr (keep _ _ e),mul_zero,add_zero]
      intro q hq he
      rw [dr] at he
      have dv : M ∣ δ w q := ⟨-δ z q,by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left he⟩
      have zero := Int.eq_zero_of_abs_lt_dvd dv (m q)
      rcases mem_insert.mp hq with rfl|hq
      · rw [zero,zero_add] at he
        exact (hz (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left mp.ne'))).elim
      exact sep q hq zero
  obtain ⟨w,hw,h⟩ := all univ
  refine ⟨w,?_⟩
  unfold Same
  funext i j
  exact propext ⟨fun e => sub_eq_zero.mp (hw (i,j) e),
    fun e => h (i,j) (mem_univ _) (sub_eq_zero.mpr e)⟩

variable [Finite G] [DecidableEq G]

/-- The chart is faithful on every total, even when generator words are
nonunique. In particular, it need not rely on a prescribed diagonal repair. -/
theorem chart_of_cover [Fintype X] {V : Finset G} {L : ℕ} {a : X → G}
    (hb : 0 < b) (hl : 0 < L) (zero : 0 ∈ V) (cover : ∀ x, a x ∈ L • V)
    (hp : (2*(b*L+1))^(V.card+2) < (Nat.card G).minFac) :
    ∃ w : X → ℤ, Same b a w := by
  classical
  apply combine
  intro u v ne
  let S := insert (total a u) (insert (total a v) V)
  have sub : V ⊆ S := (subset_insert _ _).trans (subset_insert _ _)
  let x : S := ⟨total a u,mem_insert_self ..⟩
  let y : S := ⟨total a v,mem_insert_of_mem (mem_insert_self ..)⟩
  let o : S := ⟨0,sub zero⟩
  have cs : S.card ≤ V.card + 2 := (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_insert_le _ _))
  have bound := (Nat.pow_le_pow_right (show 0 < 2*(b*L+1) by omega) cs).trans_lt hp
  obtain ⟨g,hg,pres⟩ := HFold.Table.separate_pair (by have := Nat.mul_pos hb hl; omega)
    bound (show x ≠ y from fun he => ne (congrArg Subtype.val he))
  have word (i : X) : ∃ r : Fin L → S, ∑ j, (r j).val = a i := by
    obtain ⟨r,hr⟩ := mem_nsmul.mp (nsmul_subset_nsmul_left sub (cover i))
    exact ⟨r,by rwa [Fin.sum_ofFn] at hr⟩
  choose r hr using word
  let f (i : X) := ∑ j, g (r i j)
  let flat (i : Fin b → X) (t : Fin (b*L)) :=
    r (i (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
  have flatten {Y : Type} [AddCommGroup Y] (c : S → Y) (i : Fin b → X) :
      ∑ j, c (flat i j) = ∑ j, ∑ l, c (r (i j) l) := by
    rw [← Equiv.sum_comp (finProdFinEquiv : Fin b × Fin L ≃ Fin (b*L)),Fintype.sum_prod_type]
    simp only [flat,Equiv.symm_apply_apply]
  have sum_a (i : Fin b → X) : ∑ j, (flat i j).val = total a i := by
    rw [flatten Subtype.val]; simp only [hr,total]
  have sum_g (i : Fin b → X) : ∑ j, g (flat i j) = total f i := flatten g i
  refine ⟨f,?_,?_⟩
  · have pad (i : Fin b → X) (z : S) (ez : z.val = total a i) :
        g o + total f i = g z + ∑ _j : Fin (b*L), g o := by
      have key := pres (Fin.cons o (flat i)) (Fin.cons z (fun _ => o)) (by
        simp only [Fin.sum_univ_succ, Fin.cons_zero,Fin.cons_succ,sum_a,ez]
        simp [o])
      simpa only [Fin.sum_univ_succ, Fin.cons_zero,Fin.cons_succ,sum_g] using key
    intro he
    apply hg
    exact add_right_cancel ((pad u x rfl).symm.trans (by rw [he,pad v y rfl]))
  intro i j eq
  have key := pres (Fin.cons o (flat i)) (Fin.cons o (flat j)) (by
    simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_a,eq])
  simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_g,add_right_inj] using key

end Green27.Coincidence
