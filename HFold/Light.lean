import HFold.Heavy

open Finset
open scoped Pointwise
namespace HFold
noncomputable section
variable {W ι G : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {k r C : ℕ}

def Closed (E : Finset G) := 0 ∈ E ∧ ∀ x ∈ E, -x ∈ E

lemma symm_closed (U : Finset G) : Closed (symmSet U) := ⟨symm_zero U,symm_neg U⟩

lemma Closed.union {U V : Finset G} (h : Closed U) (g : Closed V) : Closed (U ∪ V) :=
  ⟨mem_union_left _ h.1,fun x hx => mem_union.mpr
    ((mem_union.mp hx).imp (h.2 x) (g.2 x))⟩

lemma Closed.add {U V : Finset G} (h : Closed U) (g : Closed V) : Closed (U + V) := by
  refine ⟨by simpa using add_mem_add h.1 g.1,?_⟩
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  rw [neg_add]
  exact add_mem_add (h.2 a ha) (g.2 b hb)

lemma Closed.mul {U : Finset G} (h : Closed U) (n : ℕ) : Closed (n • U) :=
  ⟨zero_mem_nsmul h.1,Table.neg_budget h.2 n⟩

lemma one_in {U : Finset G} {n : ℕ} (h : 0 ∈ U) (hn : 1 ≤ n) : U ⊆ n • U := by
  simpa using nsmul_subset_nsmul_right h hn

lemma total_in (x : ι → G) (u : Multiset ι) (B : Finset G) (hu : ∀ j ∈ u, x j ∈ B) :
    Table.total x u ∈ u.card • B := by
  induction u using Multiset.induction_on with
  | empty => simp [Table.total]
  | cons a s ih =>
    rw [Multiset.card_cons,add_comm s.card,add_nsmul,one_nsmul]
    simpa [Table.total] using add_mem_add (hu a (by simp)) (ih fun i hi => hu i (by simp [hi]))

def Links (x : ι → G) (M : Finset ι) (E : Finset G) (k L : ℕ) : Prop :=
  ∃ (U : Finset G) (S : Finset ι), Closed U ∧ U.card ≤ L*k ∧ S ⊆ M ∧
    k^2 ≤ L*S.card ∧ ∀ i ∈ S, ∃ j, i ≠ j ∧ x i - x j ∈ L • (E ∪ U)

namespace Rows
variable {x : ι → G} {M : Finset ι} {E : Finset G} (R : Rows W ι G x M E r)

lemma link (w : W) (U : Finset ι) (hu : ∀ j, R.tail w j ∈ U) :
    R.i w ≠ R.j w ∧ x (R.i w) - x (R.j w) ∈ (1+r+r) • (E ∪ symmSet (U.image x)) := by
  have hj : R.j w ∈ R.Y w := by rw [R.out_eq]; simp
  refine ⟨fun e => R.away w (R.i w) (by rw [R.in_eq]; simp) (e.symm ▸ hj),?_⟩
  let B := symmSet (U.image x)
  have ht (a : Fin r → ι) (ha : ∀ j, a j ∈ U) :
      Table.total x (univ.val.map a) ∈ r • B := by
    simpa using total_in x (univ.val.map a) B (by
      intro t h
      obtain ⟨j,_,rfl⟩ := Multiset.mem_map.mp h
      exact symm_mem (mem_image_of_mem _ (ha j)))
  have qa := Table.neg_budget (symm_neg _) r _ (ht (R.a w) (fun j => hu (.inl j)))
  have qb := ht (R.b w) (fun j => hu (.inr j))
  have e := R.err w
  rw [R.in_eq,R.out_eq] at e
  rw [add_nsmul,add_nsmul,one_nsmul]
  have sub : r • B ⊆ r • (E ∪ B) := nsmul_subset_nsmul_left subset_union_right
  convert add_mem_add (add_mem_add (mem_union_left B e) (sub qa)) (sub qb) using 1
  simp only [Table.total,Multiset.map_cons,Multiset.sum_cons]
  abel

def lightCost (r C : ℕ) := 4*r+1 + (2*C) * (2^(2*r) * (2*(2*C)))

lemma light [Nonempty ι] [NeZero k] (hn : Fintype.card ι ≤ k^2) (hc : 0 < C)
    (mass : (k^2)^(r+1) ≤ C * Fintype.card W)
    (hg : ∀ w, good R.i R.tail k w) :
    Links x M E k (lightCost r C) := by
  have mem (w) : R.i w ∈ R.I w := by rw [R.in_eq]; simp
  have bound (i) : (fiber R.i i).card ≤ (k^2)^r := by
    let g (w) : Finset ι := ⟨R.I w,R.nd w⟩
    have hi : Function.Injective g := fun _ _ e => R.inj (congrArg Finset.val e)
    exact (fiber_bound M g hi (fun w _ h => R.sub w _ h) R.sizeI R.i mem i).trans
      (Nat.pow_le_pow_left ((card_le_univ M).trans hn) _)
  obtain ⟨U,S,hU,hS,ms,hit⟩ := sample_good M R.i R.tail (by simp [two_mul])
    (fun w => R.sub w _ (mem w)) hn hc bound mass hg
  let B := symmSet (U.image x)
  have hk : 0 < k := NeZero.pos k
  refine ⟨B,S,symm_closed _,?_,hS,ms.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..)),?_⟩
  · apply (symm_card _).trans
    have h := card_image_le (s:=U) (f:=x)
    have l : 4*r+1 ≤ lightCost r C := Nat.le_add_right ..
    apply le_trans _ (Nat.mul_le_mul_right _ l)
    nlinarith
  · intro i hi
    obtain ⟨w,rfl,hw⟩ := hit i hi
    obtain ⟨hne,e⟩ := R.link w U hw
    exact ⟨_,hne,nsmul_subset_nsmul_right (mem_union_right E (symm_zero _))
      (show 1+r+r ≤ lightCost r C by unfold lightCost; omega) e⟩

def loss (r C : ℕ) := C * (2*2^(2*r))

theorem dichotomy [Nonempty ι] [NeZero k] (hn : Fintype.card ι ≤ k^2) (hc : 0 < C)
    (mass : (k^2)^(r+1) ≤ C * Fintype.card W) (R : Rows W ι G x M E r) :
    Links x M E k (lightCost r (C*2)) ∨
    ∃ (d : ℕ) (U : Finset G), 1 ≤ d ∧ d ≤ r ∧ U.card ≤ k ∧
      Rich x M (E + symmSet U) k d (loss r C) := by
  rcases split_rows R.i R.tail k with ⟨D,hd,hg⟩|⟨T,D,hd,hg⟩
  · left
    let Q : Rows (↥D) ι G x M E r := {
      i := fun w => R.i w.val, j := fun w => R.j w.val
      a := fun w => R.a w.val, b := fun w => R.b w.val
      I := fun w => R.I w.val, Y := fun w => R.Y w.val
      in_eq := fun _ => R.in_eq _, out_eq := fun _ => R.out_eq _
      inj := fun _ _ e => Subtype.ext (R.inj e), nd := fun _ => R.nd _
      twice := fun _ _ _ e g => (R.twice _ _ _ e g).imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
      sub := fun _ => R.sub _, away := fun _ => R.away _, err := fun _ => R.err _ }
    apply Q.light hn (by positivity : 0 < C*2) _ hg
    rw [Fintype.card_coe,mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ hd)
  · right
    have eq : Fintype.card (Fin r ⊕ Fin r) = 2*r := by simp [two_mul]
    rw [eq] at hd
    simp only [eq] at hg
    apply R.heavy (NeZero.pos k) hn T D _ hg
    rw [loss,mul_assoc]
    exact mass.trans (Nat.mul_le_mul_left _ hd)

end Rows
end
end HFold
