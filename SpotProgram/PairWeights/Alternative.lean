module

public import SpotProgram.PairWeights.PairBalance
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A finite real linear system for integer infeasibility. Its variables
are indexed by lattice vertices, rather than by the original letters. -/
namespace Green27.PairWeights.Balance
open Finset
variable {I J : Type*} [Fintype J]

def Inside (R : ℤ) (z : I → ℤ) := ∀ i, |z i| ≤ R

def Invariant (r : J → I → ℤ) (R : ℤ) (h : (I → ℤ) → ℝ) : Prop :=
  ∀ (z : I → ℤ) (j : J), Inside R z → Inside R (z + r j) → h (z + r j) = h z

private theorem floor_step {m a x : ℤ} (hm : 0 < m) (hx : |x| ≤ m) :
    |(a+1)*x/m - a*x/m| ≤ 1 := by
  have ea := rem_bound (a*x) hm
  have eb := rem_bound ((a+1)*x) hm
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  rw [abs_le]
  constructor
  · by_contra! lt
    have h : (a+1)*x/m - a*x/m ≤ -2 := by omega
    have := mul_le_mul_of_nonneg_left h hm.le
    linarith only [this,lo,ea.1,eb.2]
  · by_contra! lt
    have h : 2 ≤ (a+1)*x/m - a*x/m := by omega
    have := mul_le_mul_of_nonneg_left h hm.le
    linarith only [this,hi,ea.2,eb.1]

/-- Serialize a batch of unit moves while staying inside the box. -/
private theorem batch {r : J → I → ℤ} (hr : ∀ j i, |r j i| ≤ 2)
    {R : ℤ} {h : (I → ℤ) → ℝ} (inv : Invariant r R h)
    {z : I → ℤ} (hz : Inside (R-2*(Fintype.card J:ℤ)) z)
    {u : J → ℤ} (hu : ∀ j, |u j| ≤ 1) :
    h (z + combine r u) = h z := by
  classical
  let p (S : Finset J) := z + ∑ j ∈ S, u j • r j
  have box (S : Finset J) : Inside R (p S) := by
    intro i
    simp only [p,Pi.add_apply,sum_apply,Pi.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_id]
    have cost : |∑ j ∈ S, u j * r j i| ≤ (Fintype.card J:ℤ)*2 := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _j ∈ S, (2:ℤ) := sum_le_sum fun j _ => by
          rw [abs_mul]
          exact (mul_le_mul (hu j) (hr j i) (abs_nonneg _) (by decide)).trans_eq (one_mul _)
        _ = (S.card:ℤ)*2 := by simp
        _ ≤ _ := by gcongr; exact card_le_univ _
    apply (abs_add_le _ _).trans
    linarith only [hz i,cost]
  suffices ∀ S, h (p S) = h z from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [p]
  | @insert j S fresh ih =>
    have step : p (insert j S) = p S + u j • r j := by
      simp only [p,sum_insert fresh, add_assoc,add_comm (u j • r j)]
    have uj := abs_le.mp (hu j)
    have cases : u j = -1 ∨ u j = 0 ∨ u j = 1 := by omega
    rcases cases with neg|zero|pos
    · have e : p (insert j S) + r j = p S := by rw [step,neg]; simp
      have prev := inv _ j (box (insert j S)) (by rw [e]; exact box S)
      rw [e] at prev
      exact prev.symm.trans ih
    · simpa [step,zero] using ih
    · have e : p (insert j S) = p S + r j := by rw [step,pos]; simp
      rw [e]
      exact (inv _ j (box S) (by rw [← e]; exact box _)).trans ih

/-- Even if the weights are huge, partial balances can follow the
segment from 0 to q·d to within 4·|J|+1 in each coordinate. -/
theorem line_invariant {r : J → I → ℤ} (hr : ∀ j i, |r j i| ≤ 2)
    {d : I → ℤ} (hd : ∀ i, |d i| ≤ 1) {w : J → ℤ} {q M : ℕ} (le : q ≤ M)
    (bal : combine r w = q • d) {h : (I → ℤ) → ℝ}
    (inv : Invariant r (M+4*(Fintype.card J:ℤ)+1) h) :
    h (q • d) = h 0 := by
  classical
  let m := univ.sup (fun j => (w j).natAbs) + 1
  have hm : (0:ℤ) < m := by unfold m; positivity
  have hw (j) : |w j| ≤ (m:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_sup (f := fun j => (w j).natAbs) (mem_univ j)).trans (Nat.le_succ _)
  let path (t : ℕ) (j : J) := (t:ℤ) * w j / m
  have hpath (t : ℕ) (ht : t ≤ m) : h (combine r (path t)) = h 0 := by
    induction t with
    | zero =>
      have z : path 0 = 0 := by funext; simp [path]
      rw [z,map_zero]
    | succ t ih =>
      have hle : (t:ℤ) ≤ m := by omega
      have box : Inside ((M:ℤ)+4*Fintype.card J+1-2*Fintype.card J) (combine r (path t)) := by
        intro i
        have lo : 0 ≤ (t:ℤ)*q/m := Int.ediv_nonneg (by positivity) hm.le
        have hi : (t:ℤ)*q/m ≤ q :=
          Int.ediv_le_of_le_mul hm (by rw [mul_comm (q:ℤ)]; gcongr)
        have hd' := mul_le_mul_of_nonneg_left (abs_le.mp (hd i)).1 lo
        have hd'' := mul_le_mul_of_nonneg_left (abs_le.mp (hd i)).2 lo
        have approx := abs_le.mp (residual hr hd bal hm t i)
        change |combine r (fun j => (t:ℤ) * w j / m) i| ≤ _
        rw [abs_le]
        have hq : (q:ℤ) ≤ M := by exact_mod_cast le
        constructor <;> linarith only [approx,hd',hd'',hi,hq]
      have hu (j) : |(path (t+1) - path t) j| ≤ 1 := by
        simp only [Pi.sub_apply,path,Nat.cast_add,Nat.cast_one]
        exact floor_step hm (hw j)
      have eq := batch hr inv box hu
      rw [map_sub,add_sub_cancel] at eq
      exact eq.trans (ih (by omega))
  have finish : path m = w := by
    funext j
    exact Int.mul_ediv_cancel_left _ hm.ne'
  rw [← bal,← finish]
  exact hpath m le_rfl

variable [DecidableEq I] [Fintype I]

/-- Only values in the indicated finite box enter the linear constraints. -/
def Potential (T : Table I) (M : ℕ) (h : (I → ℤ) → ℝ) : Prop :=
  h 0 = 0 ∧ Invariant (column T) (M+4*(Fintype.card (I × I):ℤ)+1) h ∧
    ∀ x y : I, x ≠ y → ∀ q : ℕ, 0 < q → q ≤ M → 1 ≤ h (q • (unitVec x - unitVec y))

omit [Fintype I] in
private lemma column_bound (T : Table I) (e : I × I) (i : I) : |column T e i| ≤ 2 := by
  simp only [column,Pi.sub_apply,Pi.add_apply,abs_le]
  have := unit_bounds e.1 i
  have := unit_bounds e.2 i
  have := unit_bounds (T e).1 i
  have := unit_bounds (T e).2 i
  omega

omit [Fintype I] in
private lemma diff_bound (x y i : I) : |(unitVec x - unitVec y) i| ≤ 1 := by
  rw [Pi.sub_apply,abs_le]
  have := unit_bounds x i
  have := unit_bounds y i
  omega

/-- A local potential separates the labels in the quotient, even
without any a priori bound on the coefficients in a relation. -/
theorem Potential.separates {T : Table I} {M : ℕ} {h : (I → ℤ) → ℝ}
    (pot : Potential T M h) (q : ℕ) (pos : 0 < q) (le : q ≤ M) :
    Function.Injective (fun i => q • label T i) := by
  intro x y eq
  by_contra ne
  have kill : q • (label T x - label T y) = 0 := by
    rw [nsmul_sub]
    exact sub_eq_zero.mpr eq
  unfold label at kill
  rw [← map_sub,← map_nsmul] at kill
  have mem : q • (unitVec x - unitVec y) ∈ (combine (column T)).range :=
    (QuotientAddGroup.eq_zero_iff _).mp kill
  obtain ⟨w,bal⟩ := AddMonoidHom.mem_range.mp mem
  have same := line_invariant (column_bound T) (diff_bound x y) le bal pot.2.1
  have hi := pot.2.2 x y ne q pos le
  rw [same,pot.1] at hi
  exact (by norm_num : ¬ (1:ℝ) ≤ 0) hi

/-- Exact alternative. In the infeasible case the same potential separates
all pairs and all requested periods. No alternateness hypothesis. -/
theorem potential_iff (T : Table I) (M : ℕ) :
    (∃ h, Potential T M h) ↔ ¬ ∃ c, Accepts T M c := by
  classical
  constructor
  · rintro ⟨h,pot⟩ ⟨c,ne,pos,le,_,bal⟩
    have kill := evaluate bal (respects_label T)
    rw [nsmul_sub] at kill
    exact ne (pot.separates _ pos le (sub_eq_zero.mp kill))
  · intro no
    let π := QuotientAddGroup.mk' (combine (column T)).range
    refine ⟨fun z => if π z = 0 then 0 else 1, by simp, ?_, ?_⟩
    · intro z j _ _
      have hz : π (column T j) = 0 := by
        change π (unitVec j.1 + unitVec j.2 - (unitVec (T j).1 + unitVec (T j).2)) = 0
        rw [map_sub,map_add,map_add]
        exact sub_eq_zero.mpr (respects_label T j)
      simp only [map_add,hz,add_zero]
    · intro x y ne q pos le
      have nz : π (q • (unitVec x - unitVec y)) ≠ 0 := by
        intro eq
        rw [map_nsmul,map_sub] at eq
        obtain ⟨w,fit,bal⟩ := lift_period (T:=T) (x:=x) (y:=y) eq
        exact no ⟨⟨x,y,q,w⟩,ne,pos,le,fit,bal⟩
      simp only [nz,ite_false,le_refl]

end Green27.PairWeights.Balance
