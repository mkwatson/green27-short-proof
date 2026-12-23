import CollisionWalk.CollisionLocal
import HFold.Merge

/-! A common small sample for a family of joint prescriptions. -/
open Finset Green27 Green27.Walk
namespace HFold
noncomputable section
variable {W ι J : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [Fintype J] [DecidableEq J] {k : ℕ} [NeZero k]

lemma density_average (P : Law W) (p : Law ι) (a : W → J → ι) :
    (Many.lists J k p).mean (Many.density P p a) = 1 := by
  unfold Many.density
  rw [Law.exchange]
  conv_rhs => rw [← P.const 1]
  apply P.eq
  intro w
  have e (i : J) : (p.iid k).mean (fun x => p.score x (a w i)) = 1 := by
    simpa only [Law.const,mul_one] using
      (p.plant_mean (a w i) (fun _ : Fin k → ι => 1)).symm
  simp only [Law.mean,Many.lists,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (x : Fin k → ι) => (p.iid k).p x * p.score x (a w i))]
  exact prod_eq_one fun i _ => e i

def picked (z : J → Fin k → ι) : Finset ι :=
  univ.image fun ij : J × Fin k => z ij.1 ij.2

def covered (a : W → J → ι) (z : J → Fin k → ι) : Prop :=
  ∃ w, ∀ j, a w j ∈ picked z

lemma density_zero (P : Law W) (p : Law ι) (a : W → J → ι)
    (z : J → Fin k → ι) (hz : ¬ covered a z) : Many.density P p a z = 0 := by
  unfold Many.density
  rw [← P.const 0]
  apply P.eq
  intro w
  have h : ¬ ∀ j, a w j ∈ picked z := fun e => hz ⟨w,e⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  apply prod_eq_zero (mem_univ j)
  unfold Law.score
  rw [← (Law.uniform k).const 0]
  apply Law.eq
  intro i
  have ne : z j i ≠ a w j := fun e => hj (mem_image.mpr ⟨(j,i),mem_univ _,e⟩)
  simp [Law.hit,ne]

open Classical in
theorem capture (P : Law W) (p : Law ι) (a : W → J → ι) {C : ℕ}
    (hc : 0 < C) (hs : Many.Spread P p a k C) :
    1 ≤ (2:ℝ)^Fintype.card J * C *
      (Many.lists J k p).mean (fun z => if covered a z then 1 else 0) := by
  let b := (2:ℝ)^Fintype.card J * C
  let Q := Many.lists J k p
  let f := Many.density (k:=k) P p a
  let g := fun z : J → Fin k → ι => if covered a z then (1:ℝ) else 0
  have hp : 0 < b := by unfold b; positivity
  have le : Q.mean (fun z => 2*b*f z) ≤ Q.mean (fun z => f z ^ 2 + b^2 * g z) := by
    apply Q.mono
    intro z
    by_cases h : covered a z
    · simp only [g,ite_eq_left h,mul_one]
      nlinarith [sq_nonneg (f z-b)]
    · simp [g,f,density_zero P p a z h,h]
  rw [Law.mul_left,Law.add,Law.mul_left,show Q.mean f = 1 from density_average P p a] at le
  have hb : Q.mean (fun z => f z ^ 2) ≤ b := Many.second_moment hs
  change 1 ≤ b * Q.mean g
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [le,hb]

open Classical in
theorem common_sample {α : Type*} (S : Finset α) (p : Law ι)
    (W : α → Type*) [∀ i, Fintype (W i)] (P : ∀ i, Law (W i))
    (a : ∀ i, W i → J → ι) {C : ℕ} (hc : 0 < C)
    (hs : ∀ i ∈ S, Many.Spread (P i) p (a i) k C) :
    ∃ (U : Finset ι) (T : Finset α), U.card ≤ Fintype.card J * k ∧ T ⊆ S ∧
      S.card ≤ 2^Fintype.card J * C * T.card ∧ ∀ i ∈ T, ∃ w, ∀ j, a i w j ∈ U := by
  let Q := Many.lists J k p
  let D := fun z : J → Fin k → ι => S.filter fun i => covered (a i) z
  let b := (2:ℝ)^Fintype.card J * C
  let f (i : α) (u : J → Fin k → ι) : ℝ := b * (if covered (a i) u then 1 else 0)
  have pays (i : α) (hi : i ∈ S) : 1 ≤ ∑ u, Q.p u * f i u := by
    change 1 ≤ Q.mean (fun u => b * (if covered (a i) u then 1 else 0))
    rw [Law.mul_left]
    exact capture _ _ _ hc (hs i hi)
  obtain ⟨z,hm⟩ := Green27.Walk.simultaneous Q S f (fun _ => 1) pays
  refine ⟨picked z,D z,card_image_le.trans (by simp),filter_subset _ _,?_,
    fun i hi => (mem_filter.mp hi).2⟩
  have hh : (S.card:ℝ) ≤ b * (D z).card := by
    simp only [f,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at hm
    simpa only [D,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one] using hm
  unfold b at hh
  exact_mod_cast hh
end
end HFold
