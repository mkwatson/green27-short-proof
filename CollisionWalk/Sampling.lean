import CollisionWalk.Collision
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite product laws and the effect of replacing one uniform slot. -/

open Finset Function
namespace Green27.Walk

noncomputable section

variable {α β : Type*} [Fintype α] [Fintype β]

namespace Law

def mean (P : Law α) (f : α → ℝ) : ℝ := ∑ x, P.p x * f x

theorem eq (P : Law α) {f g : α → ℝ} (h : ∀ x, f x = g x) :
    P.mean f = P.mean g := by rw [funext h]

theorem mono (P : Law α) {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    P.mean f ≤ P.mean g := by
  unfold mean
  gcongr with x
  · exact (P.positive x).le
  · exact h x

theorem nonneg (P : Law α) {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) : 0 ≤ P.mean f := by
  exact sum_nonneg (fun x _ => mul_nonneg (P.positive x).le (hf x))

theorem const (P : Law α) (c : ℝ) : P.mean (fun _ => c) = c := by
  simp only [mean, ← sum_mul, P.total, one_mul]

theorem add (P : Law α) (f g : α → ℝ) :
    P.mean (fun x => f x + g x) = P.mean f + P.mean g := by
  simp_rw [mean, mul_add, sum_add_distrib]

theorem mul_right (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.mean (fun x => f x * c) = P.mean f * c := by
  simp_rw [mean, sum_mul, mul_assoc]

theorem mul_left (P : Law α) (c : ℝ) (f : α → ℝ) :
    P.mean (fun x => c * f x) = c * P.mean f := by
  simp only [mul_comm c, mul_right]

theorem exchange (P : Law α) (Q : Law β) (f : α → β → ℝ) :
    P.mean (fun x => Q.mean (f x)) = Q.mean (fun y => P.mean (fun x => f x y)) := by
  unfold mean
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext y
  exact sum_congr rfl fun x _ => by ring

def prod (P : Law α) (Q : Law β) : Law (α × β) :=
  ⟨fun z => P.p z.1 * Q.p z.2, fun z => mul_pos (P.positive z.1) (Q.positive z.2), by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.total, mul_one, P.total]⟩

theorem prod_mean (P : Law α) (Q : Law β) (f : α × β → ℝ) :
    (P.prod Q).mean f = P.mean (fun x => Q.mean (fun y => f (x,y))) := by
  rw [mean, Fintype.sum_prod_type]
  simp_rw [prod, mul_assoc, ← mul_sum]
  rfl

theorem separable (P : Law α) (Q : Law β) (f : α → ℝ) (g : β → ℝ) :
    (P.prod Q).mean (fun z => f z.1 * g z.2) = P.mean f * Q.mean g := by
  simp_rw [prod_mean, mul_left, mul_right]

def iid (k : ℕ) (P : Law α) : Law (Fin k → α) :=
  ⟨fun w => ∏ i, P.p (w i), fun w => prod_pos fun i _ => P.positive (w i), by
    calc
      _ = ∏ _ : Fin k, ∑ x : α, P.p x :=
        (Fintype.prod_sum (fun (_ : Fin k) (x : α) => P.p x)).symm
      _ = 1 := by simp [P.total]⟩

def uniform (k : ℕ) [NeZero k] : Law (Fin k) :=
  ⟨fun _ => (k:ℝ)⁻¹, fun _ => inv_pos.mpr (by exact_mod_cast NeZero.pos k), by
    simp [nsmul_eq_mul, NeZero.ne k]⟩

def sample (k : ℕ) [NeZero k] (P : Law α) : Law (Fin k × (Fin k → α)) :=
  (uniform k).prod (P.iid k)

variable [DecidableEq α] {k : ℕ}

def hit (P : Law α) (x a : α) : ℝ := if x = a then (P.p a)⁻¹ else 0

theorem hit_nonneg (P : Law α) (x a : α) : 0 ≤ P.hit x a :=
  ite_nonneg (inv_nonneg.mpr (P.positive a).le) le_rfl

private theorem hit_integral (P : Law α) (a : α) (f : α → ℝ) :
    P.mean (fun x => P.hit x a * f x) = f a := by
  simp only [mean, hit, ite_mul, zero_mul, mul_ite, ← mul_assoc, mul_zero]
  rw [Finset.sum_eq_single a]
  · simp [(P.positive a).ne']
  · intro x _ h
    simp [h]
  · simp

private def exchangeSlot (i : Fin k) : (α × (Fin k → α)) ≃ (α × (Fin k → α)) :=
  { toFun z := (z.2 i, update z.2 i z.1)
    invFun z := (z.2 i, update z.2 i z.1)
    left_inv z := by simp
    right_inv z := by simp }

private theorem exchangeSlot_weight (P : Law α) (i : Fin k) (z : α × (Fin k → α)) :
    (P.prod (P.iid k)).p (exchangeSlot i z) = (P.prod (P.iid k)).p z := by
  have same : ∏ j ∈ univ.erase i, P.p (update z.2 i z.1 j) =
      ∏ j ∈ univ.erase i, P.p (z.2 j) :=
    prod_congr rfl (fun j hj => by simp [update_of_ne (mem_erase.mp hj).1])
  change P.p (z.2 i) * (∏ j, P.p (update z.2 i z.1 j)) =
    P.p z.1 * (∏ j, P.p (z.2 j))
  rw [← mul_prod_erase univ (fun j => P.p (update z.2 i z.1 j)) (mem_univ i),
    ← mul_prod_erase univ (fun j => P.p (z.2 j)) (mem_univ i), update_self, same]
  ring

private theorem update_mean (P : Law α) (i : Fin k) (a : α) (f : (Fin k → α) → ℝ) :
    (P.iid k).mean (fun x => f (update x i a)) =
      (P.iid k).mean (fun x => P.hit (x i) a * f x) := by
  let Q := P.prod (P.iid k)
  let g (z : α × (Fin k → α)) := P.hit z.1 a * f (update z.2 i z.1)
  have h₁ : Q.mean g = (P.iid k).mean (fun x => f (update x i a)) := by
    rw [prod_mean]
    simpa only [g, mul_left] using
      P.hit_integral a (fun t => (P.iid k).mean (fun x => f (update x i t)))
  have h₂ : Q.mean (fun z => g (exchangeSlot i z)) =
      (P.iid k).mean (fun x => P.hit (x i) a * f x) := by
    rw [prod_mean]
    simp only [g, exchangeSlot, Equiv.coe_fn_mk, update_idem, update_eq_self, const]
  rw [← h₁, ← h₂]
  exact Fintype.sum_equiv (exchangeSlot i) _ _ fun z => by
    change Q.p z * g z = Q.p (exchangeSlot i z) * g (exchangeSlot i (exchangeSlot i z))
    rw [show Q.p (exchangeSlot i z) = Q.p z from P.exchangeSlot_weight i z]
    simp [exchangeSlot]

private theorem hit_slot (P : Law α) (i : Fin k) (a : α) :
    (P.iid k).mean (fun x => P.hit (x i) a) = 1 := by
  simpa only [mul_one, const] using (P.update_mean i a (fun _ => 1)).symm

def plant (z : Fin k × (Fin k → α)) (a : α) := update z.2 z.1 a

variable [NeZero k]

def score (P : Law α) (x : Fin k → α) (a : α) : ℝ :=
  (uniform k).mean (fun i => P.hit (x i) a)

theorem score_nonneg (P : Law α) (x : Fin k → α) (a : α) : 0 ≤ P.score x a :=
  (uniform k).nonneg (fun i => P.hit_nonneg (x i) a)

theorem plant_mean (P : Law α) (a : α) (f : (Fin k → α) → ℝ) :
    (P.sample k).mean (fun z => f (plant z a)) =
      (P.iid k).mean (fun x => P.score x a * f x) := by
  simp_rw [sample, prod_mean, plant, update_mean]
  rw [exchange]
  simp_rw [score, mul_right]

theorem overlap (P : Law α) (a b : α) :
    (P.sample k).mean (fun z => P.score (plant z a) b) ≤
      1 + (k:ℝ)⁻¹ * P.hit a b := by
  have fibre (i : Fin k) : (P.iid k).mean (fun x => P.score (update x i a) b) ≤
      1 + (k:ℝ)⁻¹ * P.hit a b := by
    unfold score
    rw [exchange]
    calc
      _ ≤ (uniform k).mean (fun j => 1 + if j = i then P.hit a b else 0) := by
        apply (uniform k).mono
        intro j
        rcases eq_or_ne j i with rfl | other
        · simp only [update_self, const, ite_true]
          exact le_add_of_nonneg_left zero_le_one
        · simpa [other] using (P.hit_slot j b).le
      _ = _ := by
        rw [add, const]
        simp [mean, uniform, mul_ite]
  rw [sample, prod_mean, ← (uniform k).const (1 + _)]
  exact (uniform k).mono fibre

def mix (P : Law α) (Q : Law β) : Law (α ⊕ β) :=
  ⟨Sum.elim (fun x => P.p x / 2) (fun y => Q.p y / 2),
    fun z => Sum.rec (fun x => half_pos (P.positive x)) (fun y => half_pos (Q.positive y)) z,
    by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, div_eq_mul_inv, ← sum_mul, P.total, Q.total]
      norm_num⟩

def unit : Law Unit := ⟨fun _ => 1, fun _ => zero_lt_one, by simp⟩

end Law

variable [DecidableEq β]

def joint (P : Law α) (a b : α → β) (x y : β) : ℝ :=
  P.mean (fun z => if a z = x ∧ b z = y then 1 else 0)

omit [Fintype β] in
theorem joint_nonneg (P : Law α) (a b : α → β) (x y : β) : 0 ≤ joint P a b x y :=
  P.nonneg (fun _ => ite_nonneg zero_le_one le_rfl)

omit [Fintype β] in
theorem joint_pos {P : Law α} {a b : α → β} {x y : β} (h : 0 < joint P a b x y) :
    ∃ z, a z = x ∧ b z = y := by
  contrapose! h
  change P.mean _ ≤ 0
  calc
    _ ≤ P.mean (fun _ => 0) := P.mono (fun z => by rw [if_neg (fun e => h z e.1 e.2)])
    _ = 0 := P.const 0

omit [Fintype β] in
theorem joint_flip (P : Law α) (a b : α → β) : flip (joint P a b) = joint P b a := by
  ext x y
  simp [flip, joint, and_comm]

theorem joint_mean (P : Law α) (a b : α → β) (f : β → ℝ) :
    ∑ x, (∑ y, joint P a b x y) * f x = P.mean (fun z => f (a z)) := by
  simp only [joint, Law.mean, ite_and, mul_ite, mul_zero, mul_one]
  simp_rw [sum_comm (s := univ) (t := (univ : Finset α))]
  simp only [sum_ite_eq', mem_univ, if_true, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem joint_total (P : Law α) (a b : α → β) : ∑ x, ∑ y, joint P a b x y = 1 := by
  calc
    _ = ∑ x, (∑ y, joint P a b x y) * (1:ℝ) := by simp only [mul_one]
    _ = P.mean (fun _ => 1) := joint_mean P a b (fun _ => 1)
    _ = 1 := P.const 1

end
end Green27.Walk
