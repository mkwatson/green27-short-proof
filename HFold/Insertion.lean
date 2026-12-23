import HFold.Moments
import CollisionWalk.Flow

/-! The multi-list input to Li's existing walk. -/
namespace Many
open Green27 Green27.Walk Finset
open scoped Pointwise
noncomputable section
variable {W α G : Type*} [Fintype W] [Fintype α] [DecidableEq α]
    [AddCommGroup G] {k r : ℕ} [NeZero k]

abbrev State (r k : ℕ) (α : Type*) := Fin r → Fin k → α
abbrev Sample (r k : ℕ) (W α : Type*) := W × (Fin r → Fin k × (Fin k → α))

def plant (a : W → Fin r → α) (u : Sample r k W α) : State r k α :=
  fun i => Law.plant (u.2 i) (a u.1 i)

def experiment (r k : ℕ) [NeZero k] (P : Law W) (p : Law α) : Law (Sample r k W α) :=
  P.prod ((p.sample k).iid r)

lemma marginal (P : Law W) (p : Law α) (a : W → Fin r → α) (z : State r k α) :
    (experiment r k P p).mean (fun u => if plant a u = z then 1 else 0) =
      (lists (Fin r) k p).p z * density P p a z := by
  rw [← planted_mass,experiment,Law.prod_mean]
  apply P.eq
  intro w
  let f (i : Fin r) (u : Fin k × (Fin k → α)) :=
    (p.sample k).p u * (if Law.plant u (a w i) = z i then (1:ℝ) else 0)
  change _ = ∏ i, ∑ u, f i u
  rw [Fintype.prod_sum f,Law.mean]
  apply sum_congr rfl
  intro u _
  by_cases e : plant a (w,u) = z
  · rw [ite_eq_left e,mul_one]
    change (∏ i, (p.sample k).p (u i)) = _
    exact prod_congr rfl fun i _ => by
      have he : Law.plant (u i) (a w i) = z i := congrFun e i
      simp [f,he]
  · rw [ite_eq_right e,mul_zero]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp e
    exact (prod_eq_zero (mem_univ i) (by
      change Law.plant (u i) (a w i) ≠ z i at hi
      simp [f,hi])).symm

theorem moment_bound {P : Law W} {p : Law α} {a : W → Fin r → α} {C : ℝ}
    (h : Spread P p a k C) (b : W → Fin r → α) :
    moment (lists (Fin r) k p) (joint (experiment r k P p) (plant a) (plant b)) ≤ 2^r*C := by
  have hd : Walk.density (lists (Fin r) k p) (joint (experiment r k P p) (plant a) (plant b))
      = density P p a := by
    funext z
    have e := joint_mean (experiment r k P p) (plant a) (plant b)
      (fun x => if x = z then 1 else 0)
    rw [marginal] at e
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] at e
    exact (div_eq_iff ((lists (Fin r) k p).positive z).ne').mpr (e.trans (mul_comm ..))
  rw [moment,hd]
  simpa only [Fintype.card_fin,Law.mean] using second_moment h

def value (v : α → G) (z : State r k α) := ∑ i, ∑ j, v (z i j)

omit [Fintype W] [Fintype α] [DecidableEq α] [NeZero k] in
lemma change_value (v : α → G) (a b : W → Fin r → α) (u : Sample r k W α) :
    value v (plant b u) - value v (plant a u) =
      (∑ i, v (b u.1 i)) - ∑ i, v (a u.1 i) := by
  rw [value,value,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib,sum_eq_single (u.2 i).1]
  · simp [plant,Law.plant]
  · intro j _ hj
    simp [plant,Law.plant,Function.update_of_ne hj]
  · simp

theorem insertion {P : Law W} {p : Law α} {a b : W → Fin r → α} {C : ℝ}
    (v : α → G) (F : Set G) (δ : G)
    (ha : Spread P p a k C) (hb : Spread P p b k C)
    (row : ∀ w, δ - ((∑ i, v (b w i)) - ∑ i, v (a w i)) ∈ F) :
    Nonempty (Insertion (lists (Fin r) k p) (value v) F δ (2*(2^r*C))) := by
  refine ⟨⟨joint (experiment r k P p) (plant a) (plant b), joint_nonneg _ _ _,joint_total _ _ _,?_,?_⟩⟩
  · intro x y h
    obtain ⟨z,rfl,rfl⟩ := joint_pos h
    rw [change_value]
    exact row z.1
  · rw [two_mul,joint_flip]
    exact add_le_add (moment_bound ha b) (moment_bound hb a)


end
end Many
