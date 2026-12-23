import CollisionWalk.Flow

/-! Arbitrarily many dependent planted letters. Only the background
and the choices of locations are independent across lists. -/
open Finset Function
open scoped Pointwise
namespace Green27.Walk.Many
noncomputable section

variable {α W : Type*} [Fintype α] [Fintype W] {r k : ℕ}

lemma iid_product (p : Law α) (f : Fin r → α → ℝ) :
    (p.iid r).mean (fun x => ∏ i, f i (x i)) = ∏ i, p.mean (f i) := by
  simp only [Law.mean, Law.iid, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => p.p a * f i a)).symm

variable [DecidableEq α] [NeZero k]

abbrev Lists (k r : ℕ) (α : Type*) := Fin r → Fin k → α
abbrev Draw (k r : ℕ) (α W : Type*) := W × (Fin r → Fin k × (Fin k → α))

def write (a : W → Fin r → α) (z : Draw k r α W) : Lists k r α :=
  fun i => Law.plant (z.2 i) (a z.1 i)

def ratio (P : Law W) (p : Law α) (a : W → Fin r → α) (x : Lists k r α) : ℝ :=
  P.mean fun w => ∏ i, p.score (x i) (a w i)

omit [Fintype α] [NeZero k] in
private lemma point (x y : Lists k r α) :
    (if x = y then (1 : ℝ) else 0) = ∏ i, if x i = y i then (1 : ℝ) else 0 := by
  split
  next h => simp [h]
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

lemma density_eq (P : Law W) (p : Law α) (a : W → Fin r → α)
    (y : Draw k r α W → Lists k r α) :
    density ((p.iid k).iid r)
      (joint (P.prod ((p.sample k).iid r)) (write a) y) = ratio P p a := by
  funext x
  apply (div_eq_iff (((p.iid k).iid r).positive x).ne').mpr
  have he := joint_mean (P.prod ((p.sample k).iid r)) (write a) y
    (fun z => if z = x then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at he
  rw [he, Law.prod_mean, ratio, ← Law.mul_right]
  apply P.eq
  intro w
  simp only [point, write]
  erw [iid_product (p.sample k)
    (fun i z => if Law.plant z (a w i) = x i then 1 else 0)]
  change _ = _ * (∏ i, (p.iid k).p (x i))
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [p.plant_mean (a w i) (fun t => if t = x i then 1 else 0)]
  simp [Law.mean, mul_ite, mul_comm]

/-- A bound on the joint density for every subset of slots, including the empty one. -/
def Spread (P : Law W) (p : Law α) (a : W → Fin r → α) (k : ℕ) (C : ℝ) : Prop :=
  ∀ (s : Finset (Fin r)) (b : Fin r → α),
    P.mean (fun w => ∏ i ∈ s, p.hit (a w i) (b i)) ≤ C * (k : ℝ)^s.card

variable {P : Law W} {p : Law α} {a : W → Fin r → α} {C : ℝ}

lemma overlap_bound (h : Spread P p a k C) (b : Fin r → α) :
    P.mean (fun w => ∏ i, (1 + (k : ℝ)⁻¹ * p.hit (a w i) (b i))) ≤ 2^r * C := by
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  calc
    _ = ∑ s ∈ (univ : Finset (Fin r)).powerset,
        (k : ℝ)⁻¹ ^ s.card * P.mean (fun w => ∏ i ∈ s, p.hit (a w i) (b i)) := by
      simp only [← Law.mul_left]
      simp only [Law.mean, prod_one_add, prod_mul_distrib, prod_const, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _s ∈ (univ : Finset (Fin r)).powerset, C := by
      apply sum_le_sum
      intro s _
      apply (mul_le_mul_of_nonneg_left (h s b) (by positivity : 0 ≤ (k : ℝ)⁻¹ ^ s.card)).trans
      rw [inv_pow, mul_left_comm, inv_mul_cancel₀ (pow_ne_zero _ hk), mul_one]
    _ = _ := by simp [nsmul_eq_mul]

theorem insertion_moment (h : Spread P p a k C)
    (y : Draw k r α W → Lists k r α) :
    moment ((p.iid k).iid r) (joint (P.prod ((p.sample k).iid r)) (write a) y) ≤ 2^r * C := by
  let Q := P.prod ((p.sample k).iid r)
  let π := (p.iid k).iid r
  let μ := joint Q (write a) y
  have hd : density π μ = ratio P p a := density_eq P p a y
  have he : moment π μ = Q.mean (fun z => ratio P p a (write a z)) := by
    rw [← joint_mean Q (write a) y (ratio P p a), ← hd]
    apply sum_congr rfl
    intro x _
    change π.p x * density π μ x ^ 2 = (∑ u, μ x u) * density π μ x
    have hx := (π.positive x).ne'
    unfold density
    field_simp
  rw [he]
  unfold ratio
  rw [Law.exchange]
  conv_rhs => rw [← P.const (2^r * C)]
  apply P.mono
  intro v
  apply le_trans _ (overlap_bound h (a v))
  unfold Q
  rw [Law.prod_mean]
  apply P.mono
  intro w
  erw [iid_product (p.sample k)
    (fun i z => p.score (Law.plant z (a w i)) (a v i))]
  exact Finset.prod_le_prod₀ (fun i _ => Law.nonneg _ fun _ => p.score_nonneg _ _)
    fun i _ => p.overlap _ _

variable {G : Type*} [AddCommGroup G]

def value (v : α → G) (x : Lists k r α) := ∑ i, ∑ j, v (x i j)

omit [Fintype α] [DecidableEq α] [Fintype W] [NeZero k] in
lemma change_value (v : α → G) (b : W → Fin r → α) (z : Draw k r α W) :
    value v (write b z) - value v (write a z) =
      (∑ i, v (b z.1 i)) - ∑ i, v (a z.1 i) := by
  unfold value
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib, sum_eq_single (z.2 i).1]
  · simp [write, Law.plant]
  · intro j _ hj
    simp [write, Law.plant, update_of_ne hj]
  · simp

def insertion (v : α → G) (F : Set G) (δ : G) {b : W → Fin r → α}
    (ha : Spread P p a k C) (hb : Spread P p b k C)
    (he : ∀ w, δ - ((∑ i, v (b w i)) - ∑ i, v (a w i)) ∈ F) :
    Insertion ((p.iid k).iid r) (value v) F δ (2 * (2^r * C)) where
  μ := joint (P.prod ((p.sample k).iid r)) (write a) (write b)
  nonneg x y := joint_nonneg _ _ _ x y
  support := by
    intro x y positive
    obtain ⟨z,start,finish⟩ := joint_pos positive
    simpa only [← start, ← finish, change_value] using he z.1
  total := joint_total (P.prod ((p.sample k).iid r)) (write a) (write b)
  bound := by
    have h₁ := insertion_moment ha (write b)
    have h₂ := insertion_moment hb (write a)
    rw [joint_flip]
    exact (add_le_add h₁ h₂).trans_eq (by ring)

end
end Green27.Walk.Many
