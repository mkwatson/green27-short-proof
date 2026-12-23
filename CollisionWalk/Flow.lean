import CollisionWalk.Sampling

/-! Rescaling a finite joint law gives directed weights with bounded incident mass. -/

open Finset Function
namespace Green27.Walk

noncomputable section
variable {Ω G : Type*} [Fintype Ω] [AddCommGroup G]

def density (π : Law Ω) (edges : Ω → Ω → ℝ) (x : Ω) : ℝ :=
  (∑ y, edges x y) / π.p x

def moment (π : Law Ω) (edges : Ω → Ω → ℝ) : ℝ :=
  π.mean fun x => density π edges x ^ 2

structure Insertion (π : Law Ω) (S : Ω → G) (F : Set G) (δ : G) (M : ℝ) where
  μ : Ω → Ω → ℝ
  nonneg (x y : Ω) : 0 ≤ μ x y
  total : (∑ x, ∑ y, μ x y) = 1
  support (x y : Ω) : 0 < μ x y → δ - (S y - S x) ∈ F
  bound : moment π μ + moment π (flip μ) ≤ M

structure Flow (π : Law Ω) (S : Ω → G) (F : Set G) (δ : G) (ρ : ℝ) where
  b : Ω → Ω → ℝ
  nonneg (x y : Ω) : 0 ≤ b x y
  support (x y : Ω) : 0 < b x y → δ - (S y - S x) ∈ F
  cap (x : Ω) : (∑ y, b x y) + (∑ y, b y x) ≤ π.p x
  mass : ρ ≤ ∑ x, ∑ y, b x y

private theorem marginal (π : Law Ω) (w : Ω → Ω → ℝ) (x : Ω) :
    π.p x * density π w x = ∑ y, w x y := by
  rw [density, mul_comm, div_mul_cancel₀ _ (π.positive x).ne']

private theorem moment_sum (π : Law Ω) (w : Ω → Ω → ℝ) :
    ∑ x, ∑ y, w x y * density π w x = moment π w := by
  simp_rw [← sum_mul, ← marginal π w, mul_assoc, ← pow_two]
  rfl

private theorem row_cap (π : Law Ω) (w : Ω → Ω → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (opp : Ω → ℝ) (ho : ∀ y, 0 ≤ opp y) (x : Ω) :
    ∑ y, w x y / (2*(density π w x + opp y)) ≤ π.p x / 2 := by
  by_cases row_empty : (∑ y, w x y) = 0
  · have zero (y : Ω) : w x y = 0 :=
      (hw x y).antisymm' ((single_le_sum (f := w x) (fun z _ => hw x z) (mem_univ y)).trans_eq row_empty)
    simp only [zero, zero_div, sum_const_zero]
    exact (half_pos (π.positive x)).le
  have pos : 0 < density π w x :=
    div_pos (lt_of_le_of_ne (sum_nonneg fun y _ => hw x y) (Ne.symm row_empty)) (π.positive x)
  calc
    _ ≤ ∑ y, w x y / (2*density π w x) := by
      gcongr with y
      · exact hw x y
      · exact le_add_of_nonneg_right (ho y)
    _ = π.p x / 2 := by
      simp_rw [div_eq_mul_inv, ← sum_mul, ← marginal π w]
      field_simp

/-- Rescale each edge by the sum of its source and target densities. -/
def Insertion.flow {π : Law Ω} {S : Ω → G} {F : Set G} {δ : G} {M : ℝ}
    (I : Insertion π S F δ M) (hM : 0 < M) : Flow π S F δ (1/(2*M)) := by
  let d := density π I.μ
  let e := density π (flip I.μ)
  let mass (x y : Ω) := I.μ x y / (2*(d x + e y))
  have wd (x : Ω) : 0 ≤ d x := div_nonneg (sum_nonneg fun y _ => I.nonneg x y) (π.positive x).le
  have we (y : Ω) : 0 ≤ e y := div_nonneg (sum_nonneg fun x _ => I.nonneg x y) (π.positive y).le
  refine ⟨mass, fun x y => div_nonneg (I.nonneg x y) (mul_nonneg zero_le_two (add_nonneg (wd x) (we y))), ?_, ?_, ?_⟩
  · intro x y h
    apply I.support x y
    by_contra! hzero
    have heq := hzero.antisymm (I.nonneg x y)
    simp [mass, heq] at h
  · intro x
    have outgoing := row_cap π I.μ I.nonneg e we x
    have incoming : ∑ y, mass y x ≤ π.p x / 2 := by
      simpa only [mass, flip, e, add_comm (d _)] using
        row_cap π (flip I.μ) (fun u v => I.nonneg v u) d wd x
    exact (add_le_add outgoing incoming).trans_eq (add_halves _)
  · have edge (x y : Ω) : 2*M*I.μ x y ≤ 2*M^2*mass x y + I.μ x y*(d x+e y) := by
      by_cases zero : I.μ x y = 0
      · simp [mass, zero]
      have pos : 0 < I.μ x y := lt_of_le_of_ne (I.nonneg x y) (Ne.symm zero)
      have hd : 0 < d x := div_pos (pos.trans_le
        (single_le_sum (f := I.μ x) (fun z _ => I.nonneg x z) (mem_univ y))) (π.positive x)
      have hp : 0 < d x+e y := add_pos_of_pos_of_nonneg hd (we y)
      apply (mul_le_mul_iff_right₀ hp).mp
      have hcost : mass x y * (d x+e y) = I.μ x y / 2 := by
        dsimp [mass]
        field_simp [hp.ne']
      have er : (2*M^2*mass x y + I.μ x y*(d x+e y))*(d x+e y) =
          2*M^2*(I.μ x y/2) + I.μ x y*(d x+e y)^2 := by
        linear_combination (2*M^2)*hcost
      rw [mul_comm (d x+e y) (2 * M^2*mass x y + I.μ x y*(d x+e y)), er]
      nlinarith only [mul_nonneg (I.nonneg x y) (sq_nonneg (M-(d x+e y)))]
    have estimate := sum_le_sum (s := univ) fun x _ =>
      sum_le_sum (s := univ) fun y _ => edge x y
    have cost : ∑ x, ∑ y, I.μ x y * (d x + e y) ≤ M := by
      simp_rw [mul_add, sum_add_distrib]
      rw [show (∑ x, ∑ y, I.μ x y*d x) = moment π I.μ from moment_sum _ _]
      rw [sum_comm]
      rw [show (∑ y, ∑ x, I.μ x y*e y) = moment π (flip I.μ) from moment_sum _ _]
      exact I.bound
    simp_rw [sum_add_distrib, ← mul_sum] at estimate
    rw [I.total, mul_one] at estimate
    have hpaid : M ≤ 2*M^2 * ∑ x, ∑ y, mass x y := by linarith only [estimate,cost]
    apply (div_le_iff₀ (by positivity : 0 < 2*M)).mpr
    apply (mul_le_mul_iff_left₀ hM).mp
    nlinarith only [hpaid]

end
end Green27.Walk
