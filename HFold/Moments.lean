import CollisionWalk.Sampling

/-! Arbitrary number of lists, as needed by both manuscripts. This is
a bound on the density of a single planting experiment, before any walk. -/
namespace Many
open Green27.Walk Finset
noncomputable section

variable {W α ι : Type*} [Fintype W] [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {k : ℕ} [NeZero k]

def Spread (P : Law W) (p : Law α) (a : W → ι → α) (k : ℕ) (C : ℝ) : Prop :=
  ∀ (T : Finset ι) (x : ι → α),
    P.mean (fun w => ∏ i ∈ T, p.hit (a w i) (x i)) ≤ C * (k : ℝ)^T.card

omit [NeZero k] in
lemma spread_of_prob (P : Law W) (p : Law α) (a : W → ι → α) (C : ℝ)
    (prob : ∀ (T : Finset ι) (x : ι → α),
      (∑ w with ∀ i ∈ T, a w i = x i, P.p w) ≤ C * (k : ℝ)^T.card * ∏ i ∈ T, p.p (x i)) :
    Spread P p a k C := by
  intro T x
  have h (w : W) : (∏ i ∈ T, p.hit (a w i) (x i)) =
      if ∀ i ∈ T, a w i = x i then (∏ i ∈ T, p.p (x i))⁻¹ else 0 := by
    split
    · rename_i he
      rw [← prod_inv_distrib]
      exact prod_congr rfl fun i hi => by simp [Law.hit,he i hi]
    · rename_i hn
      push Not at hn
      obtain ⟨i,hi,hne⟩ := hn
      exact prod_eq_zero hi (by simp [Law.hit,hne])
  have hp : 0 < ∏ i ∈ T, p.p (x i) := prod_pos fun _ _ => p.positive _
  unfold Law.mean
  simp_rw [h,mul_ite,mul_zero]
  rw [← sum_filter,← sum_mul,← div_eq_mul_inv,div_le_iff₀ hp]
  exact prob T x

theorem all_overlaps {P : Law W} {p : Law α} {a : W → ι → α} {C : ℝ}
    (h : Spread P p a k C) (x : ι → α) :
    P.mean (fun w => ∏ i, (1 + (k:ℝ)⁻¹ * p.hit (a w i) (x i))) ≤
      2 ^ Fintype.card ι * C := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  let score (w : W) (i : ι) := (k:ℝ)⁻¹ * p.hit (a w i) (x i)
  have expand (w) : (∏ i, (1 + (k:ℝ)⁻¹ * p.hit (a w i) (x i))) =
      ∑ T ∈ (univ : Finset ι).powerset, ∏ i ∈ T, score w i := by
    simpa only [score,prod_const_one,mul_one,add_comm] using
      (prod_add (score w) (fun _ => 1) univ)
  unfold Law.mean
  simp_rw [expand,mul_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _T ∈ (univ : Finset ι).powerset, C := by
      apply sum_le_sum
      intro T _
      simp only [score,prod_mul_distrib,prod_const]
      change P.mean (fun w => ((k:ℝ)⁻¹)^T.card * ∏ i ∈ T, p.hit (a w i) (x i)) ≤ _
      rw [Law.mul_left]
      apply (mul_le_mul_of_nonneg_left (h T x) (by positivity : 0 ≤ ((k:ℝ)⁻¹)^T.card)).trans_eq
      rw [inv_pow,mul_left_comm,inv_mul_cancel₀ (by positivity),mul_one]
    _ = _ := by simp

def lists (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) (p : Law α) :
    Law (ι → Fin k → α) where
  p z := ∏ i, (p.iid k).p (z i)
  positive _ := prod_pos fun _ _ => (p.iid k).positive _
  total := by
    rw [← Fintype.prod_sum (fun (_ : ι) (z : Fin k → α) => (p.iid k).p z)]
    simp only [Law.total,prod_const_one]

def density (P : Law W) (p : Law α) (a : W → ι → α) (z : ι → Fin k → α) :=
  P.mean (fun w => ∏ i, p.score (z i) (a w i))

/-- The actual output mass at each state is reference mass times density.
The inner mean is the independent planting experiment in one list. -/
theorem planted_mass (P : Law W) (p : Law α) (a : W → ι → α) (z : ι → Fin k → α) :
    P.mean (fun w => ∏ i, (p.sample k).mean
      (fun u => if Law.plant u (a w i) = z i then 1 else 0)) =
      (lists ι k p).p z * density P p a z := by
  have one (b : α) (v : Fin k → α) :
      (p.sample k).mean (fun u => if Law.plant u b = v then 1 else 0) =
        (p.iid k).p v * p.score v b := by
    rw [p.plant_mean b (fun x => if x = v then 1 else 0)]
    simp [Law.mean]
  unfold density
  rw [← Law.mul_left]
  apply P.eq
  intro w
  simp only [one,prod_mul_distrib,lists]

lemma score_pair (p : Law α) (u v : ι → α) :
    (lists ι k p).mean (fun z => (∏ i, p.score (z i) (u i)) * ∏ i, p.score (z i) (v i)) ≤
      ∏ i, (1 + (k:ℝ)⁻¹ * p.hit (u i) (v i)) := by
  let f (i : ι) (x : Fin k → α) := p.score x (u i) * p.score x (v i)
  have he : (lists ι k p).mean (fun z => ∏ i, f i (z i)) =
      ∏ i, (p.iid k).mean (f i) := by
    simp only [Law.mean,lists,← prod_mul_distrib]
    exact (Fintype.prod_sum (fun i x => (p.iid k).p x * f i x)).symm
  simp_rw [← prod_mul_distrib]
  rw [he]
  apply prod_le_prod₀
  · exact fun i _ => (p.iid k).nonneg (fun x =>
      mul_nonneg (p.score_nonneg x _) (p.score_nonneg x _))
  · intro i _
    have e := p.overlap (k := k) (u i) (v i)
    rw [p.plant_mean (u i) (fun x => p.score x (v i))] at e
    exact e

theorem second_moment {P : Law W} {p : Law α} {a : W → ι → α} {C : ℝ}
    (h : Spread P p a k C) :
    (lists ι k p).mean (fun z => density P p a z ^ 2) ≤ 2 ^ Fintype.card ι * C := by
  unfold density
  simp only [sq,← Law.mul_right,← Law.mul_left]
  rw [Law.exchange (lists ι k p) P]
  conv_rhs => rw [← P.const (2 ^ Fintype.card ι * C)]
  apply P.mono
  intro v
  rw [Law.exchange]
  apply le_trans _ (all_overlaps h (a v))
  apply P.mono
  intro w
  exact score_pair p (a w) (a v)

end
end Many
