import Staircase.M4Cover

open Finset
namespace Green27.Walk.Many
noncomputable section
variable {α W : Type*} [Fintype α] [DecidableEq α] [Fintype W] {k r : ℕ}

/-- Densities on the active slots of one side of a row. -/
def OnSlots (P : Law W) (p : Law α) (a : W → Fin r → α)
    (I : Finset (Fin r)) (k : ℕ) (C : ℝ) : Prop :=
  ∀ s ⊆ I, ∀ b : Fin r → α,
    P.mean (fun w => ∏ i ∈ s, p.hit (a w i) (b i)) ≤ C * (k:ℝ)^s.card

def pad (I : Finset (Fin r)) (a : W → Fin r → α) (w : W) (i : Fin r) : α ⊕ Unit :=
  if i ∈ I then .inl (a w i) else .inr ()

lemma pad_spread {P : Law W} {p : Law α} {a : W → Fin r → α}
    {I : Finset (Fin r)} {C : ℝ} (hk : 1 ≤ k) (hC : 1 ≤ C)
    (h : OnSlots P p a I k C) :
    Spread P (p.mix Law.unit) (pad I a) k (2^r*C) := by
  have hn : Nonempty α := by
    by_contra! h'
    have hp := p.total
    simp at hp
  let u := Classical.choice hn
  intro s b
  let v (i) := Sum.elim id (fun _ => u) (b i)
  have hb (w : W) (i : Fin r) :
      (p.mix Law.unit).hit (pad I a w i) (b i) ≤
        2 * (if i ∈ I then p.hit (a w i) (v i) else 1) := by
    unfold v pad
    cases he : b i with
    | inl x =>
      by_cases hi : i ∈ I
      · by_cases hx : a w i = x <;> simp [Law.hit,Law.mix,hi,hx,div_eq_mul_inv]
      · simp [Law.hit,hi]
    | inr y =>
      by_cases hi : i ∈ I
      · simp only [hi,ite_true,Law.hit,Sum.inl_ne_inr,ite_false]
        split <;> first | positivity | exact mul_nonneg (by norm_num) (inv_pos.mpr (p.positive _)).le
      · simp [Law.hit,Law.mix,Law.unit,hi]
  calc
    _ ≤ P.mean (fun w => ∏ i ∈ s, 2 * (if i ∈ I then p.hit (a w i) (v i) else 1)) :=
      P.mono fun w => prod_le_prod₀ (fun _ _ => Law.hit_nonneg _ _ _) (fun i _ => hb w i)
    _ = 2^s.card * P.mean (fun w => ∏ i ∈ s ∩ I, p.hit (a w i) (v i)) := by
      simp only [prod_mul_distrib, prod_const, prod_ite_mem, Law.mul_left]
    _ ≤ 2^r * (C * (k:ℝ)^s.card) := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ s))
        ((h _ inter_subset_right v).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by exact_mod_cast hk) (card_le_card inter_subset_left)) (by linarith)))
        (P.nonneg fun w => prod_nonneg fun _ _ => p.hit_nonneg _ _) (by positivity)
    _ = _ := by ring

variable {G : Type*} [AddCommGroup G]
omit [Fintype α] [DecidableEq α] [Fintype W] in
lemma pad_sum (I : Finset (Fin r)) (a : W → Fin r → α) (w : W) (v : α → G) :
    (∑ i, Sum.elim v (fun _ => 0) (pad I a w i)) = ∑ i ∈ I, v (a w i) := by
  simp [pad,apply_ite,sum_ite_mem]

theorem rows_of_slots (P : Law W) (p : Law α) (v : α → G)
    {I J : Finset (Fin r)} {a b : W → Fin r → α} {C : ℝ} {F : Finset G} {d : G}
    (hk : 1 ≤ k) (hC : 1 ≤ C)
    (ha : OnSlots P p a I k C) (hb : OnSlots P p b J k C)
    (he : ∀ w, d - ((∑ i ∈ J, v (b w i)) - ∑ i ∈ I, v (a w i)) ∈ F) :
    Rows W (p.mix Law.unit) (Sum.elim v (fun _ => 0)) r k (2^r*C) F d := by
  exact ⟨P, _, _, pad_spread hk hC ha, pad_spread hk hC hb,
    fun w => by rw [pad_sum,pad_sum]; exact he w⟩

end
end Green27.Walk.Many
