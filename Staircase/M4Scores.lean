import Staircase.M4Finite
import Staircase.M4High
import Staircase.M4Padding

open Finset Real Green27.Walk
namespace Green27.M4
noncomputable section
variable {ι α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ] [DecidableEq κ]

/-- All rows whose fiber size falls below its allowance together cost
at most the sum of the allowances. -/
lemma thin_fibers (T : Finset ι) (f : ι → α) (B : α → ℝ) (hb : ∀ x, 0 ≤ B x) :
    ((T.filter fun i => ((T.filter fun j => f j = f i).card:ℝ) < B (f i)).card:ℝ)
      ≤ ∑ x, B x := by
  let U := T.filter fun i => ((T.filter fun j => f j = f i).card:ℝ) < B (f i)
  have h : ∀ i ∈ U, f i ∈ univ := fun i _ => mem_univ _
  rw [card_eq_sum_card_fiberwise h, Nat.cast_sum]
  apply sum_le_sum
  intro x _
  by_cases he : (U.filter fun j => f j = x).Nonempty
  · obtain ⟨j,hj₀⟩ := he
    obtain ⟨hj,rfl⟩ := mem_filter.mp hj₀
    exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))).trans
      (mem_filter.mp hj).2.le
  · rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero]
    exact hb _

lemma thin_letters (T : Finset ι) (f : ι → α) (p : Law α) {M : ℝ} (hM : 0 ≤ M) :
    ((T.filter fun i => ((T.filter fun j => f j = f i).card:ℝ) < M*p.p (f i)).card:ℝ)
      ≤ M := by
  simpa [← mul_sum,p.total] using thin_fibers T f (fun x => M*p.p x)
    (fun x => mul_nonneg hM (p.positive _).le)

/-- The group key records the selected shape and the letters on it.
The larger comparison fiber only requires agreement on the letters. -/
lemma thin_groups (T : Finset ι) (g : ι → κ) (f : κ → ι → α) {δ : ℝ} (hδ : 0 ≤ δ) :
    let key := fun i => (g i, f (g i) i)
    ((T.filter fun i => ((T.filter fun j => key j = key i).card:ℝ) <
      δ * (T.filter fun j => f (g i) j = f (g i) i).card).card:ℝ)
      ≤ Fintype.card κ * δ * T.card := by
  intro key
  let B := fun p : κ × α => δ * ((T.filter fun j => f p.1 j = p.2).card:ℝ)
  apply (thin_fibers T key B (fun _ => mul_nonneg hδ (Nat.cast_nonneg _))).trans
  rw [Fintype.sum_prod_type]
  have he (x : κ) : ∑ y, B (x,y) = δ*T.card := by
    have hf : ∀ j ∈ T, f x j ∈ univ := fun j _ => mem_univ _
    unfold B
    dsimp only
    rw [← mul_sum,← Nat.cast_sum,← card_eq_sum_card_fiberwise hf]
  simp_rw [he]
  simp [nsmul_eq_mul,mul_assoc]

variable {r : ℕ}
def mass (p : Law α) (b : Fin r → α) (s : Finset (Fin r)) := ∏ i ∈ s, p.p (b i)

def agree (a : ι → Fin r → α) (s : Finset (Fin r)) (b : Fin r → α) (w : ι) :=
  ∀ i ∈ s, a w i = b i

instance (a : ι → Fin r → α) (s : Finset (Fin r)) (b : Fin r → α) :
    DecidablePred (agree a s b) := fun w => by unfold agree; infer_instance

omit [DecidableEq α] in
lemma mass_pos (p : Law α) (b : Fin r → α) (s : Finset (Fin r)) : 0 < mass p b s :=
  prod_pos fun _ _ => p.positive _

lemma hit_product (p : Law α) (a : ι → Fin r → α) (s : Finset (Fin r))
    (b : Fin r → α) (w : ι) :
    ∏ i ∈ s, p.hit (a w i) (b i) = if agree a s b w then (mass p b s)⁻¹ else 0 := by
  split
  next h =>
    rw [mass, ← prod_inv_distrib]
    exact prod_congr rfl fun i hi => by simp [Law.hit,h i hi]
  next h =>
    unfold agree at h
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero hi (by simp [Law.hit,he])

variable [Fintype ι] [Nonempty ι]

/-- A uniform row count, in the normalization used for (12), directly
supplies the hypothesis on one side of the generalized walk. -/
lemma slots_of_counts (p : Law α) (a : ι → Fin r → α) (I : Finset (Fin r))
    {k : ℕ} {C : ℝ}
    (h : ∀ s ⊆ I, ∀ b, ((univ.filter (agree a s b)).card:ℝ) ≤
        Fintype.card ι * (C * (k:ℝ)^s.card) * mass p b s) :
    Many.OnSlots (flat ι) p a I k C := by
  intro s hs b
  simp only [Law.mean,flat,hit_product,mul_ite,mul_zero,← sum_filter,
    sum_const,nsmul_eq_mul]
  have hm := mass_pos p b s
  have hn : (0:ℝ) < Fintype.card ι := by positivity
  field_simp
  linarith only [h s hs b]

/-- The admissible-union case of §4.2. The scale K may be nonintegral. -/
lemma maximal_count {N U M K δ v w L : ℝ} {s t : ℕ}
    (hM : 0 < M) (hK : 0 < K) (hv : 0 < v) (hw : 0 < w)
    (hδ : 0 < δ) (hs : 1 ≤ s) (hL : δ*N ≤ L)
    (hmax : U / (M * K^(s+t-1) * (v*w)) ≤ N / (M * K^(s-1) * v)) :
    U ≤ L * (δ⁻¹ * K^t) * w := by
  have hu := (div_le_div_iff₀ (by positivity) (by positivity)).mp hmax
  rw [show s+t-1 = s-1+t by omega, pow_add] at hu
  have ht : U ≤ N * K^t * w := by
    apply le_of_mul_le_mul_right _ (show 0 < M * K^(s-1) * v by positivity)
    linarith only [hu]
  have hh := (le_div_iff₀ hδ).mpr ((mul_comm N δ).trans_le hL)
  apply ht.trans
  rw [show L * (δ⁻¹ * K^t) = L / δ * K^t by rw [div_eq_mul_inv,mul_assoc]]
  gcongr


/-- Inadmissible unions. M is m², v and y are the masses on the
two parts of S, w is the mass on T. The opposite-side inverse mass
cost is bounded by H times q^g. -/
lemma residual_count {M q δ v y w L U B H : ℝ} {f g e t : ℕ}
    (hM : 0 ≤ M) (hq : 1 ≤ q) (hδ : 0 < δ)
    (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hL : δ^2 * M * q^e * v * y ≤ L)
    (hU : U ≤ B * M * q^f * v * w) (hi : 1 ≤ H * q^g * y)
    (hexp : f+g ≤ e+2*t) :
    U ≤ L * (B * H / δ^2 * (q^2)^t) * w := by
  have hq0 := zero_le_one.trans hq
  calc
    U ≤ B * M * q^f * v * w * (H * q^g * y) :=
      hU.trans (le_mul_of_one_le_right (by positivity) hi)
    _ = B * H * M * v * y * w * q^(f+g) := by rw [pow_add]; ring
    _ ≤ B * H * M * v * y * w * q^(e+2*t) := by gcongr
    _ = (δ^2 * M * q^e * v * y) * (B * H / δ^2 * (q^2)^t) * w := by
      rw [pow_add,pow_mul]; field_simp
    _ ≤ _ := by gcongr

lemma inadmissible_count {M q δ v y w L U B H : ℝ}
    (a b c d : Fin 3)
    (hs : a.val + b.val = 1 ∨ (0 < a.val ∧ 0 < b.val))
    (hc : a.val+c.val ≤ 2) (ht : 0 < c.val+d.val)
    (hbad : b.val = 0 ∨ (0 < a.val+c.val ∧ 0 < d.val))
    (hM : 0 ≤ M) (hq : 1 ≤ q) (hδ : 0 < δ)
    (hv : 0 ≤ v) (hy : 0 ≤ y) (hw : 0 ≤ w) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hL : δ^2 * M * (q^2)^(a.val+b.val-1) * v * y ≤ L)
    (hU : U ≤ B * M * q^((if a.val+c.val = 2 then 1 else 0) +
        (if d.val = 2 then 1 else 0) : ℕ) * v * w)
    (hi : 1 ≤ H * q^(if b.val = 0 then 0 else 2+2*b.val) * y) :
    U ≤ L * (B * H / δ^2 * (q^2)^(c.val+d.val)) * w := by
  rw [← pow_mul] at hL
  exact residual_count hM hq hδ hv hy hw hB hH hL hU hi (residual_exponent a b c d hs hc ht hbad)

end
end Green27.M4
