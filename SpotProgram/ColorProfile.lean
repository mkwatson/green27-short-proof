module

public import SpotProgram.ColorStage
public import SpotProgram.Compression
public import SpotProgram.BuildLayout

@[expose] public section

/-!
# An induction on sumset length

First fix the exponent in the packing estimate, then a dyadic cutoff for the
endpoint cost and finally a size threshold for the marks. The proof of
the uniform growth estimate needs only exits from small rectangles.
-/

universe u
namespace Green27.Color
open Finset Real Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

/-- A fixed cutoff for coefficients up to the one used by the path proof. -/
theorem dyadic_tail_112 {C : ℝ} (hC' : C ≤ 8000000000)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 112 ≤ j) : C * ∑ j ∈ s, psi j ≤ 1/4 := by
  let r : ℝ := 5/7
  let f (i : ℕ) := (113+(i:ℝ))^2 * r^i
  have hr : ‖r‖ < 1 := by norm_num [r]
  have hsqrt : (√(2:ℝ))⁻¹ ≤ r := by
    have h : (7/5:ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 7/5) h).trans_eq (by norm_num [r])
  have hbase : ((√(2:ℝ))⁻¹)^112 = ((2:ℝ)^56)⁻¹ := by
    rw [inv_pow, show (112:ℕ) = 2*56 by decide, pow_mul, sq_sqrt (by norm_num)]
  have hmajor (i : ℕ) : psi (112+i) ≤ ((2:ℝ)^56)⁻¹ * f i := by
    rw [psi, pow_add ((√(2:ℝ))⁻¹) 112 i, hbase]
    push_cast
    calc
      _ = ((2:ℝ)^56)⁻¹ * ((113+(i:ℝ))^2 * ((√(2:ℝ))⁻¹)^i) := by ring
      _ ≤ _ := by dsimp [f]; gcongr
  have hmoments := ((hasSum_geometric_of_norm_lt_one hr).mul_left (113^2)).add
    (((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 226).add
      (hasSum_sq_mul_geometric_of_norm_lt_one hr))
  have hsum : HasSum f (93443/2 : ℝ) := by
    have h := hmoments.congr_fun (fun i => show f i = _ by dsimp [f]; ring)
    norm_num [r] at h ⊢
    exact h
  let u := s.sup id + 1
  have hsub : s ⊆ Ico 112 u := fun j hj =>
    mem_Ico.mpr ⟨hs j hj, Nat.lt_succ_of_le (le_sup (f := id) hj)⟩
  have ht : ∑ j ∈ s, psi j ≤ ((2:ℝ)^56)⁻¹ * (93443/2) := calc
    _ ≤ ∑ j ∈ Ico 112 u, psi j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => by unfold psi; positivity)
    _ = ∑ i ∈ range (u-112), psi (112+i) := by rw [sum_Ico_eq_sum_range]
    _ ≤ ∑ i ∈ range (u-112), ((2:ℝ)^56)⁻¹ * f i := sum_le_sum (fun i _ => hmajor i)
    _ = ((2:ℝ)^56)⁻¹ * ∑ i ∈ range (u-112), f i := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hsum.summable.sum_le_tsum _ (fun _ _ => by dsimp [f, r]; positivity)).trans_eq hsum.tsum_eq)
      (by positivity)
  exact (mul_le_mul hC' ht (sum_nonneg fun j _ => (by unfold psi; positivity))
    (by norm_num : (0:ℝ) ≤ 8000000000)).trans (by norm_num)

private def explicitSize : ℕ := (2^112)^256

private lemma fixed_window {n t : ℕ} (hn : explicitSize ≤ n) (ht : 1 ≤ t) (hk : t ≤ K n)
    (hr : (K n:ℝ)/t ≤ gauge n^2) : Window n t 112 ∧ threshold finalDegree ≤ gauge n := by
  obtain ⟨window, hg⟩ := Window.of_power (M := 2^112) (by decide) le_rfl hn ht hk hr
  refine ⟨window, le_trans ?_ (by exact_mod_cast hg : (2:ℝ)^112 ≤ gauge n)⟩
  norm_num [threshold, lengthExponent, degree, finalDegree, Radius.exponent, Radius.bits, height]

set_option maxRecDepth 4096 in
private theorem cover_step_fixed {Γ : Type u} [AddCommGroup Γ] [DecidableEq Γ]
    {A : Finset Γ} {n k t : ℕ} (ha : 0 ∈ A) (init : Net.Start A (degreeCut n) n)
    (hk : 0 < k) (hu : FewClosed A k (K n)) (hcard : A.card ≤ K n*k)
    (hn : explicitSize ≤ n) (hs : Shorter A (K n) t) (hratio : (K n:ℝ)/t ≤ gauge n^2) :
    E A t ≤ growthConstant finalDegree 112 3 * t * (1+log ((K n:ℝ)/t)) := by
  have hJ : 10 ≤ (112:ℕ) := by decide
  have hw := dyadic_tail_112 (C := coefficient finalDegree)
    (by norm_num [coefficient, finalDegree, Radius.exponent, Radius.bits, height])
  obtain ⟨reg,hm⟩ := fixed_window hn hs.1 hs.2.1 hratio
  obtain ⟨d⟩ := Net.prepare ha init hk hu hcard
  obtain ⟨s⟩ := Atlas.layout d reg hJ
  obtain ⟨P,Q,f,hP,hQ,hn',hsub⟩ := compress s reg ha hJ hk hu hcard
  have hv := error_cost d reg hm hP
  have hx : 2 ≤ (2^112)^finalDegree :=
    (by decide : 2 ≤ (2:ℕ)^112).trans
      (Nat.le_self_pow (by norm_num [finalDegree, Radius.exponent, Radius.bits, height]) _)
  exact scale_cost (b:=finalDegree) (n:=f) ha hs reg hJ (offset_base d P) s.source (by norm_num) hQ hsub hn' hx hw hv

set_option maxRecDepth 4096 in
theorem cover_step :
    ∃ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Γ : Type u) [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ) (n k : ℕ),
        0 ∈ A → Net.Start A (degreeCut n) n → 0 < k → FewClosed A k (K n) →
        A.card ≤ K n*k → N ≤ n →
        ∀ t, Shorter A (K n) t → (K n:ℝ)/t ≤ gauge n^2 →
          E A t ≤ C * t * (1+log ((K n:ℝ)/t)) := by
  exact ⟨explicitSize, growthConstant finalDegree 112 3, growth_pos _ _ (by norm_num),
    fun _ _ _ _ _ _ ha init hk hu hcard hn _ hs hratio =>
      cover_step_fixed ha init hk hu hcard hn hs hratio⟩

/-- The extra 2 in the induction target makes the normalized cost
monotone on the whole interval of shorter lengths. -/
lemma shape {s t k : ℝ} (hs : 0 < s) (hst : s ≤ t) (htk : t ≤ k) :
    s*(2+log (k/s)) ≤ t*(2+log (k/t))*√(s/t) := by
  have ht := hs.trans_le hst
  have hk := ht.trans_le htk
  have hl := log_nonneg ((one_le_div ht).mpr htk)
  have hq : 1 ≤ √(t/s) := one_le_sqrt.mpr ((one_le_div hs).mpr hst)
  have hr := log_le_sub_one_of_pos (sqrt_pos.mpr (div_pos ht hs))
  rw [log_sqrt (div_pos ht hs).le] at hr
  have he : log (k/s) = log (k/t) + log (t/s) := by
    rw [log_div hk.ne' hs.ne',log_div hk.ne' ht.ne',log_div ht.ne' hs.ne']
    ring
  calc
    _ ≤ s*((2+log (k/t))*√(t/s)) := by
      apply mul_le_mul_of_nonneg_left _ hs.le
      nlinarith only [hr,he,mul_nonneg hl (sub_nonneg.mpr hq)]
    _ = _ := by
      have hv : s*√(t/s) = t*√(s/t) := calc
        _ = √(s^2*(t/s)) := by rw [sqrt_mul (sq_nonneg s), sqrt_sq hs.le]
        _ = √(t^2*(s/t)) := congrArg sqrt (by field_simp [hs.ne', ht.ne'])
        _ = _ := by rw [sqrt_mul (sq_nonneg t), sqrt_sq ht.le]
      rw [← mul_assoc,mul_right_comm s,mul_right_comm t,hv]

/-- At a first violation, every shorter sumset satisfies exactly the
estimate required in the endpoint count. -/
lemma crossing {Γ : Type*} [AddCommGroup Γ] [DecidableEq Γ]
    {A : Finset Γ} {k t : ℕ} {C : ℝ} (hc : 0 ≤ C) (ht : 1 ≤ t) (hk : t ≤ k)
    (ih : ∀ s < t, 1 ≤ s → E A s ≤ C*s*(2+log ((k:ℝ)/s)))
    (hf : C*t*(2+log ((k:ℝ)/t)) < E A t) : Shorter A k t := by
  refine ⟨ht,hk,fun s hs hst => ?_⟩
  rcases hst.eq_or_lt with rfl|hst
  · have hh : (s:ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
    simp [hh]
  refine (ih s hst hs).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hf.le (sqrt_nonneg _)))
  rw [mul_assoc C,mul_assoc C, mul_assoc C]
  exact mul_le_mul_of_nonneg_left (shape (Nat.cast_pos.mpr hs)
    (Nat.cast_le.mpr hst.le) (Nat.cast_le.mpr hk)) hc

/-- Explicit coefficient of the independent growth estimate. -/
def boundedProfileConstant : ℝ := growthConstant finalDegree 112 3 + 30000

theorem boundedProfileConstant_ge : 400 ≤ boundedProfileConstant := by
  unfold boundedProfileConstant
  linarith [growth_pos finalDegree 112 (C := 3) (by norm_num)]

theorem bounded_cover_profile
    {Γ : Type u} [AddCommGroup Γ] [DecidableEq Γ] {A : Finset Γ} {n k : ℕ}
    (ha : 0 ∈ A) (init : Net.Start A (degreeCut n) n) (hk : 0 < k)
    (hu : FewClosed A k (K n)) (hcard : A.card ≤ K n*k) (t : ℕ) :
    1 ≤ t → t ≤ K n → E A t ≤ boundedProfileConstant*t*(2+log ((K n:ℝ)/t)) := by
  let C := boundedProfileConstant
  have hC : 30000 ≤ C := by
    unfold C boundedProfileConstant
    linarith [growth_pos finalDegree 112 (C := 3) (by norm_num)]
  have hne : A.Nonempty := ⟨0,ha⟩
  have hpos : 0 < n := by
    obtain ⟨S,⟨w⟩⟩ := init.2.2
    exact (card_pos.mpr (insert_nonempty 0 S)).trans_le w.fits
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hpos
  have hlarge : log A.card ≤ 2*log n := by
    have he := log_le_log (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_le.mpr init.2.1)
    simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using he
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht htk
    have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
    have hl : 0 ≤ log ((K n:ℝ)/t) :=
      log_nonneg ((one_le_div ht').mpr (Nat.cast_le.mpr htk))
    by_contra! hf
    have hshort := crossing (A:=A) (by linarith only [hC] : 0 ≤ C) ht htk
      (fun s hs hp => ih s hs hp (hs.le.trans htk)) hf
    have hlo : C*(2+log ((K n:ℝ)/t)) < 2*log n := by
      have he := (E_le _ hne t).trans (mul_le_mul_of_nonneg_left hlarge ht'.le)
      exact lt_of_mul_lt_mul_left (by nlinarith only [hf, he]) ht'.le
    have hn : explicitSize ≤ n := by
      by_contra! hsmall
      have hlog := log_le_log hn' (show (n:ℝ) ≤ explicitSize by exact_mod_cast hsmall.le)
      simp only [explicitSize, Nat.cast_pow, Nat.cast_ofNat, log_pow] at hlog
      nlinarith only [hlo, hlog, hC, log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
        mul_nonneg (show 0 ≤ C by linarith only [hC]) hl]
    have hratio : (K n:ℝ)/t ≤ gauge n^2 := by
      by_contra! hr
      have hj := log_le_log (pow_pos (exp_pos _) 2) hr.le
      simp only [log_pow, log_exp] at hj
      nlinarith only [hj, hl, hlo, hC]
    have he := cover_step_fixed ha init hk hu hcard hn hshort hratio
    apply hf.not_ge
    refine he.trans ?_
    have hle : growthConstant finalDegree 112 3 ≤ C := le_add_of_nonneg_right (by norm_num)
    gcongr; linarith

/-- The initial cover may have fewer centers than the number of labels. -/
theorem cover_profile :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Γ : Type u) [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ) (n k : ℕ),
        0 ∈ A → Net.Start A (degreeCut n) n → 0 < k → FewClosed A k (K n) →
        A.card ≤ K n*k → ∀ t, 1 ≤ t → t ≤ K n →
        E A t ≤ C*t*(2+log ((K n:ℝ)/t)) := by
  refine ⟨boundedProfileConstant, by linarith [boundedProfileConstant_ge], ?_⟩
  intro Γ _ _ A n k ha init hk hu hcard t
  exact bounded_cover_profile ha init hk hu hcard t

lemma shift_E {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) (s : ℕ) :
    E (A.image (· - x)) s = E A s := by
  unfold E
  rw [← sub_singleton,sub_eq_add_neg,neg_singleton,nsmul_add,nsmul_singleton,card_add_singleton]

theorem bounded_few_profile :
    ∀ (Γ : Type u) [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ),
      A.Nonempty → FewClosed A (K A.card) (K A.card) →
      ∀ s, 1 ≤ s → s ≤ K A.card → E A s ≤ boundedProfileConstant*s*(2+log ((K A.card:ℝ)/s)) := by
  intro Γ _ _ A ha hu
  have hk := K_pos (card_pos.mpr ha)
  obtain ⟨x,hx⟩ := ha
  let B := A.image (· - x)
  have h0 : 0 ∈ B := mem_image.mpr ⟨x,hx,sub_self _⟩
  have hb : B.card = A.card := card_image_of_injective _ sub_left_injective
  have hi : Net.Start B (degreeCut A.card) A.card := by rw [← hb]; exact Net.start_full h0 _
  have hn : B.card ≤ K A.card*K A.card := hb.trans_le ((card_le_K_sq _).trans_eq (sq _))
  intro s h₁ h₂
  rw [← shift_E A x]
  exact bounded_cover_profile h0 hi hk (hu.translate x) hn _ h₁ h₂

/-- Uniform growth when each row has few disjoint closed partners. -/
theorem few_profile :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Γ : Type u) [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ),
      A.Nonempty → FewClosed A (K A.card) (K A.card) →
      ∀ s, 1 ≤ s → s ≤ K A.card → E A s ≤ C*s*(2+log ((K A.card:ℝ)/s)) := by
  exact ⟨boundedProfileConstant, by linarith [boundedProfileConstant_ge], bounded_few_profile⟩

/-- Uniform logarithmic growth at every short length. The ambient group
may be infinite. No hypotheses other than the rectangle exits are used. -/
theorem profile :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Γ : Type u) [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ),
      A.Nonempty → Escapes A (K A.card) →
      ∀ s, 1 ≤ s → s ≤ K A.card → E A s ≤ C*s*(2+log ((K A.card:ℝ)/s)) := by
  obtain ⟨C,hc,h⟩ := few_profile.{u}
  exact ⟨C,hc,fun Γ _ _ A ha hu => h Γ A ha hu.few⟩

end
end Green27.Color
