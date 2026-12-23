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

set_option maxRecDepth 4096 in
theorem cover_step :
    ∃ N : ℕ, ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Γ : Type u) [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ) (n k : ℕ),
        0 ∈ A → Net.Start A (degreeCut n) n → 0 < k → FewClosed A k (K n) →
        A.card ≤ K n*k → N ≤ n →
        ∀ t, Shorter A (K n) t → (K n:ℝ)/t ≤ gauge n^2 →
          E A t ≤ C * t * (1+log ((K n:ℝ)/t)) := by
  obtain ⟨J,hJ,hw⟩ := dyadic_tail (coefficient finalDegree)
  obtain ⟨N,hN⟩ := window_large J (threshold finalDegree)
  refine ⟨N,growthConstant finalDegree J 3,growth_pos _ _ (by norm_num),?_⟩
  intro Γ _ _ A n k ha init hk hu hcard hn t hs hratio
  obtain ⟨reg,hm⟩ := hN _ hn _ hs.1 hs.2.1 hratio
  obtain ⟨d⟩ := Net.prepare ha init hk hu hcard
  obtain ⟨s⟩ := Atlas.layout d reg hJ
  obtain ⟨P,Q,f,hP,hQ,hn',hsub⟩ := compress s reg ha hJ hk hu hcard
  have hv := error_cost d reg hm hP
  have hx : 2 ≤ (2^J)^finalDegree := calc
    2 ≤ 2^10 := by decide
    _ ≤ 2^J := Nat.pow_le_pow_right (by decide) hJ
    _ ≤ (2^J)^finalDegree := Nat.le_self_pow (by unfold finalDegree Radius.exponent; omega) _
  exact scale_cost (b:=finalDegree) (n:=f) ha hs reg hJ (offset_base d P) s.source (by norm_num) hQ hsub hn' hx hw hv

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
      have hv : s*√(t/s) = t*√(s/t) := by
        rw [sqrt_div ht.le,sqrt_div hs.le]
        have hs' := sqrt_pos.mpr hs
        have ht' := sqrt_pos.mpr ht
        field_simp
        rw [sq_sqrt ht.le,sq_sqrt hs.le]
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

/-- The initial cover may have fewer centers than the number of labels. -/
theorem cover_profile :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (Γ : Type u) [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ) (n k : ℕ),
        0 ∈ A → Net.Start A (degreeCut n) n → 0 < k → FewClosed A k (K n) →
        A.card ≤ K n*k → ∀ t, 1 ≤ t → t ≤ K n →
        E A t ≤ C*t*(2+log ((K n:ℝ)/t)) := by
  obtain ⟨N,c,hc,h⟩ := cover_step.{u}
  let C := c+2*N+400
  have hnc : 400 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨C,by linarith,?_⟩
  intro Γ _ _ A n k ha init hk hu hcard t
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
    have hshort := crossing (A:=A) (by linarith : 0 ≤ C) ht htk
      (fun s hs hp => ih s hs hp (hs.le.trans htk)) hf
    have hlo : C*(2+log ((K n:ℝ)/t)) < 2*log n := by
      apply lt_of_mul_lt_mul_left _ ht'.le
      exact (show (t:ℝ)*(C*(2+log ((K n:ℝ)/t))) = C*t*(2+log ((K n:ℝ)/t)) by ring) ▸
        hf.trans_le ((E_le _ hne t).trans (mul_le_mul_of_nonneg_left hlarge ht'.le))
    have hn : N ≤ n := by
      by_contra! hh
      have hnN : (n:ℝ) < N := by exact_mod_cast hh
      have hC : 2*(N:ℝ) ≤ C := by unfold C; linarith
      nlinarith only [hlo,hnN,hC,hnc,hl,log_le_sub_one_of_pos hn']
    have hratio : (K n:ℝ)/t ≤ gauge n^2 := by
      by_contra! hr
      have hp : 0 < gauge n := by exact exp_pos _
      have hj := log_le_log (pow_pos hp 2) hr.le
      rw [log_pow,gauge,log_exp] at hj
      norm_num at hj
      nlinarith only [hj,hl,hlo,hnc]
    have he := h Γ A n k ha init hk hu hcard hn t hshort hratio
    apply hf.not_ge
    refine he.trans ?_
    have hle : c ≤ C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) N]
    gcongr; linarith

lemma shift_E {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) (s : ℕ) :
    E (A.image (· - x)) s = E A s := by
  unfold E
  rw [← sub_singleton,sub_eq_add_neg,neg_singleton,nsmul_add,nsmul_singleton,card_add_singleton]

/-- Uniform growth when each row has few disjoint closed partners. -/
theorem few_profile :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Γ : Type u) [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ),
      A.Nonempty → FewClosed A (K A.card) (K A.card) →
      ∀ s, 1 ≤ s → s ≤ K A.card → E A s ≤ C*s*(2+log ((K A.card:ℝ)/s)) := by
  obtain ⟨C,hc,h⟩ := cover_profile.{u}
  refine ⟨C,hc,?_⟩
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
  exact h Γ B _ _ h0 hi hk (hu.translate x) hn _ h₁ h₂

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
