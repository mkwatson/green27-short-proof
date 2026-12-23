module

public import SpotProgram.PairWeights.ColorStage
public import SpotProgram.PairWeights.Compression
public import SpotProgram.PairWeights.BuildLayout

@[expose] public section

/-!
# The cost at one maximizing length

First fix the exponent in the packing estimate, then a dyadic cutoff for the
endpoint cost and finally a size threshold for the marks. The proof below optimizes a ratio over a finite set of lengths.
-/

universe u
namespace Green27.PairWeights.Color
open Finset Real Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

/-- A geometric majorant for the endpoint costs starting at level 112. -/
private lemma psi_from_112 (i : ℕ) :
    psi (112+i) ≤ (113^2 / 2^56 : ℝ) * (3/4)^i := by
  have hsqrt : (√(2:ℝ))⁻¹ ≤ 5/7 := by
    have h : (7/5:ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    calc
      _ ≤ (7/5:ℝ)⁻¹ := inv_anti₀ (by norm_num) h
      _ = _ := by norm_num
  let a (i : ℕ) : ℝ := 113 + (i:ℝ)
  have ha (i : ℕ) : (a i)^2 * ((√(2:ℝ))⁻¹)^i ≤ 113^2 * (3/4)^i := by
    induction i with
    | zero => norm_num [a]
    | succ i ih =>
      have hstep : (a (i+1))^2 ≤ (21/20)*(a i)^2 := by
        simp only [a, Nat.cast_add, Nat.cast_one]
        nlinarith only [Nat.cast_nonneg (α:=ℝ) i, sq_nonneg (i:ℝ)]
      rw [pow_succ ((√(2:ℝ))⁻¹) i, pow_succ (3/4:ℝ) i]
      calc
        _ = (a (i+1))^2 * (√(2:ℝ))⁻¹ * ((√(2:ℝ))⁻¹)^i := by ring
        _ ≤ ((21/20)*(a i)^2) * (5/7) * ((√(2:ℝ))⁻¹)^i :=
          mul_le_mul_of_nonneg_right (mul_le_mul hstep hsqrt (by positivity) (by positivity))
            (by positivity)
        _ = ((a i)^2 * ((√(2:ℝ))⁻¹)^i) * (3/4) := by ring
        _ ≤ (113^2 * (3/4)^i) * (3/4) := mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = _ := mul_assoc _ _ _
  have hpow : (√(2:ℝ))^112 = (2:ℝ)^56 := by
    rw [show (112:ℕ) = 2*56 by decide, pow_mul, sq_sqrt (by norm_num)]
  simp only [psi, Nat.cast_add, Nat.cast_ofNat, pow_add ((√(2:ℝ))⁻¹)]
  rw [show ((√(2:ℝ))⁻¹)^112 = ((2:ℝ)^56)⁻¹ by rw [inv_pow, hpow]]
  calc
    _ = ((a i)^2 * ((√(2:ℝ))⁻¹)^i) / (2:ℝ)^56 := by unfold a; ring
    _ ≤ (113^2 * (3/4)^i) / (2:ℝ)^56 :=
      div_le_div_of_nonneg_right (ha i) (by positivity)
    _ = _ := by ring

/-- A fixed cutoff for the geometric tail of the sumset costs. -/
theorem dyadic_tail_112 {C : ℝ} (hC' : C ≤ 8000000000)
    (s : Finset ℕ) (hs : ∀ j ∈ s, 112 ≤ j) : C * ∑ j ∈ s, psi j ≤ 1/4 := by
  have hsub : s ⊆ Ico 112 (s.sup id + 1) := by
    intro j hj
    exact mem_Ico.mpr ⟨hs j hj, Nat.lt_succ_of_le (le_sup (f := id) hj)⟩
  have hsum : ∑ j ∈ s, psi j ≤ 113^2 / (2:ℝ)^56 * 4 := calc
    _ ≤ ∑ j ∈ Ico 112 (s.sup id + 1), psi j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => (by unfold psi; positivity))
    _ = ∑ i ∈ range (s.sup id + 1 - 112), psi (112+i) := by
      rw [sum_Ico_eq_sum_range]
    _ ≤ ∑ i ∈ range (s.sup id + 1 - 112), (113^2 / (2:ℝ)^56) * (3/4)^i :=
      sum_le_sum (fun i _ => psi_from_112 i)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
        (by norm_num : (3/4:ℝ) < 1)).sum_le_tsum (range (s.sup id + 1 - 112))
          (fun i _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)] at h
      convert h using 1; norm_num
  exact (mul_le_mul hC' hsum (sum_nonneg fun j _ => (by unfold psi; positivity))
    (by norm_num : (0:ℝ) ≤ 8000000000)).trans (by norm_num)

private def explicitSize : ℕ := (2^112)^256

private lemma fixed_window {n t : ℕ} (hn : explicitSize ≤ n) (ht : 1 ≤ t) (hk : t ≤ K n)
    (hr : (K n:ℝ)/t ≤ gauge n^2) : Window n t 112 ∧ threshold finalDegree ≤ gauge n := by
  have hsize : 0 < explicitSize := by unfold explicitSize; positivity
  have hn' := hsize.trans_le hn
  have hg : (2:ℝ)^112 ≤ gauge n := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by unfold gauge; positivity)
      (by decide : (256:ℕ) ≠ 0)).mp
    rw [gauge_pow hn']
    exact_mod_cast hn
  have hx : (512:ℝ)^2 ≤ gauge n := (by norm_num : (512:ℝ)^2 ≤ 2^112).trans hg
  have hpos : 0 < gauge n := by unfold gauge; positivity
  have hs : 512 ≤ √(gauge n) := (Real.le_sqrt (by norm_num) (by positivity)).mpr hx
  have hlog : log (gauge n) ≤ 2 * √(gauge n) := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hpos)
    rw [log_sqrt hpos.le] at h
    linarith
  have hnl : log (n:ℝ) ≤ gauge n := calc
    _ = log (gauge n ^ 256) := congrArg log (gauge_pow hn').symm
    _ = 256 * log (gauge n) := by simp [log_pow]
    _ ≤ 512 * √(gauge n) := by linarith
    _ ≤ gauge n := by
      simpa only [mul_self_sqrt hpos.le] using
        mul_le_mul_of_nonneg_right hs (sqrt_nonneg (gauge n))
  refine ⟨⟨hn',(show (128:ℝ) ≤ 2^112 by norm_num).trans hg,hnl,by exact_mod_cast hg,ht,hk,hr⟩,?_⟩
  exact (show threshold finalDegree ≤ (2:ℝ)^112 by
    norm_num [threshold, lengthExponent, degree, finalDegree, Radius.exponent, Radius.bits, height]).trans hg

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 1400 in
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
  have hx : 2 ≤ (2^112)^finalDegree := calc
    2 ≤ 2^10 := by decide
    _ ≤ 2^112 := Nat.pow_le_pow_right (by decide) hJ
    _ ≤ (2^112)^finalDegree := Nat.le_self_pow (by norm_num [finalDegree, Radius.exponent, Radius.bits, height]) _
  exact scale_cost (b:=finalDegree) (n:=f) ha hs reg hJ (offset_base d P) s.source (by norm_num) hQ hsub hn' hx hw hv

/-- Explicit coefficient of the independent growth estimate. -/
def boundedProfileConstant : ℝ := growthConstant finalDegree 112 3 + 30000

theorem boundedProfileConstant_ge : 400 ≤ boundedProfileConstant := by
  unfold boundedProfileConstant
  linarith [growth_pos finalDegree 112 (C := 3) (by norm_num)]


/-- It suffices to pay for one scale. Use the bound from the table and
packing estimates at a maximizer of E(s)/√s. -/
private theorem at_peak {Γ : Type u} [AddCommGroup Γ] [DecidableEq Γ]
    {A : Finset Γ} {n k t : ℕ} (ha : 0 ∈ A) (init : Net.Start A (degreeCut n) n)
    (hk : 0 < k) (hu : FewClosed A k (K n)) (hcard : A.card ≤ K n*k)
    (hshort : Shorter A (K n) t) :
    E A t ≤ boundedProfileConstant*t*(2+log ((K n:ℝ)/t)) := by
  let C := boundedProfileConstant
  have hnc : 400 ≤ C := by unfold C boundedProfileConstant; linarith [growth_pos finalDegree 112 (C := 3) (by norm_num)]
  have hne : A.Nonempty := ⟨0,ha⟩
  have hpos : 0 < n := by
    obtain ⟨S,⟨w⟩⟩ := init.2.2
    exact (card_pos.mpr (insert_nonempty 0 S)).trans_le w.fits
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hpos
  have hlarge : log A.card ≤ 2*log n := by
    have he := log_le_log (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_le.mpr init.2.1)
    simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using he
  have ht := hshort.1
  have htk := hshort.2.1
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hl : 0 ≤ log ((K n:ℝ)/t) :=
    log_nonneg ((one_le_div ht').mpr (Nat.cast_le.mpr htk))
  by_contra! hf
  have hlo : C*(2+log ((K n:ℝ)/t)) < 2*log n := by
    apply lt_of_mul_lt_mul_left _ ht'.le
    exact (show (t:ℝ)*(C*(2+log ((K n:ℝ)/t))) = C*t*(2+log ((K n:ℝ)/t)) by ring) ▸
      hf.trans_le ((E_le _ hne t).trans (mul_le_mul_of_nonneg_left hlarge ht'.le))
  have hn : explicitSize ≤ n := by
    by_contra! hh
    have logSize : log (explicitSize:ℝ) ≤ 28672 := by
      unfold explicitSize
      simp only [Nat.cast_pow, Nat.cast_ofNat, log_pow]
      have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
      norm_num at h2 ⊢
      linarith
    have hnLog := (Real.log_le_log hn' (by exact_mod_cast hh.le)).trans logSize
    have hC : 28672 ≤ C := by
      unfold C boundedProfileConstant
      linarith [growth_pos finalDegree 112 (C := 3) (by norm_num)]
    nlinarith only [hlo, hnLog, hC, hnc, hl, mul_nonneg (show 0 ≤ C by linarith) hl]
  have hratio : (K n:ℝ)/t ≤ gauge n^2 := by
    by_contra! hr
    have hp : 0 < gauge n := by exact exp_pos _
    have hj := log_le_log (pow_pos hp 2) hr.le
    rw [log_pow,gauge,log_exp] at hj
    norm_num at hj
    nlinarith only [hj,hl,hlo,hnc]
  have he := cover_step_fixed ha init hk hu hcard hn hshort hratio
  apply hf.not_ge
  refine he.trans ?_
  have hle : growthConstant finalDegree 112 3 ≤ C := by unfold C boundedProfileConstant; linarith
  gcongr; linarith

lemma shift_E {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) (s : ℕ) :
    E (A.image (· - x)) s = E A s := by
  unfold E
  rw [← sub_singleton,sub_eq_add_neg,neg_singleton,nsmul_add,nsmul_singleton,card_add_singleton]

private theorem peak {Γ : Type u} [AddCommGroup Γ] [DecidableEq Γ] (A : Finset Γ)
    {k : ℕ} (hk : 0 < k) :
    ∃ t, Shorter A k t ∧ E A k ≤ E A t * √((k:ℝ)/t) := by
  have hmem : k ∈ Icc 1 k := mem_Icc.mpr ⟨hk,le_rfl⟩
  obtain ⟨t,ht,top⟩ := exists_max_image (Icc 1 k)
    (fun s => E A s / √(s:ℝ)) ⟨k,hmem⟩
  obtain ⟨ht₀,htk⟩ := mem_Icc.mp ht
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht₀
  have best (s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ k) :
      E A s ≤ E A t * √((s:ℝ)/t) := by
    have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
    have h := (div_le_div_iff₀ (sqrt_pos.mpr hs') (sqrt_pos.mpr ht')).mp
      (top s (mem_Icc.mpr ⟨hs,hsk⟩))
    rw [sqrt_div hs'.le,← mul_div_assoc]
    exact (le_div_iff₀ (sqrt_pos.mpr ht')).mpr h
  exact ⟨t,⟨ht₀,htk,fun s hs hst => best s hs (hst.trans htk)⟩,best _ hk le_rfl⟩

private lemma pay_peak {k t C : ℝ} (ht : 0 < t) (hk : 0 < k) (hc : 0 ≤ C) :
    C*t*(2+log (k/t))*√(k/t) ≤ 2*C*k := by
  have hp := div_pos hk ht
  have hlog : 2+log (k/t) ≤ 2*√(k/t) := by
    have h := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
    rw [log_sqrt hp.le] at h
    linarith
  calc
    _ ≤ C*t*(2*√(k/t))*√(k/t) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (mul_nonneg hc ht.le))
        (sqrt_nonneg _)
    _ = 2*C*t*(√(k/t))^2 := by ring
    _ = _ := by rw [sq_sqrt hp.le]; field_simp

/-- Only the endpoint used by the certificate argument. -/
theorem endpoint {Γ : Type u} [AddCommGroup Γ] [DecidableEq Γ] {A : Finset Γ}
    (hn : A.Nonempty) (he : Escapes A (K A.card)) :
    E A (K A.card) ≤ 2*boundedProfileConstant*K A.card := by
  have hk := K_pos (card_pos.mpr hn)
  obtain ⟨x,hx⟩ := hn
  let B := A.image (· - x)
  have h0 : 0 ∈ B := mem_image.mpr ⟨x,hx,sub_self _⟩
  have hb : B.card = A.card := card_image_of_injective _ sub_left_injective
  have init : Net.Start B (degreeCut A.card) A.card := by rw [← hb]; exact Net.start_full h0 _
  have fit : B.card ≤ K A.card*K A.card := hb.trans_le ((card_le_K_sq _).trans_eq (sq _))
  obtain ⟨t,hs,top⟩ := peak B hk
  have here := at_peak h0 init hk (he.few.translate x) fit hs
  rw [← shift_E A x]
  exact top.trans ((mul_le_mul_of_nonneg_right here (sqrt_nonneg _)).trans
    (pay_peak (Nat.cast_pos.mpr hs.1) (Nat.cast_pos.mpr hk) (by linarith [boundedProfileConstant_ge])))

end
end Green27.PairWeights.Color
