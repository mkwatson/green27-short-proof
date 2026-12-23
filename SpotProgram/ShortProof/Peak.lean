module

public import SpotProgram.ShortProof.Cost
public import SpotProgram.ShortProof.Slices

@[expose] public section

namespace Green27.ShortProof.Color
open Finset Real Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

section
/-! Maximize the normalized logarithm once over the full interval.
Only the length used to construct the cover is clipped at K. -/

universe u

set_option exponentiation.threshold 4100

/-- The endpoint charges have ratio at most 3/4 from level 112 on. -/
theorem dyadic_tail (s : Finset ℕ) (hs : ∀ j ∈ s, 112 ≤ j) :
    coefficient * ∑ j ∈ s, psi j ≤ 1/4 := by
  have hsqrt : (√(2:ℝ))⁻¹ ≤ 5/7 := by
    have h : (7/5:ℝ) ≤ √2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    exact (inv_anti₀ (by norm_num) h).trans_eq (by norm_num)
  have step (j : ℕ) (hj : 112 ≤ j) : psi j ≤ 4*psi j - 4*psi (j+1) := by
    have h : (112:ℝ) ≤ j := by exact_mod_cast hj
    have hp : ((j:ℝ)+2)^2 ≤ (21/20)*((j:ℝ)+1)^2 := by nlinarith
    have hh := mul_le_mul hp hsqrt (by positivity) (by positivity)
    unfold psi
    rw [pow_succ ((√(2:ℝ))⁻¹) j,Nat.cast_add,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ ((√(2:ℝ))⁻¹)^j by positivity),
      show 0 ≤ ((j:ℝ)+1)^2*((√(2:ℝ))⁻¹)^j by positivity]
  have hsub : s ⊆ Ico 112 (s.sup id + 112) := fun j hj =>
    mem_Ico.mpr ⟨hs j hj,lt_of_le_of_lt (le_sup (f:=id) hj) (by omega)⟩
  have hsum : ∑ j ∈ s, psi j ≤ 4*psi 112 := calc
    _ ≤ ∑ j ∈ Ico 112 (s.sup id + 112), psi j :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold psi; positivity)
    _ ≤ ∑ j ∈ Ico 112 (s.sup id + 112), (4*psi j - 4*psi (j+1)) :=
      sum_le_sum (fun j hj => step j (mem_Ico.mp hj).1)
    _ ≤ _ := by
      rw [sum_Ico_eq_sum_range]
      simp only [add_assoc]
      rw [sum_range_sub' (fun j => 4*psi (112+j)),add_zero]
      exact sub_le_self _ (by unfold psi; positivity)
  have hpow : (√(2:ℝ))^112 = (2:ℝ)^56 := by
    rw [show (112:ℕ) = 2*56 by decide, pow_mul, sq_sqrt (by norm_num)]
  apply (mul_le_mul_of_nonneg_left hsum (show 0 ≤ coefficient by unfold coefficient; positivity)).trans
  rw [psi, inv_pow, hpow]
  norm_num [coefficient]

def explicitSize : ℕ := (2^112)^256

private lemma fixed_window {n t : ℕ} (hn : explicitSize ≤ n) (ht : 1 ≤ t) (hk : t ≤ K n)
    (hr : (K n:ℝ)/t ≤ gauge n^2) : Window n t 112 ∧ threshold 3904 ≤ gauge n := by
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
  exact (show threshold 3904 ≤ (2:ℝ)^112 by
    norm_num [threshold, lengthExponent, Radius.bits, height]).trans hg

/-- Count at the maximizing length U, but construct the cover at min(U,K). -/
private theorem at_peak {G : Type u} [AddCommGroup G] [DecidableEq G]
    {A : Finset G} {t U : ℕ} (ha : 0 ∈ A) (hu : Escapes A (K A.card))
    (hn : explicitSize ≤ A.card) (hs : Peak A (K A.card) t U) :
    E A U ≤ 2^163*t*(2+log ((K A.card:ℝ)/t)) := by
  have hk := K_pos (card_pos.mpr (show A.Nonempty from ⟨0,ha⟩))
  have ht : 0 < (t:ℝ) := Nat.cast_pos.mpr hs.pos
  have hl := log_nonneg ((one_le_div ht).mpr (Nat.cast_le.mpr hs.short))
  by_cases hr : (K A.card:ℝ)/t ≤ gauge A.card^2
  · obtain ⟨reg,hm⟩ := fixed_window hn hs.pos hs.short hr
    have fit : A.card ≤ K A.card*K A.card := (card_le_K_sq _).trans_eq (sq _)
    obtain ⟨d⟩ := Net.prepare ha (degreeCut A.card) hk hu fit
    obtain ⟨s⟩ := Atlas.layout d reg (by decide)
    obtain ⟨P,Q,f,hP,hQ,hf,hsub⟩ := compress s reg ha (by decide) hk hu fit
    have cost := scale_cost ha hs reg (offset_base d P) s.source hQ hsub hf dyadic_tail
      (error_cost d reg hm hP)
    exact cost.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  unfold gauge at hr
  have hj := log_le_log (pow_pos (exp_pos _) 2) (le_of_not_ge hr)
  rw [log_pow,log_exp] at hj
  push_cast at hj
  rcases hs.clip with rfl|he
  · apply (E_le _ ⟨0,ha⟩ _).trans
    rw [mul_assoc,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl,hj]) ht.le
  · rw [← he,div_self ht.ne',log_one] at hj
    have hn' : 1 < (A.card:ℝ) := by
      have h : 1 < explicitSize := one_lt_pow₀ (one_lt_pow₀ (by decide) (by decide)) (by decide)
      exact_mod_cast h.trans_le hn
    linarith [log_pos hn']

private theorem peak {G : Type u} [AddCommGroup G] [DecidableEq G] (A : Finset G)
    {k : ℕ} (hk : 0 < k) :
    ∃ t U, Peak A k t U ∧ E A (2^360*k) ≤ E A U * (√((k:ℝ)/t)*2^180) := by
  let M := 2^360*k
  have hm : 1 ≤ M := Nat.mul_pos (by positivity) hk
  obtain ⟨U,hU,top⟩ := exists_max_image (Icc 1 M)
    (fun s => E A s / √(s:ℝ)) ⟨M,mem_Icc.mpr ⟨hm,le_rfl⟩⟩
  obtain ⟨hu,hub⟩ := mem_Icc.mp hU
  let t := min U k
  have ht : 1 ≤ t := le_min hu hk
  have hp : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hle : t ≤ U := min_le_left _ _
  have best (s : ℕ) (hs : 1 ≤ s) (hsm : s ≤ M) :
      E A s ≤ E A U * √((s:ℝ)/t) := by
    have h₀ := top s (mem_Icc.mpr ⟨hs,hsm⟩)
    have h₁ := h₀.trans (div_le_div_of_nonneg_left (log_natCast_nonneg _)
      (sqrt_pos.mpr hp) (sqrt_le_sqrt (Nat.cast_le.mpr hle)))
    have hsp : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
    rw [sqrt_div hsp.le,← mul_div_assoc]
    exact (le_div_iff₀ (sqrt_pos.mpr hp)).mpr
      ((div_le_div_iff₀ (sqrt_pos.mpr hsp) (sqrt_pos.mpr hp)).mp h₁)
  have clip : U = t ∨ t = k := (le_total U k).imp (fun h => (min_eq_left h).symm) min_eq_right
  refine ⟨t,U,⟨ht,min_le_right _ _,clip,?_,fun s hs hst =>
    best _ hs (hst.trans (hle.trans hub))⟩,?_⟩
  · rcases clip with he|he
    · rw [← he]; exact Nat.le_mul_of_pos_left _ (by positivity)
    · rw [he]; exact hub
  · have h := best M hm le_rfl
    unfold M at h
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_assoc,
        Real.sqrt_mul (by positivity : (0:ℝ) ≤ 2^360),
        show √((2:ℝ)^360) = 2^180 by rw [show (360:ℕ)=180*2 by decide,pow_mul,sqrt_sq (by positivity)],
        mul_comm ((2:ℝ)^180)] at h
    exact h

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

/-- The entire long sumset is below the equal-half Pascal threshold. -/
theorem long_profile {G : Type u} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (ha : 0 ∈ A) (he : Escapes A (K A.card)) (hsize : explicitSize ≤ A.card) :
    E A (2^360*K A.card) ≤ 2^344*K A.card := by
  have hk := K_pos (card_pos.mpr (show A.Nonempty from ⟨0,ha⟩))
  obtain ⟨t,U,hs,top⟩ := peak A hk
  have here := at_peak ha he hsize hs
  rw [← mul_assoc] at top
  have h := pay_peak (Nat.cast_pos.mpr hs.pos) (Nat.cast_pos.mpr hk) (by positivity : (0:ℝ) ≤ 2^163)
  apply top.trans
  exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right here (sqrt_nonneg _)).trans h)
    (by positivity : (0:ℝ) ≤ 2^180)).trans_eq (by ring)

end

section
/-!
# The prime lower bound from the Pascal slice and group profile bounds

A small closed rectangle gives a sumset bound by counting multisets. If
all small rectangles admit exits, the long count applies to the whole set.
Pascal growth in two equal halves forces the long sumset to contain a full orbit.
-/

set_option exponentiation.threshold 400

noncomputable def C : ℝ := 2^346 + 27*(explicitSize:ℝ)
noncomputable def primeLowerConstant : ℝ := (C^2)⁻¹

theorem primeLowerConstant_pos : 0 < primeLowerConstant := by
  unfold primeLowerConstant C
  positivity

private lemma small_order {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {U V : Finset G} {k : ℕ} (hk : 0 < k) (hU : U.Nonempty) (hV : V.Nonempty)
    (hUk : U.card ≤ k) (hVk : V.card ≤ k)
    (h : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c) :
    log (Nat.card G).minFac ≤ 27*k := by
  have hs := small_sumsets hUk hVk
  have ho := (pascal_order hU hV h hk hs).trans (Nat.pow_le_pow_left hs _)
  have hl := log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _)) (Nat.cast_le.mpr ho)
  have h8 : log 8 ≤ 3 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,log_pow] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg k)]

/-- At the long length the logarithm is below the Pascal threshold.
Both halves and the complete orbit are counted in the same sumset. -/
private lemma full_order {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {A : Finset G} (ha : 0 ∈ A) (hu : Escapes A (K A.card)) (hk : explicitSize ≤ A.card)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧ a ≠ c) :
    log (Nat.card G).minFac ≤ 2^344*K A.card := by
  let t := K A.card
  have hn : A.Nonempty := ⟨0,ha⟩
  have ht : 0 < t := K_pos (card_pos.mpr hn)
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hE : E A (2^360*t) ≤ 2^344*t := long_profile ha hu hk
  have hhalf : (1:ℝ)/2 ≤ log 2 := by
    have he := log_le_sub_one_of_pos (show (0:ℝ) < 1 / 2 by norm_num)
    rw [log_div one_ne_zero (by norm_num),log_one] at he
    linarith only [he]
  have hg : ((2^360*t) • A).card < 2^(2^359*t) := by
    by_contra! hle
    have hl := log_le_log (Nat.cast_pos.mpr (show 0 < (2:ℕ)^(2^359*t) by positivity))
      (Nat.cast_le.mpr hle)
    simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,log_pow] at hl
    change _ ≤ E A (2^360*t) at hl
    linarith only [hl,hE,ht',mul_le_mul_of_nonneg_left hhalf ht'.le]
  have hsize : (Nat.card G).minFac ≤ ((2^360*t) • A).card := by
    rw [show 2^360*t = 2*(2^359*t) by ring] at hg ⊢
    exact pascal_half hn h (by positivity) hg
  exact (log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _)) (Nat.cast_le.mpr hsize)).trans hE

private theorem normalized {G : Type*} [AddCommGroup G] [Finite G]
    (A : Finset G) (hz : 0 ∈ A)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    primeLowerConstant * (Real.log (Nat.card G).minFac)^2 ≤ A.card := by
  classical
  have hn : A.Nonempty := ⟨0,hz⟩
  have ordered (U : Finset G) (hUA : U ⊆ A) (V : Finset G) (hVA : V ⊆ A)
      (hclosed : ¬ HasExit A U V) :
      ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c := by
    intro a haU b hbV
    obtain ⟨u, hu, v, hv, heq, hdiff⟩ := ha a (hUA haU) b (hVA hbV)
    have hin : (u ∈ U ∧ v ∈ V) ∨ (v ∈ U ∧ u ∈ V) := by
      by_contra h
      exact hclosed ⟨a, haU, b, hbV, u, hu, v, hv, heq, h⟩
    rcases hin with ⟨huU, hvV⟩ | ⟨hvU, huV⟩
    · refine ⟨u, huU, v, hvV, heq, ?_⟩
      intro h
      exact hdiff (.inl ⟨h, add_left_cancel (by simpa only [h] using heq)⟩)
    · have heq' : a + b = v + u := by simpa only [add_comm u v] using heq
      refine ⟨v, hvU, u, huV, heq', ?_⟩
      intro h
      exact hdiff (.inr ⟨h, add_left_cancel (by simpa only [h] using heq')⟩)
  have hall := ordered A (Subset.refl _) A (Subset.refl _) (by
    rintro ⟨a,_,b,_,u,hu,v,hv,_,hdiff⟩
    exact hdiff (.inl ⟨hu,hv⟩))
  have hk := K_pos (card_pos.mpr hn)
  have hK := K_le (card_pos.mpr hn)
  have h1 : 1 ≤ √(A.card:ℝ) := by
    simpa using sqrt_le_sqrt (show (1:ℝ) ≤ A.card by exact_mod_cast card_pos.mpr hn)
  have hs : log (Nat.card G).minFac ≤ C*√(A.card:ℝ) := by
    unfold C
    have h0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) explicitSize) (sqrt_nonneg (A.card:ℝ))
    by_cases ht : explicitSize ≤ A.card
    · by_cases he : Escapes A (K A.card)
      · linarith only [full_order hz he ht hall,hK,h0,h1]
      · unfold Escapes at he
        push Not at he
        obtain ⟨U,hUA,V,hVA,hU,hV,hUk,hVk,hclosed⟩ := he
        linarith only [small_order hk hU hV hUk.le hVk.le (ordered U hUA V hVA hclosed),hK,h0,h1]
    · have h2 := (Nat.cast_le (α:=ℝ) |>.mpr (le_of_not_ge ht)).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) h1)
      linarith only [small_order (card_pos.mpr hn) hn hn le_rfl le_rfl hall,h2,h1]
  have hsq := pow_le_pow_left₀ (log_natCast_nonneg _) hs 2
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at hsq
  exact (inv_mul_le_iff₀ (show (0:ℝ) < C^2 by unfold C; positivity)).mpr hsq

theorem prime_lower_explicit (p : ℕ) (hp : p.Prime) (A : Finset (ZMod p)) (hn : A.Nonempty)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    primeLowerConstant * (Real.log p)^2 ≤ A.card := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := hn
  let B := A.image (· - x)
  have hb : B.card = A.card := card_image_of_injective _ sub_left_injective
  rw [← hb]
  suffices primeLowerConstant * (log (Nat.card (ZMod p)).minFac)^2 ≤ B.card by
    simpa only [Nat.card_zmod,hp.minFac_eq] using this
  apply normalized B (mem_image.mpr ⟨x,hx,sub_self _⟩)
  intro a h b h'
  obtain ⟨a,ha',rfl⟩ := mem_image.mp h
  obtain ⟨b,hb',rfl⟩ := mem_image.mp h'
  obtain ⟨u,hu,v,hv,he,hd⟩ := ha a ha' b hb'
  refine ⟨_,mem_image_of_mem _ hu,_,mem_image_of_mem _ hv,?_,?_⟩
  · rw [sub_add_sub_comm,he,sub_add_sub_comm]
  · simpa using hd

end

end
end Green27.ShortProof.Color
