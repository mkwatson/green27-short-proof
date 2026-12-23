module

public import SpotProgram.Constant.LongSums

@[expose] public section

/-!
# A uniform estimate at a fixed multiple of the square-root scale

For smaller inputs stop after the first stable cover. The displacement cap
can be set directly, since the logarithm of its depth is bounded. For
larger inputs use the full packing construction, still at scale K.
-/

namespace Green27.Constant.Color
open Finset Real Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A P : Finset G}
  {n r k : ℕ}

lemma log_explicitSize : log (explicitSize:ℝ) ≤ 1422 := by
  simp only [explicitSize,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  linarith only [log_two_bound]

/-- Subtracting a letter is the same as adding all the other
letters and subtracting a fixed translate. -/
private lemma translate_difference (P : Finset G) (L : ℕ) :
    E (P-P) L ≤ E P (P.card*L) := by
  have h : P-P ⊆ P.card • P + {-(∑ x ∈ P, x)} := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    have hs : (∑ x ∈ P.erase y, x) + x ∈ P.card • P := by
      rw [← card_erase_add_one hy,succ_nsmul]
      exact add_mem_add (total_mem fun _ hi => (mem_erase.mp hi).2) hx
    have he : x-y = ((∑ x ∈ P.erase y, x) + x) + -(∑ x ∈ P, x) := by
      rw [← sum_erase_add P _ hy]
      abel
    rw [he]
    exact add_mem_add hs (mem_singleton_self _)
  have h' := log_mono (nsmul_subset_nsmul_left (n:=L) h)
  rw [nsmul_add,← mul_nsmul,nsmul_singleton,card_add_singleton] at h'
  exact h'

set_option exponentiation.threshold 300 in
lemma first_offsets (d : Net.Labels A (512*K A.card) A.card)
    (hk : 65536 ≤ K A.card) (hn : A.card < explicitSize) (ha : A.Nonempty) :
    E (8 • Net.errors d.P d.r) (2^30*K A.card) ≤ (if K A.card ≤ d.S.card then 320000 else 640000)*K A.card := by
  let t := K A.card
  have ht : 65536 ≤ t := hk
  have hp : 0 < A.card := card_pos.mpr ha
  have hc : 127*d.P.card ≤ t := by
    have h := d.budget
    change 512*t*d.P.card ≤ 512*t+4*A.card at h
    have hh : A.card ≤ t*t := (card_le_K_sq _).trans_eq (sq _)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < t by omega)
    rw [mul_left_comm t 127]
    rw [mul_assoc] at h
    have hh' := Nat.mul_le_mul_left t ht
    rw [mul_comm t 65536] at hh'
    omega
  have hc' : 127*(d.P.card:ℝ) ≤ t := by exact_mod_cast hc
  have hln : log A.card ≤ 1422 :=
    (log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hn.le)).trans log_explicitSize
  have hr := d.raw_depth
  have hf : log (Net.factor A.card) ≤ 4+1422 := by
    have hle : Net.factor A.card ≤ 16*A.card := by
      unfold Net.factor Net.sep Net.reach
      omega
    have h := log_le_log (Nat.cast_pos.mpr (Net.factor_pos _)) (Nat.cast_le.mpr hle)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (Nat.cast_pos.mpr hp).ne',
      show (16:ℝ) = 2^4 by norm_num,log_pow,Nat.cast_ofNat] at h
    linarith only [h,hln,log_two_bound]
  let c : ℝ := if t ≤ d.S.card then 320000 else 640000
  have hdepth : log d.r ≤ 127*c - 30000 := by
    have hpos := log_natCast_nonneg A.card
    have hfac := log_natCast_nonneg (Net.factor A.card)
    apply hr.trans
    unfold c
    split
    · rename_i hh
      have hs : A.card ≤ d.S.card^2 := (card_le_K_sq _).trans (Nat.pow_le_pow_left hh 2)
      have hl := log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr hs)
      rw [Nat.cast_pow,log_pow,Nat.cast_ofNat] at hl
      have hd := mul_le_mul_of_nonneg_left
        (show 40*(log A.card - log d.S.card)+1 ≤ 40*711+1 by linarith only [hl,hln]) hfac
      linarith only [hd,hf]
    · have hd := mul_le_mul_of_nonneg_left
        (show 40*(log A.card - log d.S.card)+1 ≤ 40*1422+1 by
          linarith only [hln,log_natCast_nonneg d.S.card]) hfac
      linarith only [hd,hf]
  have htr : 0 < (t:ℝ) := Nat.cast_pos.mpr (show 0 < t by omega)
  have hrr : 0 < (d.r:ℝ) := Nat.cast_pos.mpr d.r_pos
  let L := d.r * (8*(2^30*t))
  have hL : t ≤ L :=
    (show t ≤ 8*(2^30*t) by omega).trans (Nat.le_mul_of_pos_left _ d.r_pos)
  have hlog : log ((d.P.card + d.P.card*L + 1:ℕ):ℝ) ≤ 127*c := by
    have hle : d.P.card+d.P.card*L+1 ≤ 4*L*t := by
      have h1 := Nat.mul_le_mul_right L (show d.P.card ≤ t by omega)
      have h2 : t ≤ t*L := Nat.le_mul_of_pos_right _ (by omega)
      rw [mul_assoc,mul_comm L t]
      omega
    have h := log_le_log (by positivity : (0:ℝ) < ((d.P.card+d.P.card*L+1:ℕ):ℝ))
      (Nat.cast_le.mpr hle)
    have hlt : log (t:ℝ) ≤ 1422 :=
      (log_le_log htr (Nat.cast_le.mpr (K_le_self A.card))).trans hln
    have he : 4*L*t = 2^35 * d.r * t * t := by unfold L; ring
    rw [he] at h
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
      log_mul (by positivity : (0:ℝ)<2^35*d.r*t).ne' htr.ne',
      log_mul (by positivity : (0:ℝ)<2^35*d.r).ne' htr.ne',
      log_mul (by positivity : (0:ℝ)<2^35).ne' hrr.ne', log_pow] at h
    apply h.trans
    linarith only [log_two_bound,hdepth,hlt]
  have hbound : E d.P (d.P.card*L) ≤ c*t := by
    apply (mark_count d.P (d.P.card*L)).trans
    have hc0 : 0 ≤ c := by unfold c; split <;> norm_num
    linarith only [mul_le_mul_of_nonneg_right hc' hc0,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg d.P.card)]
  rw [Net.errors_eq]
  unfold E
  rw [← mul_nsmul,← mul_nsmul]
  exact (translate_difference d.P L).trans hbound

lemma short_table (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (hk : 65536 ≤ K A.card) (hn : A.card < explicitSize) :
    E A (2^21*K A.card) ≤ 1121174*K A.card := by
  let t := K A.card
  have ht : 65536 ≤ t := hk
  have ht' : 0 < t := by omega
  have hc : A.card ≤ t*t := (card_le_K_sq _).trans_eq (sq _)
  obtain ⟨d⟩ := Net.prepare ha (Net.start_full ha (512*t)) ht' hu hc
  let F := 8 • Net.errors d.p.P d.p.r
  let Q := insert 0 (d.roots.image Subtype.val)
  let X := signed (d.I.image Subtype.val)
  have hF : 0 ∈ F := zero_mem_nsmul (Net.errors_zero d.p.zero _)
  have hQ : Q.card ≤ 17*t := by
    have hsize := (card_insert_le 0 (d.roots.image Subtype.val)).trans
      (Nat.add_le_add_right (card_image_le.trans d.small) _)
    exact hsize.trans (by change 16*t+1 ≤ 17*t; omega)
  have hX : 0 ∈ X := signed_zero _
  have hsub : A ⊆ Q + F + X := by
    intro x hx
    have he : x-(d.p.f x).val ∈ F :=
      nsmul_subset_nsmul (Subset.refl _) (Net.errors_zero d.p.zero _) (by decide : 1 ≤ 8)
        (by simpa using d.p.offset _ hx)
    rcases mem_union.mp (d.full x hx) with hs|hs
    · have hy : (d.p.f x).val ∈ X := mem_signed (mem_image_of_mem _ hs)
      simpa using add_mem_add (add_mem_add (mem_insert_self 0 (d.roots.image Subtype.val)) he) hy
    · have hy : (d.p.f x).val ∈ Q := mem_insert_of_mem (mem_image_of_mem _ hs)
      simpa [add_comm] using add_mem_add (add_mem_add hy he) hX
  have hrow (i : d.p.S) (hi : i ∈ d.I) : Usable d.I d.T i (cap t t (2^9)) := by
    obtain ⟨Z,hZ,hdeg,hsource⟩ := d.exceptions i hi
    let Y := (d.I.erase i) \ Z
    have hsize : (d.I.erase i).card ≤ Y.card + Z.card := card_le_card_sdiff_add_card
    refine ⟨Y,sdiff_subset,by omega,fun u => ?_⟩
    have hc' : 512*t ≤ cap t t (2^9) := by
      unfold cap
      rw [sq,← mul_assoc,Nat.mul_div_cancel _ ht']
      omega
    apply le_trans _ ((hdeg u).trans hc')
    apply card_le_card
    intro y hy
    obtain ⟨hy,c,he⟩ := mem_filter.mp hy
    obtain ⟨hy,hz⟩ := mem_sdiff.mp hy
    have hh := hsource y hy hz c
    rw [he] at hh
    exact mem_sdiff.mpr ⟨hh,hz⟩
  have hlong : E (X + 2 • F) (2^22*t) ≤ 779153*t + E F (2^30*t) :=
    long_rows ha hu hk d (Subset.refl _) hrow (Subset.refl _)
  have hoff : E F (2^30*t) ≤ (if t ≤ d.p.S.card then 320000 else 640000)*t := first_offsets d.p hk hn ⟨0,ha⟩
  have hq := alphabet_count (N:=2^21*t) (u:=35) Q hQ (by omega)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hq
  have hjoin : A ⊆ Q + (X + 2 • F) := by
    rw [add_assoc,add_comm F] at hsub
    exact hsub.trans (add_subset_add (Subset.refl _) (add_subset_add (Subset.refl _)
      (by rw [two_nsmul]; exact subset_add_left _ hF)))
  have hE : E A (2^21*t) ≤ E Q (2^21*t) + E (X + 2 • F) (2^21*t) := by
    apply (log_mono (nsmul_subset_nsmul_left (n:=2^21*t) hjoin)).trans
    rw [nsmul_add]
    exact log_add _ _
  have hzero : 0 ∈ X + 2 • F := by simpa using add_mem_add hX (zero_mem_nsmul (n:=2) hF)
  have h2 := mono_E hzero (Subset.refl _) (show 2^21*t ≤ 2^22*t by omega)
  change E A (2^21*t) ≤ 1121174*t
  apply hE.trans
  by_cases hf : t ≤ d.p.S.card
  · rw [ite_eq_left hf] at hoff
    apply (add_le_add hq (h2.trans
      (hlong.trans (add_le_add le_rfl hoff)))).trans
    linarith only [Nat.cast_nonneg (α:=ℝ) t]
  · rw [ite_eq_right hf] at hoff
    have hi : d.I = ∅ := by
      rcases d.sizes with hi|⟨hm,_⟩
      · exact hi
      exact (hf (hm.trans ((card_le_univ _).trans_eq (Fintype.card_coe _)))).elim
    have hx : X = {0} := by simp [X,hi,signed]
    rw [hx,show ({0}:Finset G) = 0 by rfl,zero_add]
    have h1 : E (2 • F) (2^21*t) ≤ E F (2^30*t) := by
      unfold E
      rw [← mul_nsmul]
      exact mono_E hF (Subset.refl _) (by omega)
    apply (add_le_add hq (h1.trans hoff)).trans
    linarith only [Nat.cast_nonneg (α:=ℝ) t]

lemma large_window (hn : explicitSize ≤ n) (hk : 0 < K n) :
    Window n (K n) 9 ∧ threshold 35 ≤ gauge n := by
  have hg : 2^8 ≤ gauge n := by
    have hn' : 0 < n := (show 0 < explicitSize by unfold explicitSize; positivity).trans_le hn
    apply (pow_le_pow_iff_left₀ (by positivity) (by unfold gauge; positivity)
      (by decide : (256:ℕ) ≠ 0)).mp
    rw [gauge_pow hn']
    exact_mod_cast hn
  have hratio : (K n:ℝ)/K n ≤ gauge n^2 := by
    rw [div_self (Nat.cast_pos.mpr hk).ne']
    exact one_le_pow₀ (by linarith)
  obtain ⟨h,_⟩ := fixed_window hn hk le_rfl hratio
  refine ⟨⟨h.positive,h.large,h.log_le,?_,hk,le_rfl,hratio⟩,?_⟩
  · exact le_trans (by norm_num : ((2^9:ℕ):ℝ) ≤ ((2^80:ℕ):ℝ)) h.bottom
  · exact le_trans (by norm_num [threshold,lengthExponent,degree,Radius.bits,height] :
      threshold 35 ≤ (2:ℝ)^8) hg

set_option exponentiation.threshold 600 in
lemma long_padding (hk : 512 ≤ k) : 2^30*k ≤ errorLength 35 k := by
  rw [errorLength,lengthExponent,pow_succ k]
  have h : (2:ℕ)^30 ≤ 2^degree 35 := Nat.pow_le_pow_right (by decide) (by norm_num [degree])
  exact Nat.mul_le_mul_right _ (h.trans (Nat.pow_le_pow_left (show 2 ≤ k by omega) _))

private lemma add_long_costs {a q p x f t r v w : ℝ}
    (_ht : 0 < t) (hr : 0 ≤ r) (_hr' : r ≤ 3*t) (hv : 0 ≤ v) (hb : (r+1)*v ≤ t)
    (he : a ≤ q+p+x+f) (hq : q ≤ 32554*t) (hp : p ≤ v)
    (hx : x ≤ 779153*t + w) (hw : w ≤ v)
    (hf : f ≤ 309465*t + r*v) : a ≤ 1121174*t := by
  have hrv := mul_nonneg hr hv
  linarith only [hb,he,hq,hp,hx,hw,hf,hrv]

private lemma levels_budget (reg : Window n (K n) 9) :
    ((Ico 9 (top n)).card:ℝ) ≤ 3*K n := by
  have hcount : ((Ico 9 (top n)).card:ℝ) ≤ top n := by
    exact_mod_cast (show (Ico 9 (top n)).card ≤ top n by simp)
  exact hcount.trans (reg.levels.trans (mul_le_mul_of_nonneg_left
    ((le_self_pow₀ reg.one (by decide : (128:ℕ) ≠ 0)).trans reg.k_lower) (by norm_num)))

private lemma bottom_rows (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (hk : 65536 ≤ K A.card) {d : First A A.card} {X F : Finset G}
    (hp : early d ⊆ F) (hs : StageSource d (K A.card) 9 X) :
    E (signed X) (2*(2^21*K A.card)) ≤ 779153*K A.card + E F (2^30*K A.card) := by
  obtain ⟨R,hr,rfl,h⟩ := hs.rows
  rw [show 2*(2^21*K A.card) = 2^22*K A.card by ring]
  have hz : 0 ∈ 2 • early d := zero_mem_nsmul (early_zero _)
  exact (log_mono (nsmul_subset_nsmul_left (subset_add_left _ hz))).trans
    (long_rows ha hu hk d hr h hp)

private lemma apply_costs (Q F X : Finset G) (h0 : 0 ∈ F) {t : ℕ} (ht : 512 ≤ t)
    {r : ℕ} {f : ℝ} (hr : (r:ℝ) ≤ 3*t) (hq : Q.card ≤ 4100*t)
    (hcost : E A (2^21*t) ≤ E Q (2^21*t) + E F (2^21*t) + E X (2*(2^21*t)) + f)
    (hb : ((r:ℝ)+1)*E F (errorLength 35 t) ≤ t)
    (hrow : E X (2*(2^21*t)) ≤ 779153*t + E F (2^30*t))
    (hshift : f ≤ 309465*t + r*E F (errorLength 35 t)) :
    E A (2^21*t) ≤ 1121174*t := by
  have htr : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 := mono_E h0 (Subset.refl _) ((show 2^21*t ≤ 2^30*t by omega).trans (long_padding ht))
  have h2 := mono_E h0 (Subset.refl _) (long_padding ht)
  have hv : 0 ≤ E F (errorLength 35 t) := log_natCast_nonneg _
  exact add_long_costs htr (Nat.cast_nonneg r) hr hv hb hcost (few_names hq) h1 hrow h2 hshift

private lemma combine_cover {s : Finset ℕ} {F : ℕ → Finset G} {f : ℕ → ℕ}
    {X Q F₀ : Finset G} {t : ℕ} (h0 : 0 ∈ F₀) (hp : F₀ ⊆ P) (ht : 512 ≤ t)
    (hr : (s.card:ℝ) ≤ 3*t) (hq : Q.card ≤ 4100*t)
    (hc : A ⊆ Q + P + 2 • X + ∑ j ∈ s, f j • F j)
    (hb : ((s.card:ℝ)+1)*E P (errorLength 35 t) ≤ t)
    (hrow : E X (2*(2^21*t)) ≤ 779153*t + E P (2^30*t))
    (hshift : (∑ j ∈ s, E (F j) (f j*(2^21*t))) ≤
      309465*t + s.card*E P (errorLength 35 t)) :
    E A (2^21*t) ≤ 1121174*t :=
  apply_costs Q P X (hp h0) ht hr hq (log_decompose hc (2^21*t)) hb hrow hshift

set_option maxRecDepth 4096 in
theorem long_table (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (hk : 65536 ≤ K A.card) (hn : explicitSize ≤ A.card) :
    E A (2^21*K A.card) ≤ 1121174*K A.card := by
  have hk' : 0 < K A.card := K_pos (card_pos.mpr ⟨0,ha⟩)
  have hc : A.card ≤ K A.card * K A.card := (card_le_K_sq _).trans_eq (sq _)
  obtain ⟨reg,hm⟩ := large_window hn hk'
  obtain ⟨d⟩ := Net.prepare ha (Net.start_full ha (degreeCut A.card)) hk' hu hc
  obtain ⟨s⟩ := Atlas.layout d reg le_rfl
  obtain ⟨P,Q,f,hP,hQ,hf,hcov⟩ := compress s reg ha le_rfl hk' hu hc
  have hp := offset_base d P
  have hq : Q.card ≤ 4100*K A.card := by
    rw [div_self (Nat.cast_pos.mpr hk').ne',one_pow,mul_one] at hQ
    exact_mod_cast hQ
  exact combine_cover (A:=A) (t:=K A.card) (s:=Ico 9 (top A.card))
    (F:=shifts d (K A.card)) (f:=f) (P:=offsets d P) (X:=signed s.X) (Q:=Q)
    (early_zero d) hp ((by decide : 512 ≤ 65536).trans hk) (levels_budget reg) hq hcov (error_cost d reg hm hP)
    (bottom_rows ha hu hk hp s.source) (long_shifts ha hu d hp reg hf)

/-- A count at long length, uniform in the size of the starting set. -/
theorem long_profile (ha : A.Nonempty) (hu : FewClosed A (K A.card) (K A.card))
    (hk : 65536 ≤ K A.card) : E A (2^21*K A.card) ≤ 1121174*K A.card := by
  obtain ⟨x,hx⟩ := ha
  let B := A.image (· - x)
  have h0 : 0 ∈ B := mem_image.mpr ⟨x,hx,sub_self _⟩
  have hB : B.card = A.card := card_image_of_injective _ sub_left_injective
  have hu' : FewClosed B (K B.card) (K B.card) := by rw [hB]; exact hu.translate x
  have hk' : 65536 ≤ K B.card := by rw [hB]; exact hk
  rw [← shift_E A x,← hB]
  rcases lt_or_ge B.card explicitSize with h|h
  · exact short_table h0 hu' hk' h
  · exact long_table h0 hu' hk' h

end
end Green27.Constant.Color
