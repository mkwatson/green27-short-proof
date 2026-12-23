module

public import SpotProgram.Constant.Cheap

@[expose] public section

/-!
# Applying the path bound to the prepared table

For the signed differences we pad the centers with points of the original
set up to the chosen size parameter. The residual rows use a vertex
set of size comparable to the number of inputs.
-/

namespace Green27.Constant.Color
open Finset Real Tableaux Atlas
open scoped Pointwise Classical
noncomputable section
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A P X Q : Finset G}
  {t b J j N v : ℕ} {d : First A v}

theorem length_bound (hj : 1 ≤ j) (ht : 2^j ≤ t) (hN : N ≤ (2^j)^b*t) :
    2*(2^(rounds b j+1)*N) ≤ errorLength b t := by
  rw [errorLength,lengthExponent,pow_succ]
  exact (load_le hj hN).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _))

theorem zero_E (N : ℕ) : E ({0} : Finset G) N = 0 := by
  change E (0 : Finset G) N = 0
  simp [E]

theorem all_labels (d : First A v) (ha : 0 ∈ A) :
    points (Subtype.val : d.p.S → G) ⊆ A :=
  points_sub ha (fun i => d.p.sub i.property)

theorem shift_cost (ha : 0 ∈ A) (hs : Shorter A (K v) t)
    (hj : 10 ≤ j) (ht : 2^j ≤ t) (hp : early d ⊆ P) (hN : N ≤ (2^j)^b*t) :
    E (shifts d t j) N ≤ coefficient b * psi j * E A t +
      E P (errorLength b t) + log 2 := by
  have hq : 128 ≤ 2^j := le_trans (by decide : 128 ≤ 2^10)
    (Nat.pow_le_pow_right (by decide) hj)
  have hka : K v ≤ A.card := Nat.ceil_le.mpr
    (sqrt_le_iff.mpr ⟨by positivity,by exact_mod_cast d.p.enough⟩)
  have hsub := insert_subset ha d.p.sub
  obtain ⟨B,hb,hB,hc⟩ := exists_subsuperset_card_eq hsub
    (le_min d.p.fits (card_le_card hsub)) (min_le_right _ _)
  have h0 : 0 ∈ B := hb (mem_insert_self _ _)
  have hn : t ≤ B.card := by rw [hc]; exact hs.2.1.trans (le_min (K_le_self _) hka)
  obtain ⟨hsub',hsup⟩ := shift_supply d hb hn
    (show B.card ≤ (K v)^2 by rw [hc]; exact (min_le_left _ _).trans (card_le_K_sq _)) hq ht
  have hsize := (demand_slots hn hs.1 hq).1
  have hslots : B.card ≤ slots t (2^j)*demand B.card t (2^j) := by omega
  obtain ⟨R,hR,hr,he⟩ := estimate hsup (early_neg d) (early_zero d) h0
    hB hsub' (signed_zero _) (demand_pos _ _ _) hslots hs hq ht hN
  have h0 : R = {0} := by
    rw [← insert_erase hR,card_eq_zero.mp (show (R.erase 0).card = 0 by omega)]
    simp
  have htags : tags (rounds b j) ({0} : Finset G) = {0} := by
    ext x
    simp [tags]
  rw [h0,htags,zero_E,add_zero] at he
  refine he.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact mono_E (hp (early_zero d)) hp (by have := length_bound (by omega : 1 ≤ j) ht hN; omega)


theorem remainder_cost (ha : 0 ∈ A) (hs : Shorter A (K v) t)
    (hj : 10 ≤ J) (ht : 2^J ≤ t) (hp : early d ⊆ P)
    (hX : StageSource d t J X) (hN : N ≤ (2^J)^b*t) (hshort : N ≤ 2*t) :
    E (signed X) N ≤ coefficient b * psi J * E A t +
      E P (errorLength b t) + auxCost b J * t + 40*t*log ((K v:ℝ)/t) + log 2 := by
  have hq : 128 ≤ 2^J := le_trans (by decide : 128 ≤ 2^10)
    (Nat.pow_le_pow_right (by decide) hj)
  obtain ⟨R,hr,rfl,h⟩ := hX.rows
  rcases d.sizes with h0|⟨hm,hM⟩
  · rw [h0] at hr
    rw [show R = ∅ from Subset.antisymm hr (empty_subset _),image_empty,show signed (∅:Finset G) = {0} by simp [signed],zero_E]
    have h1 := cost_pos b
    have h2 : 0 ≤ psi J := by unfold psi; positivity
    have h3 : 0 ≤ E A t := log_natCast_nonneg _
    have h4 : 0 ≤ E P (errorLength b t) := log_natCast_nonneg _
    have h5 := aux_nonneg b J
    have h6 := log_nonneg ((one_le_div (Nat.cast_pos.mpr (show 0 < t from hs.1) :
      0 < (t:ℝ))).mpr (Nat.cast_le.mpr hs.2.1))
    positivity
  have ht' : t ≤ d.I.card := hs.2.1.trans hm
  have hM' : 10*Fintype.card d.p.S ≤ 11*d.I.card := by simpa using hM
  have hn : d.I.card ≤ (K v)^2 :=
    (card_le_univ _).trans (by
      rw [Fintype.card_coe]
      exact ((card_le_card (subset_insert 0 d.p.S)).trans d.p.fits).trans (card_le_K_sq _))
  let _ : Nonempty d.p.S := ⟨d.p.f 0⟩
  have hsup := remainder_supply Subtype.val_injective d.table (early_neg d) (early_zero d)
    ht' hn hq ht hM' hs.2.1 hr h
  obtain ⟨hd,hc⟩ := vertices (x:=Subtype.val) Subtype.val_injective ht' hq ht
  have hn2 : -(2 • early d : Finset G) = 2 • early d := by rw [← neg_nsmul,early_neg]
  obtain ⟨S,hS,hsz,he⟩ := estimate (hsup.offers hd) hn2 (zero_mem_nsmul (early_zero d))
    (zero_points _) (all_labels d ha) (images_sub _ R) (signed_zero _) (Nat.succ_pos _)
    hc hs hq ht hN
  have hu := aux_bound hS hs.1 hs.2.1 hshort hsz
  rw [add_assoc (_ + E P (errorLength b t)) (auxCost b J * t)]
  refine he.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) hu) le_rfl)
  change E (2 • early d) (2^(rounds b J+1)*N) ≤ E P (errorLength b t)
  unfold E
  rw [← mul_nsmul]
  exact mono_E (hp (early_zero d)) hp (length_bound (by omega) ht hN)


theorem log_decompose {s : Finset ℕ} {F : ℕ → Finset G} {m : ℕ} {n : ℕ → ℕ}
    (h : A ⊆ Q + P + m • X + ∑ j ∈ s, n j • F j) (t : ℕ) :
    E A t ≤ E Q t + E P t + E X (m*t) + ∑ j ∈ s, E (F j) (n j*t) := by
  have he := log_mono (nsmul_subset_nsmul_left (n:=t) h)
  simp only [nsmul_add,smul_sum,← mul_nsmul] at he
  refine he.trans ((log_add _ _).trans (add_le_add ?_ (log_sum _ _)))
  exact (log_add _ _).trans (add_le_add (log_add _ _) le_rfl)

theorem total_shifts {s : Finset ℕ} {n : ℕ → ℕ} (ha : 0 ∈ A)
    (hs : Shorter A (K v) t) (hj : ∀ j ∈ s, 10 ≤ j)
    (ht : ∀ j ∈ s, 2^j ≤ t) (hp : early d ⊆ P) (hn : ∀ j ∈ s, n j ≤ (2^j)^b)
    (hw : coefficient b * ∑ j ∈ s, psi j ≤ 1/16) :
    (∑ j ∈ s, E (shifts d t j) (n j*t)) ≤
      1/16 * E A t + s.card * (E P (errorLength b t) + log 2) := by
  have h := sum_le_sum (s:=s) (fun j hj' =>
    shift_cost ha hs (hj j hj') (ht j hj') hp (Nat.mul_le_mul_right _ (hn j hj')))
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at h
  have h' := mul_le_mul_of_nonneg_right hw (show 0 ≤ E A t from log_natCast_nonneg _)
  linarith only [h,h']

def growthConstant (b J : ℕ) (C : ℝ) : ℝ := 8/7 * (10 + log (C+1) + auxCost b J)

lemma growth_pos (b J : ℕ) {C : ℝ} (hc : 1 ≤ C) : 1 ≤ growthConstant b J C := by
  unfold growthConstant
  linarith [aux_nonneg b J,log_nonneg (by linarith : 1 ≤ C+1)]

/-- This arithmetic step records all costs, including the one application of
the row estimate at the bottom level and every one of the estimates for shifts. -/
theorem absorb {a q p v x f W B C y r t : ℝ}
    (ht : 0 ≤ t) (hy : 0 ≤ y) (hr : r+1 ≤ 4*t) (hp : p ≤ v) (hv : 0 ≤ v)
    (hm : (r+1)*v ≤ t) (h : a ≤ q+p+x+f)
    (hq : q ≤ t*(1+log (C+1)+2*y)) (hw : W ≤ 1/16*a)
    (hx : x ≤ W+v+B*t+40*t*y+log 2) (hf : f ≤ 1/16*a+r*(v+log 2)) (hr' : 0 ≤ r) :
    a ≤ 8/7*(10 + log (C+1) + B)*t+48*t*y := by
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have he := mul_le_mul_of_nonneg_left h2 (show 0 ≤ r+1 by linarith)
  have hh := mul_nonneg hr' hv
  have hu := mul_nonneg ht hy
  linarith only [ht,h,hm,hq,hw,hx,hf,hp,he,hr,hh,hu]


theorem scale_cost {C : ℝ} {m : ℕ} {n : ℕ → ℕ} (ha : 0 ∈ A)
    (hs : Shorter A (K v) t) (reg : Window v t J)
    (hj : 10 ≤ J) (hp : early d ⊆ P) (hx : StageSource d t J X)
    (hc : 1 ≤ C) (hq : (Q.card:ℝ) ≤ C*t*((K v:ℝ)/t)^2)
    (h : A ⊆ Q + P + m • signed X +
      ∑ j ∈ Ico J (top v), n j • shifts d t j)
    (hn : ∀ j ∈ Ico J (top v), n j ≤ (2^j)^b)
    (hm : m ≤ (2^J)^b) (hm2 : m ≤ 2)
    (hw : ∀ s : Finset ℕ, (∀ j ∈ s, J ≤ j) → coefficient b * ∑ j ∈ s, psi j ≤ 1/16)
    (hv : (((Ico J (top v)).card:ℝ)+1)*E P (errorLength b t) ≤ t) :
    E A t ≤ growthConstant b J C * t + 48*t*log ((K v:ℝ)/t) := by
  let s := Ico J (top v)
  have hl : ∀ j ∈ s, J ≤ j := fun _ h' => (mem_Ico.mp h').1
  have ht : ∀ j ∈ s, 2^j ≤ t := fun _ h' =>
    (reg.scale (mem_Ico.mp h').2).1
  have hJ := ht J (mem_Ico.mpr ⟨le_rfl,reg.j_lt⟩)
  have hf := total_shifts ha hs (fun j h' => hj.trans (hl j h')) ht hp hn (hw s hl)
  have hw' : coefficient b * psi J ≤ 1/16 :=
    by simpa using hw {J} (by simp)
  have hh : 1 ≤ (K v:ℝ)/t :=
    (one_le_div (Nat.cast_pos.mpr (show 0 < t from hs.1))).mpr (Nat.cast_le.mpr hs.2.1)
  have hv' : E P t ≤ E P (errorLength b t) :=
    mono_E (hp (early_zero d)) (Subset.refl _) (Nat.le_self_pow (by unfold lengthExponent; omega) _)
  have hr : (s.card:ℝ)+1 ≤ 4*t := by
    have hcount : (s.card:ℝ) ≤ top v := by
      exact_mod_cast (show s.card ≤ top v by simp [s])
    have ht' := (le_self_pow₀ reg.one (by decide : (126:ℕ) ≠ 0)).trans reg.t_lower
    linarith only [hcount,ht',reg.one,reg.levels]
  have hx' := remainder_cost ha hs hj hJ hp hx (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_right _ hm2)
  exact absorb (Nat.cast_nonneg _) (log_nonneg hh) hr hv'
    (log_natCast_nonneg _) hv (log_decompose h t)
    (representatives_exact Q hs.1 hc hh hq)
    (mul_le_mul_of_nonneg_right hw' (show 0 ≤ E A t from log_natCast_nonneg _))
    hx' hf (Nat.cast_nonneg _)

end
end Green27.Constant.Color
