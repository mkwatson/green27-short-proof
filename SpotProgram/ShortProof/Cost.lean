module

public import SpotProgram.ShortProof.Compression
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

/-! Summable endpoint cost at one resolution. -/

namespace Green27.ShortProof

open Finset Real
open scoped Pointwise

noncomputable section

/-- The maximizing length may be longer than the cover scale t. -/
structure Peak {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (k t u : ℕ) : Prop where
  pos : 1 ≤ t
  short : t ≤ k
  clip : u = t ∨ t = k
  long : u ≤ 2^360*t
  bound : ∀ s, 1 ≤ s → s ≤ t → E A s ≤ E A u * √((s : ℝ) / t)

def psi (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ 2 * ((√2)⁻¹) ^ j

end
end Green27.ShortProof

namespace Green27.ShortProof.Color
open Finset Real Tableaux
open scoped Pointwise Classical
noncomputable section

def rounds (j : ℕ) := 1302*j
def coefficient : ℝ := 18*1304^2

variable {j N t k q u : ℕ}

theorem rounds_enough (hj : 1 ≤ j) (hN : N ≤ (2^j)^1300*t) :
    2*N ≤ 2^(rounds j)*slots t (2^j) := by
  have hs : t ≤ 2^j * slots t (2^j) :=
    (show t ≤ 64*t by omega).trans (Nat.lt_mul_div_succ _ (by positivity : 0 < 2^j)).le
  calc
    _ ≤ 2^j*((2^j)^1300*(2^j * slots t (2^j))) :=
      Nat.mul_le_mul (by simpa using Nat.pow_le_pow_right (n:=2) (by decide) hj)
        (hN.trans (Nat.mul_le_mul_left _ hs))
    _ = _ := by
      rw [rounds,mul_comm 1302,pow_mul,show 1302=1300+2 by decide,pow_add (2^j:ℕ) 1300]
      ring

theorem slots_ratio (hq : 0 < q) (ht : q ≤ t) :
    √((slots t q:ℝ)/t) ≤ 9/√(q:ℝ) := by
  have htp : 0 < (t:ℝ) := Nat.cast_pos.mpr (hq.trans_le ht)
  have hqp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hle : slots t q*q ≤ 81*t := by
    unfold slots
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (64*t) q
    omega
  have hreal : (slots t q:ℝ)*q ≤ 9^2*(t:ℝ) := by
    norm_num
    exact_mod_cast hle
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt hqp.le]
  exact (div_le_div_iff₀ htp hqp).mpr hreal

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B X P : Finset G} {d m : ℕ}

theorem mono_E (ha : 0 ∈ A) (hB : B ⊆ A) (h : N ≤ t) : E B N ≤ E A t :=
  log_mono (nsmul_subset_nsmul hB ha h)

theorem endpoint_cost (hs : Peak A k t u) (hB : B ⊆ A)
    (hj : 128 ≤ 2^j) (ht : 2^j ≤ t) :
    (((rounds j:ℝ)+1)*((rounds j:ℝ)+2)+2)*E B (slots t (2^j)) ≤
      coefficient * psi j * E A u := by
  let s := slots t (2^j)
  have h1 : E B s ≤ E A s := log_mono (nsmul_subset_nsmul_left hB)
  have h2 := h1.trans (hs.bound _ (slots_pos t (2^j)) (slots_le hj hs.pos))
  have he : 0 ≤ E A u := log_natCast_nonneg _
  have hh := h2.trans (mul_le_mul_of_nonneg_left (slots_ratio (by positivity) ht) he)
  have h3 : ((rounds j:ℝ)+1)*((rounds j:ℝ)+2)+2 ≤ 2*(1304*((j:ℝ)+1))^2 := by
    unfold rounds
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) j]
  apply (mul_le_mul h3 hh (log_natCast_nonneg _) (by positivity)).trans
  have hroot : √(((2 ^ j : ℕ) : ℝ)) = (√2) ^ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]
  unfold coefficient psi
  rw [hroot, div_eq_mul_inv, ← inv_pow]
  exact le_of_eq (by ring)

theorem estimate (h : Offers B X P d m) (he : -P = P) (hp : 0 ∈ P)
    (hb : 0 ∈ B) (hB : B ⊆ A) (hx : X ⊆ B-B) (hz : 0 ∈ X)
    (hd : d ≤ B.card) (hc : B.card ≤ slots t (2^j)*d)
    (hs : Peak A k t u) (hj : 128 ≤ 2^j) (ht : 2^j ≤ t)
    (hN : N ≤ (2^j)^1300*t) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ rounds j*m ∧
      E X N ≤ coefficient * psi j * E A u + E P (rounds j*N) +
        E R (5*(rounds j*N)) + log 2 := by
  have hj' : 1 ≤ j := by by_contra! h'; rw [show j=0 by omega] at hj; norm_num at hj
  have hr := rounds_enough hj' hN
  obtain ⟨R,hR,_,hcR,hh⟩ := h.serial (l:=rounds j) he hp hb hd hc hx hz
    (slots_pos _ _) hr (by omega)
  refine ⟨R,hR,hcR,?_⟩
  linarith only [hh,endpoint_cost hs hB hj ht]

set_option exponentiation.threshold 400 in
/-- The same count pays for centers and marks. At the longest lengths
the small side of the binomial is the alphabet. -/
theorem alphabet (hs : Peak A k t u) (R : Finset G)
    (hr : R.card*t ≤ 2^150*k^2) (hn : N ≤ 2^24*u) :
    E R N ≤ 2^160 * t * (1+log ((k:ℝ)/t)) := by
  have ht : 0 < t := hs.pos
  let a := 2^150*t
  let b := 2^384*k^2/t
  have ht2 : t*t ≤ k^2 := by rw [sq]; exact Nat.mul_le_mul hs.short hs.short
  have hR : R.card ≤ b := (Nat.le_div_iff_mul_le ht).mpr
    (hr.trans (Nat.mul_le_mul_right _ (by decide)))
  have hN : N ≤ b := by
    apply (Nat.le_div_iff_mul_le ht).mpr
    have hu := hs.long
    calc
      _ ≤ 2^24*(2^360*t)*t := Nat.mul_le_mul_right _ (hn.trans (Nat.mul_le_mul_left _ hu))
      _ = 2^384*(t*t) := by rw [← mul_assoc,← pow_add,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ ht2
  have pad {r s : ℕ} (h : r ≤ b) (h' : s ≤ a) : (r+s).choose s ≤ (b+a).choose a := by
    apply (Nat.choose_le_choose s (Nat.add_le_add_right h s)).trans
    rw [← Nat.choose_symm_add,← Nat.choose_symm_add]
    exact Nat.choose_le_choose _ (Nat.add_le_add_left h' _)
  have hbin : (N • R).card ≤ (b+a).choose a := by
    apply (card_nsmul_le_choose _ _).trans
    rcases hs.clip with h|h
    · rw [h] at hn
      exact pad hR (hn.trans (Nat.mul_le_mul_right _ (by decide)))
    · rw [← Nat.choose_symm_add,add_comm R.card]
      apply pad hN
      apply Nat.le_of_mul_le_mul_right _ ht
      rw [← h,sq,← mul_assoc] at hr
      exact hr
  have hp : (0:ℝ) < t := Nat.cast_pos.mpr ht
  have hc : (b:ℝ) ≤ 2^234*(a:ℝ)*((k:ℝ)/t)^2 := by
    have hh : (b:ℝ)*t ≤ 2^384*(k:ℝ)^2 := by exact_mod_cast Nat.div_mul_le_self (2^384*k^2) t
    refine ((le_div_iff₀ hp).mpr hh).trans ?_
    unfold a
    push_cast
    exact le_of_eq (by field_simp; ring)
  have hrat : 1 ≤ (k:ℝ)/t := (one_le_div hp).mpr (Nat.cast_le.mpr hs.short)
  apply (binomial_cost (by unfold a; positivity : 0 < a) (by norm_num) hrat hc hbin).trans
  have hlog : log ((2:ℝ)^234+1) ≤ 235 := by
    have h := log_le_log (by positivity : 0 < (2:ℝ)^234+1)
      (by norm_num : (2:ℝ)^234+1 ≤ 2^235)
    rw [log_pow] at h
    push_cast at h
    linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  unfold a
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by linarith [log_nonneg hrat])
  nlinarith only [mul_le_mul_of_nonneg_right hlog hp.le,hp]

end
end Green27.ShortProof.Color

namespace Green27.ShortProof.Color
open Finset Real Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

section
def height : ℕ := 128

def finalDegree : ℕ := Radius.exponent height

def lengthExponent (b : ℕ) : ℕ := b + 1

def errorLength (b t : ℕ) : ℕ := t^(lengthExponent b)

def threshold (b : ℕ) : ℝ :=
  1000000 + (lengthExponent b : ℝ) + (Radius.bits height : ℝ)

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {n : ℕ}

def offsets (d : First A n) (P : Finset G) : Finset G :=
  Radius.volume height (top n) • (early d + signed P)

theorem offset_base (d : First A n) (P : Finset G) : early d ⊆ offsets d P := by
  have hzero : 0 ∈ early d + signed P := by
    simpa using add_mem_add (early_zero d) (signed_zero P)
  have hvolume : 1 ≤ Radius.volume height (top n) :=
    one_le_pow₀ (by decide : 1 ≤ (2 : ℕ))
  calc
    early d ⊆ early d + signed P := by
      intro x hx
      simpa using add_mem_add hx (signed_zero P)
    _ = 1 • (early d + signed P) := (one_nsmul _).symm
    _ ⊆ offsets d P := nsmul_subset_nsmul (Subset.refl _) hzero hvolume

theorem error_cost {J t b : ℕ} {P : Finset G} (d : First A n) (reg : Window n t J)
    (hm : threshold b ≤ gauge n) (hP : (P.card : ℝ) ≤ gauge n ^ 110) :
    (((Ico J (top n)).card : ℝ) + 1) * E (offsets d P) (errorLength b t) ≤ t := by
  let x := gauge n
  let D : ℝ := degreeCut n
  let Q := signed (d.p.P ∪ P)
  have hx : 1000000 ≤ x := by
    have hb : 0 ≤ (lengthExponent b : ℝ) := Nat.cast_nonneg _
    have hh : 0 ≤ (Radius.bits height : ℝ) := Nat.cast_nonneg _
    unfold threshold at hm
    linarith only [hm, hb, hh]
  have hx0 : 0 ≤ x := zero_le_one.trans reg.one

  -- The initial marks are limited by the minimum cover's budget.
  have hD : x^138 ≤ D := Nat.le_ceil _
  have hD0 : 0 < D := (pow_pos (zero_lt_one.trans_le reg.one) 138).trans_le hD
  have hbudget : D * (d.p.P.card : ℝ) ≤ D + 4096*n := by
    dsimp [D]
    exact_mod_cast d.p.budget
  have hmul : 4096 * (n : ℝ) ≤ D * (4096 * x^118) := by
    calc
      4096 * (n : ℝ) = x^138 * (4096 * x^118) := by
        rw [← gauge_pow reg.positive]
        change 4096 * x^256 = _
        ring
      _ ≤ D * (4096 * x^118) := mul_le_mul_of_nonneg_right hD (by positivity)
  have hp : (d.p.P.card : ℝ) ≤ 1 + 4096*x^118 := by
    apply (mul_le_mul_iff_right₀ hD0).mp
    nlinarith only [hbudget, hmul]
  have hcard : Q.card ≤ 1 + 2*(d.p.P.card + P.card) := by
    have hsign := signed_card (d.p.P ∪ P)
    have hzero : 0 ∈ Q := signed_zero _
    have hQ := card_erase_add_one hzero
    have hUnion := card_union_le d.p.P P
    change (Q.erase 0).card ≤ 2 * (d.p.P ∪ P).card at hsign
    omega
  have hcardR : (Q.card : ℝ) ≤ 1 + 2*((d.p.P.card : ℝ) + P.card) := by exact_mod_cast hcard
  have hpowers : x^110 ≤ x^118 := pow_le_pow_right₀ reg.one (by decide)
  have hpow1 : 1 ≤ x^118 := one_le_pow₀ reg.one
  have hsq : x ≤ x^2 := le_self_pow₀ reg.one (by decide : 2 ≠ 0)
  have hQ : (Q.card : ℝ) ≤ x^120 := by
    have hp' : (P.card : ℝ) ≤ x^118 := hP.trans hpowers
    calc
      (Q.card : ℝ) ≤ 8197 * x^118 := by linarith only [hcardR, hp, hp', hpow1]
      _ ≤ x^2 * x^118 :=
        mul_le_mul_of_nonneg_right (by linarith only [hx, hsq]) (pow_nonneg hx0 _)
      _ = x^120 := (pow_add x 2 118).symm

  -- All offsets are bounded-length sums from the one set of signed marks.
  have hPbase : d.p.P ⊆ Q := fun _ ha => mem_signed (mem_union_left _ ha)
  have hPneg : -d.p.P ⊆ Q := by
    intro z hz
    have hneg := neg_mem_neg (hPbase (mem_neg'.mp hz))
    simpa only [neg_neg, show -Q = Q from symm _] using hneg
  have hPsign : signed P ⊆ Q := by
    intro z hz
    change z ∈ signed (d.p.P ∪ P)
    simp only [signed, mem_insert, mem_union, mem_neg'] at hz ⊢
    exact hz.imp_right (Or.imp Or.inr Or.inr)
  have hdiff : d.p.P-d.p.P ⊆ 2 • Q := by
    rw [sub_eq_add_neg, two_nsmul]
    exact add_subset_add hPbase hPneg
  have hearly : early d ⊆ (16*d.p.r) • Q := by
    calc
      early d = (8*d.p.r) • (d.p.P-d.p.P) := by rw [early, Net.errors_eq, ← mul_nsmul, mul_comm]
      _ ⊆ (8*d.p.r) • (2 • Q) := nsmul_subset_nsmul_left hdiff
      _ = (16*d.p.r) • Q := by
        rw [← mul_nsmul, show 2*(8*d.p.r) = 16*d.p.r by ring]
  have hsum : early d + signed P ⊆ (16*d.p.r+1) • Q := by
    rw [add_nsmul, one_nsmul]
    exact add_subset_add hearly hPsign
  let L := errorLength b t * Radius.volume height (top n) * (16*d.p.r+1)
  have hsub : errorLength b t • offsets d P ⊆ L • Q := by
    calc
      _ ⊆ errorLength b t • (Radius.volume height (top n) • ((16*d.p.r+1) • Q)) :=
        nsmul_subset_nsmul_left (nsmul_subset_nsmul_left hsum)
      _ = L • Q := by
        rw [← mul_nsmul, ← mul_nsmul]
        unfold L
        simp only [mul_comm]
  have hlog : E (offsets d P) (errorLength b t) ≤ E Q L := log_mono hsub
  have hI : ((Ico J (top n)).card : ℝ) + 1 ≤ (top n : ℝ) + 1 := by
    have hh : (Ico J (top n)).card ≤ top n := by rw [Nat.card_Ico]; exact Nat.sub_le _ _
    have hh' : ((Ico J (top n)).card : ℝ) ≤ top n := by exact_mod_cast hh
    linarith only [hh']
  calc
    _ ≤ ((top n : ℝ) + 1) * ((Q.card : ℝ) * log ((Q.card + L + 1 : ℕ) : ℝ)) :=
      mul_le_mul hI (hlog.trans (mark_count Q L)) (log_natCast_nonneg _) (by positivity)
    _ ≤ t := small_cost reg hm d.p.r_pos d.p.depth hQ

end

section
/-! Use the full set for shifts and just the labeled centers for the residual rows. -/
set_option exponentiation.threshold 4100
universe u
variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A P X Q : Finset G}
  {t U j N v : ℕ} {d : First A v}

theorem length_bound (ht : 2^j ≤ t) (hN : N ≤ (2^j)^1300*t) :
    2*(rounds j*N) ≤ errorLength 3904 t := by
  have h : 2*rounds j ≤ (2^j)^2604 := by
    rw [← pow_mul,rounds,show j*2604 = 2*(1302*j) by ring]
    exact Nat.lt_two_pow_self.le
  rw [← mul_assoc]
  apply (Nat.mul_le_mul h hN).trans
  rw [← mul_assoc,← pow_add]
  exact Nat.mul_le_mul_right t (Nat.pow_le_pow_left ht _) |>.trans_eq (pow_succ _ 3904).symm

theorem zero_E (N : ℕ) : E ({0} : Finset G) N = 0 := by
  change E (0 : Finset G) N = 0
  simp [E]

theorem all_labels (d : First A v) (ha : 0 ∈ A) :
    points (Subtype.val : d.p.S → G) ⊆ A :=
  points_sub ha (fun i => d.p.sub i.property)

theorem shift_cost (ha : 0 ∈ A) (hs : Peak A (K v) t U)
    (hj : 10 ≤ j) (ht : 2^j ≤ t) (hp : early d ⊆ P) (hN : N ≤ (2^j)^1300*t) :
    E (shifts d t j) N ≤ coefficient * psi j * E A U +
      E P (errorLength 3904 t) + log 2 := by
  have hq : 128 ≤ 2^j := le_trans (by decide : 128 ≤ 2^10)
    (Nat.pow_le_pow_right (by decide) hj)
  have hn : t ≤ A.card := hs.short.trans ((K_le_self _).trans_eq d.p.size)
  obtain ⟨hsub',hsup⟩ := shift_supply d (insert_subset ha d.p.sub) hn
    (d.p.size.symm.le.trans (card_le_K_sq _)) hq ht
  obtain ⟨hsize,hsize'⟩ := demand_slots hn hs.pos hq
  have hmin := (Nat.mul_le_mul_right _ (slots_ge ht (by omega))).trans hsize'
  have hslots : A.card ≤ slots t (2^j)*demand A.card t (2^j) := by omega
  obtain ⟨R,hR,hr,he⟩ := estimate hsup (early_neg d) (early_zero d) ha
    (Subset.refl A) hsub' (signed_zero _) (by omega) hslots hs hq ht hN
  have h0 : R = {0} := by
    rw [← insert_erase hR,card_eq_zero.mp (show (R.erase 0).card = 0 by omega)]
    simp
  rw [h0,zero_E,add_zero] at he
  refine he.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  exact mono_E (hp (early_zero d)) hp (by have := length_bound ht hN; omega)

private lemma scale_power {a b : ℕ} (h : a ≤ 112*b) : (2:ℕ)^a ≤ (2^112)^b :=
  (Nat.pow_le_pow_right (by decide) h).trans_eq (pow_mul _ _ _)

theorem remainder_cost (ha : 0 ∈ A) (hs : Peak A (K v) t U)
    (ht : 2^112 ≤ t) (hp : early d ⊆ P) (hX : StageSource d t 112 X) :
    E (signed X) (2*U) ≤ coefficient * psi 112 * E A U +
      E P (errorLength 3904 t) + 2^160 * t * (1+log ((K v:ℝ)/t)) + log 2 := by
  have hq : 128 ≤ (2:ℕ)^112 := by decide
  have hN : 2*U ≤ (2^112)^1300*t := by
    have := hs.long
    have hw : 2^361 ≤ (2^112:ℕ)^1300 := by
      exact scale_power (by decide)
    exact le_trans (by omega : 2*U ≤ 2^361*t) (Nat.mul_le_mul_right _ hw)
  obtain ⟨R,hr,rfl,h⟩ := hX.rows
  rcases d.sizes with h0|⟨hm,hM⟩
  · rw [h0] at hr
    rw [show R = ∅ from Subset.antisymm hr (empty_subset _),image_empty,show signed (∅:Finset G) = {0} by simp [signed],zero_E]
    have h1 := show 0 < coefficient by unfold coefficient; positivity
    have h2 : 0 ≤ psi 112 := by unfold psi; positivity
    have h3 : 0 ≤ E A U := log_natCast_nonneg _
    have h4 : 0 ≤ E P (errorLength 3904 t) := log_natCast_nonneg _
    have h6 := log_nonneg ((one_le_div (Nat.cast_pos.mpr (show 0 < t from hs.pos) :
      0 < (t:ℝ))).mpr (Nat.cast_le.mpr hs.short))
    positivity
  have ht' : t ≤ d.I.card := hs.short.trans hm
  have hM' : Fintype.card d.p.S ≤ 3*d.I.card := by simpa using hM
  have hn : d.I.card ≤ (K v)^2 :=
    (card_le_univ _).trans (by
      rw [Fintype.card_coe]
      exact ((card_le_card d.p.sub).trans_eq d.p.size.symm).trans (card_le_K_sq _))
  let _ : Nonempty d.p.S := ⟨d.p.f 0⟩
  have hsup := remainder_supply Subtype.val_injective d.table (early_neg d) (early_zero d)
    ht' hn hq ht hM' hs.short hr h
  obtain ⟨hd,hc⟩ := vertices (x:=Subtype.val) Subtype.val_injective ht' hq ht hM'
  have hn2 : -(2 • early d : Finset G) = 2 • early d := by rw [← neg_nsmul,early_neg]
  obtain ⟨S,hS,hsz,he⟩ := estimate hsup hn2 (zero_mem_nsmul (early_zero d))
    (zero_points _) (all_labels d ha) (images_sub _ R) (signed_zero _) hd hc hs hq ht hN
  have hsize : S.card*t ≤ 2^150*K v^2 := by
    have hsmall := hs.short.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) (K v))
    have hb := Nat.div_mul_le_self (2^112*K v^2) t
    have hmul := Nat.mul_le_mul_right t hsz
    rw [cap,mul_assoc,mul_assoc,mul_assoc,Nat.succ_mul (2^112*K v^2 / t),rounds] at hmul
    rw [← card_erase_add_one hS,Nat.succ_mul]
    omega
  have hu := alphabet hs S hsize (by unfold rounds; omega : 5*(rounds 112*(2*U)) ≤ 2^24*U)
  refine he.trans (add_le_add (add_le_add (add_le_add le_rfl ?_) hu) le_rfl)
  unfold E
  rw [← mul_nsmul]
  exact mono_E (hp (early_zero d)) hp (length_bound ht hN)

theorem log_decompose {s : Finset ℕ} {F : ℕ → Finset G} {m : ℕ} {n : ℕ → ℕ}
    (h : A ⊆ Q + P + m • X + ∑ j ∈ s, n j • F j) (t : ℕ) :
    E A t ≤ E Q t + E P t + E X (m*t) + ∑ j ∈ s, E (F j) (n j*t) := by
  have he := log_mono (nsmul_subset_nsmul_left (n:=t) h)
  simp only [nsmul_add,smul_sum,← mul_nsmul] at he
  refine he.trans ((log_add _ _).trans (add_le_add ?_ (log_sum _ _)))
  exact (log_add _ _).trans (add_le_add (log_add _ _) le_rfl)

theorem scale_cost {n : ℕ → ℕ} (ha : 0 ∈ A)
    (hs : Peak A (K v) t U) (reg : Window v t 112)
    (hp : early d ⊆ P) (hx : StageSource d t 112 X)
    (hq : (Q.card:ℝ) ≤ 3*t*((K v:ℝ)/t)^2)
    (h : A ⊆ Q + P + 2 • signed X +
      ∑ j ∈ Ico 112 (top v), n j • shifts d t j)
    (hn : ∀ j ∈ Ico 112 (top v), n j ≤ (2^j)^finalDegree)
    (hw : ∀ s : Finset ℕ, (∀ j ∈ s, 112 ≤ j) → coefficient * ∑ j ∈ s, psi j ≤ 1/4)
    (hv : (((Ico 112 (top v)).card:ℝ)+1)*E P (errorLength 3904 t) ≤ t) :
    E A U ≤ 2^163 * t * (1+log ((K v:ℝ)/t)) := by
  let s := Ico 112 (top v)
  have hl : ∀ j ∈ s, 112 ≤ j := fun _ h' => (mem_Ico.mp h').1
  have ht : ∀ j ∈ s, 2^j ≤ t := fun _ h' => (reg.scale (mem_Ico.mp h').2).1
  have hJ := ht 112 (mem_Ico.mpr ⟨le_rfl,reg.j_lt⟩)
  have hcost (j) (hj : j ∈ s) : n j*U ≤ (2^j)^1300*t := by
    have hu : U ≤ (2^j)^12*t := by
      rw [← pow_mul]
      exact hs.long.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (by have := hl _ hj; omega)))
    apply (Nat.mul_le_mul (hn _ hj) hu).trans
    rw [← mul_assoc,← pow_add]
    exact le_rfl
  have hsum := sum_le_sum (s:=s) (fun j hj =>
    shift_cost ha hs (by have := hl _ hj; omega) (ht _ hj) hp (hcost _ hj))
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul] at hsum
  have ha0 : 0 ≤ E A U := log_natCast_nonneg _
  have hf := mul_le_mul_of_nonneg_right (hw s hl) ha0
  have hw' := mul_le_mul_of_nonneg_right
    (show coefficient * psi 112 ≤ 1/4 by simpa using hw {112} (by simp)) ha0
  have hx' := remainder_cost ha hs hJ hp hx
  have ht0 : 0 < (t:ℝ) := Nat.cast_pos.mpr hs.pos
  have hq' : Q.card*t ≤ 2^150*K v^2 := by
    rw [show 3*(t:ℝ)*((K v:ℝ)/t)^2 = 3*K v^2/t by field_simp] at hq
    exact_mod_cast ((le_div_iff₀ ht0).mp hq).trans
      (mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 2^150) (sq_nonneg _))
  have hQ := alphabet hs Q hq' (show U ≤ 2^24*U by omega)
  have hu : U ≤ errorLength 3904 t := by
    have ht' : 2^360 ≤ t^3904 := by
      apply le_trans _ (Nat.pow_le_pow_left hJ 3904)
      exact scale_power (by decide)
    exact hs.long.trans ((Nat.mul_le_mul_right _ ht').trans_eq (pow_succ _ 3904).symm)
  have hv' := mono_E (hp (early_zero d)) (Subset.refl P) hu
  have hr : (s.card:ℝ)+1 ≤ 4*t := by
    have hcount : (s.card:ℝ) ≤ top v := by exact_mod_cast (show s.card ≤ top v by simp [s])
    have ht' := (le_self_pow₀ reg.one (by decide : (126:ℕ) ≠ 0)).trans reg.t_lower
    linarith only [hcount,ht',reg.one,reg.levels]
  have hm := mul_nonneg (Nat.cast_nonneg (α:=ℝ) s.card) (show 0 ≤ E P (errorLength 3904 t)
    from log_natCast_nonneg _)
  have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (show 0 ≤ (s.card:ℝ)+1 by positivity)
  have hy := mul_nonneg ht0.le (log_nonneg ((one_le_div ht0).mpr (Nat.cast_le.mpr hs.short)))
  change ((s.card:ℝ)+1)*_ ≤ _ at hv
  have ht' := log_decompose h U
  change E A U ≤ _ + ∑ j ∈ s, E (shifts d t j) (n j*U) at ht'
  linarith only [hsum,hf,hw',hx',hQ,ht',hv,hv',hr,hlog,hm,hy,ht0,
    show 0 ≤ E P (errorLength 3904 t) from log_natCast_nonneg _]

end

end
end Green27.ShortProof.Color
