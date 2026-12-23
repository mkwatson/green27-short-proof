module

public import SpotProgram.Constant.Serial
import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Counting long sums with the cover held fixed

The scale in the cover and in the endpoint budget is K. The number of
summands is 2^21 K. The endpoint charge depends only quadratically on the
number of rounds. We count the auxiliary alphabet on the other side of
the binomial coefficient, so the length now enters only logarithmically.
-/
namespace Green27.Constant.Color
open Finset Real Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B P Q X : Finset G}
  {k j r u v N D : ℕ}

/-- Stars and bars with the number of letters as the lower index.
The upper bound r can exceed the actual alphabet size. -/
theorem alphabet_count (Q : Finset G) (hq : Q.card ≤ r)
    (hn : r + N ≤ 2^u*r) :
    E Q N ≤ (r:ℝ)*(1+u*(347/500)) := by
  have hb : (N • Q).card ≤ (r+N).choose r := by
    rw [Nat.choose_symm_add]
    exact (card_nsmul_le_choose Q N).trans (Nat.choose_le_choose _ (Nat.add_le_add_right hq _))
  have htop : ((r+N:ℕ):ℝ) ≤ (2:ℝ)^u*r := by exact_mod_cast hn
  have hbound : ((N • Q).card:ℝ) ≤ ((2:ℝ)^u)^r * exp r := calc
    _ ≤ ((r+N).choose r:ℝ) := by exact_mod_cast hb
    _ ≤ ((r+N:ℕ):ℝ)^r / (r.factorial:ℝ) := Nat.choose_le_pow_div _ _
    _ ≤ ((2:ℝ)^u*r)^r / (r.factorial:ℝ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) htop _) (by positivity)
    _ = ((2:ℝ)^u)^r * ((r:ℝ)^r / (r.factorial:ℝ)) := by rw [mul_pow,mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp (r:ℝ) (Nat.cast_nonneg _) r)
      (by positivity)
  by_cases hz : (N • Q).card = 0
  · rw [E,hz,Nat.cast_zero,log_zero]
    positivity
  have h := log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)) hbound
  rw [log_mul (by positivity) (exp_ne_zero _),log_pow,log_pow,log_exp] at h
  change E Q N ≤ _ at h
  exact h.trans (by
    have hh := mul_le_mul_of_nonneg_left log_two_bound (show (0:ℝ) ≤ r*(u:ℝ) by positivity)
    linarith only [hh])

/-- A shortest representation has no pair of opposite letters, even
when a letter is its own negative. -/
private lemma reduced_sum (Q : Finset G) {y : G} (hy : y ∈ N • Q) :
    ∃ n ≤ N, ∃ f : Fin n → G, (∀ i, f i ∈ Q) ∧ ∑ i, f i = y ∧
      ∀ i j, f i = -f j → i = j := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    obtain ⟨g,hg⟩ := mem_nsmul.mp hy
    let f := fun i => (g i).val
    have he : ∑ i, f i = y := by simpa only [List.sum_ofFn] using hg
    by_cases h : ∀ i j, f i = -f j → i = j
    · exact ⟨N,le_rfl,f,fun i => (g i).property,he,h⟩
    push Not at h
    obtain ⟨i,j,hij,hne⟩ := h
    let I := (univ.erase i).erase j
    have hj : j ∈ univ.erase i := mem_erase.mpr ⟨hne.symm,mem_univ _⟩
    have hc : I.card < N := by
      have h1 := card_erase_add_one hj
      have h2 := card_erase_add_one (mem_univ i)
      rw [card_univ,Fintype.card_fin] at h2
      unfold I
      omega
    have hy' : y ∈ I.card • Q := by
      rw [← he,← sum_erase_add _ f (mem_univ i),← sum_erase_add _ f hj,hij,
        add_assoc,add_neg_cancel,add_zero]
      exact total_mem fun i _ => (g i).property
    obtain ⟨n,hn,g,hg⟩ := ih _ hc hy'
    exact ⟨n,hn.trans hc.le,g,hg⟩

/-- Cancel opposite pairs and record a single sign bit per original
generator. No ordering or assumption about two-torsion is needed. -/
theorem signed_count (Q : Finset G) (hr : Q.card+1 ≤ r) (hn : r+N ≤ 2^u*r) :
    E (signed Q) N ≤ (r:ℝ)*(1+u*(347/500)) + Q.card*log 2 := by
  let B := fun S => insert (0:G) (S ∪ -(Q \ S))
  let C := fun S => N • B S
  have hsub : N • signed Q ⊆ Q.powerset.biUnion C := by
    intro y hy
    obtain ⟨n,hn',f,hf,he,hred⟩ := reduced_sum (signed Q) hy
    let S := Q ∩ univ.image f
    refine mem_biUnion.mpr ⟨S,mem_powerset.mpr inter_subset_left,?_⟩
    rw [← he]
    have hb : 0 ∈ B S := mem_insert_self _ _
    apply nsmul_subset_nsmul (Subset.refl _) hb
      (show (univ : Finset (Fin n)).card ≤ N by simpa using hn') (total_mem ?_)
    intro i _
    have pos (h : f i ∈ Q) : f i ∈ B S :=
      mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨h,mem_image_of_mem f (mem_univ i)⟩))
    rcases mem_insert.mp (hf i) with hz | hu
    · exact hz.symm ▸ hb
    rcases mem_union.mp hu with h | h
    · exact pos h
    obtain ⟨v,hv,heq⟩ := mem_neg.mp h
    by_cases hin : v ∈ S
    · obtain ⟨j,_,hj⟩ := mem_image.mp (mem_inter.mp hin).2
      have hh : i = j := hred i j (by rw [hj,heq])
      subst j
      exact pos (hj.symm ▸ hv)
    · exact mem_insert_of_mem (mem_union_right _ (mem_neg.mpr ⟨v,mem_sdiff.mpr ⟨hv,hin⟩,heq⟩))
  obtain ⟨S,hS,hmax⟩ := Q.powerset.exists_max_image (fun T => (C T).card)
    ⟨∅,mem_powerset.mpr (empty_subset _)⟩
  have hc : (N • signed Q).card ≤ 2^Q.card*(N • B S).card := calc
    _ ≤ ∑ T ∈ Q.powerset, (C T).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _T ∈ Q.powerset, (C S).card := sum_le_sum fun T hT => hmax T hT
    _ = _ := by rw [sum_const,smul_eq_mul,card_powerset]
  have hsize : (B S).card ≤ r := by
    have h := (card_insert_le (0:G) (S ∪ -(Q \ S))).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    rw [card_neg] at h
    have := card_sdiff_add_card_eq_card (mem_powerset.mp hS)
    unfold B
    omega
  have hp := alphabet_count (B S) hsize hn
  have hb : 0 ∈ B S := mem_insert_self _ _
  have hh := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,signed_zero Q⟩)))
    (Nat.cast_le.mpr hc)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,log_mul (by positivity)
    (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hb⟩))).ne',log_pow] at hh
  exact hh.trans (by rw [add_comm]; exact add_le_add hp le_rfl)

lemma few_names (h : Q.card ≤ 4100*k) :
    E Q (2^21*k) ≤ 32554*k := by
  have ha := alphabet_count (N:=2^21*k) (u:=10) Q h (by omega)
  apply ha.trans
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) k]

lemma endpoint_rows (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (hB : B ⊆ A) (hk : 65536 ≤ K A.card) :
    E B (slots (K A.card) (2^9)) ≤ 134*K A.card := by
  let t := K A.card
  let s := slots t (2^9)
  have ht : 65536 ≤ t := hk
  have hs : 0 < s := slots_pos _ _
  have h1 : 18*s ≤ t := by unfold s slots; omega
  have h2 : t ≤ 32*s := by unfold s slots; omega
  have h3 : 18*(s:ℝ) ≤ t := by exact_mod_cast h1
  have h4 : (t:ℝ) ≤ 32*s := by exact_mod_cast h2
  have hs' := Nat.cast_pos (α:=ℝ) |>.mpr hs
  have hlt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog : log ((t:ℝ)/s) ≤ 5*(347/500) := by
    have h := log_le_log (div_pos hlt hs') ((div_le_iff₀ hs').mpr h4)
    rw [show (32:ℝ)=2^5 by norm_num,log_pow] at h
    norm_num at h
    linarith only [h,log_two_bound]
  have he := (show E B s ≤ E A s from log_mono (nsmul_subset_nsmul_left hB)).trans
    (endpoint_profile ha hu s hs (show s ≤ t by omega))
  change E B s ≤ 134*t
  apply he.trans
  linarith only [h3,hlt,mul_le_mul_of_nonneg_left hlog hs'.le]

lemma endpoint_rest (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (hz : 0 ∈ B) (hB : B ⊆ A) : E B (9*K A.card) ≤ 17568*K A.card := by
  have ht := K_pos (card_pos.mpr (show A.Nonempty from ⟨0,ha⟩))
  have he := endpoint_profile ha hu (K A.card) ht le_rfl
  rw [div_self (Nat.cast_pos.mpr ht).ne',log_one] at he
  have hh : E B (K A.card) ≤ E A (K A.card) := log_mono (nsmul_subset_nsmul_left hB)
  have hm := repeat_E (r:=9) (t:=K A.card) hz le_rfl
  push_cast at hm
  linarith only [he,hh,hm]

/-- The same residual estimate applies to a full one-level table or to
the unassigned inputs of the multilevel cover. -/
theorem long_rows (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (hk : 65536 ≤ K A.card) (d : Net.Prepared A D (K A.card) A.card)
    {R : Finset d.p.S} (hr : R ⊆ d.I)
    (hrow : ∀ i ∈ R, Usable d.I d.T i (cap (K A.card) (K A.card) (2^9)))
    (hP : 8 • Net.errors d.p.P d.p.r ⊆ P) :
    E (signed (R.image Subtype.val) + 2 • (8 • Net.errors d.p.P d.p.r)) (2^22*K A.card) ≤
      779153*K A.card + E P (2^30*K A.card) := by
  let t := K A.card
  have ht : 65536 ≤ t := hk
  have ht' : 64 ≤ (t:ℝ) := by exact_mod_cast (show 64 ≤ t by omega)
  rcases d.sizes with h0|⟨hm,hM⟩
  · rw [h0] at hr
    rw [show R = ∅ from Subset.antisymm hr (empty_subset _),image_empty,
      show signed (∅:Finset G) = {0} by simp [signed],show ({0}:Finset G) = 0 by rfl,zero_add]
    apply le_add_of_nonneg_of_le (by positivity)
    unfold E
    rw [← mul_nsmul]
    exact mono_E (hP (zero_mem_nsmul (Net.errors_zero d.p.zero _))) hP (by omega)
  have hM' : 10*Fintype.card d.p.S ≤ 11*d.I.card := by simpa using hM
  have hn : d.I.card ≤ t^2 :=
    (card_le_univ _).trans (by
      rw [Fintype.card_coe]
      exact ((card_le_card (subset_insert 0 d.p.S)).trans d.p.fits).trans (card_le_K_sq _))
  let _ : Nonempty d.p.S := ⟨d.p.f 0⟩
  let F := 8 • Net.errors d.p.P d.p.r
  have hf : -F = F := by unfold F; rw [← neg_nsmul,Net.errors_symm]
  have h0 : 0 ∈ F := zero_mem_nsmul (Net.errors_zero d.p.zero _)
  have hq : 128 ≤ (2:ℕ)^9 := by decide
  have hqt : 2^9 ≤ t := by omega
  have hsup := remainder_supply (K:=t) (t:=t) Subtype.val_injective d.table hf h0
    hm hn hq hqt hM' le_rfl hr hrow
  obtain ⟨hd,hc⟩ := vertices (x:=Subtype.val) Subtype.val_injective hm hq hqt
  have hn2 : -(2 • F : Finset G) = 2 • F := by rw [← neg_nsmul,hf]
  have h1 : 28*t ≤ 2^9*slots t (2^9) := (Nat.lt_mul_div_succ _ (by decide : 0 < 2^9)).le
  have hlen : 9*(2^22*t) ≤ 8*(2^19*(9*t)) := by omega
  have hl : 2^22*t ≤ 2^27*slots t (2^9) := by omega
  obtain ⟨S,hS,hsym,hsz,he'⟩ := hsup.serial hn2 (zero_mem_nsmul h0)
    (zero_points _) (Nat.succ_pos _) hd hc (images_sub _ R)
    (signed_zero _) (by omega) hlen hl
  have hb : points (Subtype.val : d.p.S → G) ⊆ A :=
    points_sub ha (fun i => d.p.sub i.property)
  have hends := endpoint_rows ha hu hb ht
  have hrest := endpoint_rest ha hu (zero_points _) hb
  obtain ⟨W,rfl,hgen⟩ := hsz
  have hs : W.card+1 ≤ 68097*t := by
    have hcap : cap t t (2^9) = 512*t+1 := by
      unfold cap
      rw [sq,← mul_assoc,Nat.mul_div_cancel _ (by omega : 0 < t)]
      rfl
    change 2*W.card ≤ 19 * (2 * (7 * cap t t (2^9))) at hgen
    rw [hcap] at hgen
    omega
  have hsc := signed_count (N:=32*(2^22*t)) (u:=11) W hs (by omega)
  have hsr : (W.card:ℝ) ≤ 68097*t := by
    exact_mod_cast (show W.card ≤ 68097*t by omega)
  have hnine : log 9 ≤ 8 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9)]
  have hbits := mul_le_mul hsr log_two_bound (log_nonneg (by norm_num)) (by positivity)
  have hpc : E (2 • F) (29*(2^22*t)) ≤ E P (2^30*t) := by
    unfold E
    rw [← mul_nsmul]
    exact mono_E (hP h0) hP (by omega)
  change E (signed (R.image Subtype.val) + 2 • F) (2^22*t) ≤ 779153*t + E P (2^30*t)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hsc he'
  refine he'.trans ((add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hends (by positivity)) hpc) hsc)
    (mul_le_mul_of_nonneg_left hrest (by norm_num : (0:ℝ) ≤ 2))) hnine).trans ?_)
  linarith only [ht',hbits]

/-- The shift graph has vertex cover number at least qK/2 before
padding the ambient alphabet. Use that bound in full at the long scale. -/
def shift_slots (k q : ℕ) := 2*k/q+1

lemma long_supply (ha : 0 ∈ A) (d : First A A.card) (hj : 9 ≤ j) :
    ∃ v : ℕ, 0 < v ∧ A.card ≤ shift_slots (K A.card) (2^j)*v ∧
      shifts d (K A.card) j ⊆ A-A ∧ Offers A (shifts d (K A.card) j) (early d) v 0 := by
  let t := K A.card
  let s := shift_slots t (2^j)
  have ht : 0 < t := K_pos (card_pos.mpr ⟨0,ha⟩)
  have h2 : 2*need A.card t j = 2^j*t := by
    have ht2 : 2 ∣ (2:ℕ)^j := dvd_pow_self 2 (by omega)
    change 2*(2^j*t^2/(2*t)) = _
    rw [mul_comm 2 t,← Nat.div_div_eq_div_mul,sq,← mul_assoc,Nat.mul_div_cancel _ ht]
    exact Nat.mul_div_cancel' (dvd_mul_of_dvd_left ht2 t)
  have hc : A.card ≤ s * need A.card t j := by
    apply (card_le_K_sq A.card).trans
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    change 2*t^2 ≤ _
    rw [mul_left_comm,h2,← mul_assoc,sq,← mul_assoc]
    apply Nat.mul_le_mul_right
    rw [mul_comm s]
    exact (Nat.lt_mul_div_succ (2*t) (by positivity : 0 < 2^j)).le
  let v := min A.card (need A.card t j)
  have hv : A.card ≤ s*v := by
    unfold v
    rcases le_total A.card (need A.card t j) with h | h
    · rw [min_eq_left h]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    · rwa [min_eq_right h]
  have hv' : 0 < v := by
    have hh := (card_pos.mpr ⟨0,ha⟩).trans_le hv
    exact Nat.pos_of_mul_pos_left hh
  refine ⟨v,hv',hv,?_,?_⟩
  · apply signed_sub _ ha
    exact (filter_subset _ _).trans (sub_subset_sub d.p.sub d.p.sub)
  · apply Offers.fixed
    intro z hz
    have hb := points_sub ha (x:=(Subtype.val : d.p.S → G)) (fun i => d.p.sub i.property)
    have expand (x : G) (h : Supply (points (Subtype.val : d.p.S → G))
        (early d) (need A.card t j) x) : Supply A (early d) v x :=
      fun S hS => (min_le_right _ _).trans (h S (fun a ha b hB => hS a (hb ha) b (hb hB)))
    rcases mem_insert.mp hz with rfl|hz
    · exact Supply.loops (min_le_left _ _) (early_zero d)
    rcases mem_union.mp hz with h|h
    · exact expand _ (mem_filter.mp h).2
    obtain ⟨x,hx,rfl⟩ := mem_neg.mp h
    exact (expand _ (mem_filter.mp hx).2).neg (early_neg _)

lemma shift_endpoint (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (hj : 9 ≤ j) (ht : 100*2^j ≤ K A.card) :
    E A (shift_slots (K A.card) (2^j)) ≤ (3750+180*j) * K A.card / (2:ℝ)^j := by
  let t := K A.card
  let s := shift_slots t (2^j)
  have hp : 0 < t := K_pos (card_pos.mpr ⟨0,ha⟩)
  have hs : 0 < s := Nat.succ_pos _
  have hq : 128 ≤ 2^j := le_trans (by decide : 128 ≤ 2^9)
    (Nat.pow_le_pow_right (by decide) hj)
  have hlow : 2*t ≤ 2^j*s := (Nat.lt_mul_div_succ _ (by positivity : 0 < 2^j)).le
  have hhigh : 100*(s*2^j) ≤ 201*t := by
    have := Nat.div_mul_le_self (2*t) (2^j)
    unfold s shift_slots
    rw [Nat.add_mul,one_mul]
    change 100*2^j ≤ t at ht
    omega
  have hst : s ≤ t := by
    have := Nat.mul_le_mul_left s hq
    rw [mul_comm s 128] at this
    omega
  have h := endpoint_profile ha hu s hs hst
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr hp
  have hlog : 61/4 + log ((t:ℝ)/s) ≤ 1456/100+(347/500)*j := by
    have hr : (t:ℝ)/s ≤ 2^j / 2 := by
      apply (div_le_div_iff₀ hs' (by norm_num : (0:ℝ) < 2)).mpr
      rw [mul_comm (t:ℝ)]
      exact_mod_cast hlow
    have hl := log_le_log (div_pos ht' hs') hr
    rw [log_div (by positivity : (2:ℝ)^j ≠ 0) (by norm_num : (2:ℝ) ≠ 0),log_pow] at hl
    have hj' : (9:ℝ) ≤ j := by exact_mod_cast hj
    linarith only [hl,hj',mul_le_mul_of_nonneg_left log_two_bound
      (show 0 ≤ (j:ℝ) - 1 by linarith)]
  have hsr : 100*((s:ℝ) * 2^j) ≤ 201*t := by exact_mod_cast hhigh
  refine h.trans ?_
  apply le_trans (mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ) ≤ 128*s))
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^j)).mpr
  change _ ≤ (3750+180*j) * (t:ℝ)
  linarith only [hsr,mul_le_mul_of_nonneg_right hsr (Nat.cast_nonneg j),
    ht', mul_nonneg ht'.le (Nat.cast_nonneg (α:=ℝ) j)]

/-- Charge the true packing price at the shifted index, including
the weight of the long sum. -/
def levelsFor (j : ℕ) := 20*(j-6)+22+j

lemma shift_weight {f : ℕ} (_hj : 9 ≤ j) (hf : f ≤ 2^(20*(j-6)+2)) (k : ℕ) :
    f * (2^21*k) ≤ 2^(levelsFor j)*shift_slots k (2^j) := by
  have hs : 2*k ≤ 2^j * shift_slots k (2^j) :=
    (Nat.lt_mul_div_succ _ (by positivity : 0 < 2^j)).le
  calc
    _ ≤ 2^(20*(j-6)+2) * (2^21*k) := Nat.mul_le_mul_right _ hf
    _ = 2^(20*(j-6)+22) * (2*k) := by
      rw [← mul_assoc,← pow_add,← mul_assoc _ 2 k,← pow_succ]
    _ ≤ 2^(20*(j-6)+22) * (2^j*shift_slots k (2^j)) := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [← mul_assoc,← pow_add]; rfl

lemma shift_error {f : ℕ} (hj : 9 ≤ j) (ht : 2^j ≤ k) (hf : f ≤ 2^(20*(j-6)+2)) :
    levelsFor j * (f * (2^21*k)) ≤ errorLength 35 k := by
  have hn : f * (2^21*k) ≤ (2^j)^35*k := by
    rw [← mul_assoc,← pow_mul]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ hf).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)))
  have hle : levelsFor j ≤ rounds 35 j + 1 := by unfold levelsFor rounds; omega
  have he : levelsFor j ≤ 2^(rounds 35 j+1) := hle.trans Nat.lt_two_pow_self.le
  exact (Nat.mul_le_mul_right _ he).trans (by have := length_bound (by omega : 1 ≤ j) ht hn; omega)

def curve (j : ℕ) : ℝ := (21*(j:ℝ)-96)^2 * (3750+180*j) / (2:ℝ)^j

lemma curve_tail (H : ℕ) : ∑ j ∈ Ico 9 H, curve j ≤ 309465 := by
  let tail := fun j : ℕ =>
    (158445720+58777920*((j:ℝ)-9)+6618780*((j:ℝ)-9)^2+158760*((j:ℝ)-9)^3)/(2:ℝ)^j
  have hstep (j : ℕ) : curve j + tail (j+1) = tail j := by
    unfold curve tail
    rw [Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ)]
    field_simp
    ring
  have ht (n : ℕ) : ∑ j ∈ Ico 9 (9+n), curve j + tail (9+n) = tail 9 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc,sum_Ico_succ_top (by omega),add_assoc,hstep,ih]
  by_cases hh : 9 ≤ H
  · have h := ht (H-9)
    rw [Nat.add_sub_of_le hh] at h
    have h' : (9:ℝ) ≤ H := by exact_mod_cast hh
    have h0 : 0 ≤ tail H := by unfold tail; have := sub_nonneg.mpr h'; positivity
    have h9 : tail 9 ≤ 309465 := by norm_num [tail]
    linarith only [h,h0,h9]
  · rw [Ico_eq_empty_of_le (by omega : H ≤ 9),sum_empty]
    norm_num

lemma long_shift (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (d : First A A.card) (hp : early d ⊆ P) {f : ℕ}
    (hj : 9 ≤ j) (ht : 100*2^j ≤ K A.card) (hf : f ≤ 2^(20*(j-6)+2)) :
    E (shifts d (K A.card) j) (f*(2^21*K A.card)) ≤
      K A.card*curve j + E P (errorLength 35 (K A.card)) := by
  obtain ⟨v,hv,hslots,hsub,hsup⟩ := long_supply ha d hj
  have hs (z) (hz : z ∈ shifts d (K A.card) j) : Supply A (early d) v z := by
    have h := hsup.singleton hz (show (0:G) ∈ (0:Finset G) from mem_singleton_self _)
    simpa using h
  have he := serial_cost (early_neg d) (early_zero d) ha (signed_zero _) hv hslots hsub hs
    (shift_weight hj hf (K A.card))
  have hearly := mono_E (hp (early_zero d)) hp (shift_error (k:=K A.card) hj (by omega) hf)
  have hend := shift_endpoint ha hu hj ht
  have hw : (levelsFor j:ℝ)+2 = 21*(j:ℝ)-96 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show levelsFor j+2+96 = 21*j by unfold levelsFor; omega)
  have hends := mul_le_mul (mul_le_mul_of_nonneg_right
    (show (levelsFor j:ℝ)+1 ≤ levelsFor j+2 by linarith) (by positivity : (0:ℝ) ≤ levelsFor j+2))
    hend (log_natCast_nonneg _) (by positivity)
  refine he.trans (add_le_add (hends.trans_eq ?_) hearly)
  rw [hw]
  unfold curve
  ring

lemma long_shifts (ha : 0 ∈ A) (hu : FewClosed A (K A.card) (K A.card))
    (d : First A A.card) (hp : early d ⊆ P) (reg : Window A.card (K A.card) 9)
    {f : ℕ → ℕ} (hf : ∀ j ∈ Ico 9 (top A.card), f j ≤ 2^(20*(j-6)+2)) :
    (∑ j ∈ Ico 9 (top A.card), E (shifts d (K A.card) j) (f j*(2^21*K A.card))) ≤
      309465*K A.card + (Ico 9 (top A.card)).card *
        E P (errorLength 35 (K A.card)) := by
  have hscale (j : ℕ) (hj : j < top A.card) : 100*2^j ≤ K A.card := by
    have h : 100*(2:ℝ)^j ≤ K A.card := calc
      _ ≤ gauge A.card * gauge A.card ^ 10 := mul_le_mul
        ((by norm_num : (100:ℝ) ≤ 128).trans reg.large) (reg.scale hj).2
        (by positivity) (zero_le_one.trans reg.one)
      _ = gauge A.card ^ 11 := (pow_succ' _ _).symm
      _ ≤ _ := (pow_le_pow_right₀ reg.one (by decide : 11 ≤ 128)).trans reg.k_lower
    exact_mod_cast h
  have h := sum_le_sum (s:=Ico 9 (top A.card)) fun j hj =>
    long_shift ha hu d hp (mem_Ico.mp hj).1 (hscale _ (mem_Ico.mp hj).2) (hf j hj)
  rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul] at h
  refine h.trans (add_le_add ?_ le_rfl)
  apply (mul_le_mul_of_nonneg_left (curve_tail _) (by positivity)).trans
  exact le_of_eq (mul_comm _ _)

end
end Green27.Constant.Color
