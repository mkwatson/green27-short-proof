module

public import SpotProgram.ShortProof.Layout
public import SpotProgram.ShortProof.Packing
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

namespace Green27.ShortProof.Radius
open Finset Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

section
/-! The cover-number thresholds give nested alphabets, so one shift
alphabet suffices at each level. Only level zero uses residual rows. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} {N J t : ℕ} {d : First A N}

def targets (s : Layout d t J) : ℕ → Finset G
  | 0 => {0}
  | i+1 => if i ∈ Ico J (top N) then s.names i else ∅

lemma counts (s : Layout d t J) (i : ℕ) :
    ((targets s (i+1)).card:ℝ) ≤ 10*(density (K N) t * ((2:ℝ)^i)^2) := by
  rw [targets]
  split
  · exact s.count _ (by assumption)
  · simp [density]
    positivity

def index (J i : ℕ) := max J (i-1)

def radius (s : Layout d t J) (i : ℕ) :=
  early d + (if i = 0 then signed s.X else 0) + 2 • shifts d t (index J i)

def base (s : Layout d t J) : Base G where
  W := insert 0 ((range (top N)).biUnion fun k => targets s (k+1))
  F := targets s
  Z := radius s
  names := by
    rintro (_|k) x hx
    · exact mem_insert.mpr (.inl (mem_singleton.mp hx))
    · have ht : k < top N := by
        rw [targets] at hx
        split at hx
        · exact (mem_Ico.mp (by assumption : k ∈ Ico J (top N))).2
        · simp at hx
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_range.mpr ht,hx⟩)
  bottom := rfl
  pad i := by
    have hz : 0 ∈ (if i = 0 then signed s.X else 0) := by
      split
      · exact Color.signed_zero _
      · simp
    have hf : 0 ∈ shifts d t (index J i) := Color.signed_zero _
    simpa only [radius,zero_add] using add_mem_add
      (add_mem_add (early_zero d) hz) (zero_mem_nsmul (n:=2) hf)
  sym i := by
    simp only [radius,neg_add,early_neg,← neg_nsmul,shifts,Color.symm]
    split <;> simp [Color.symm]
  anti := by
    intro i j hij
    have hl : index J i ≤ index J j := max_le_max_left _ (Nat.sub_le_sub_right hij 1)
    apply add_subset_add _ (nsmul_subset_nsmul_left (shifts_anti d t hl))
    apply add_subset_add (Subset.refl _)
    split_ifs <;> first | exact Subset.refl _ | omega | exact singleton_subset_iff.mpr (Color.signed_zero _)

lemma names_inside (s : Layout d t J) (ha : 0 ∈ A) : (base s).W ⊆ A := by
  refine insert_subset ha (biUnion_subset.mpr fun i _ => ?_)
  rw [targets]
  split
  · exact s.inside _
  exact empty_subset _

lemma full (s : Layout d t J) : packing (base s) (top N) 0 = 0 := by
  let b := base s
  obtain ⟨T,hp,ht⟩ := largest b (top N) 0
  have hz (x : G) (hx : x ∈ T) : ∃ i ≤ top N, x ∈ b.F i := by
    rcases mem_insert.mp (hp.sub hx) with rfl|hh
    · exact ⟨0,Nat.zero_le _,by rw [b.bottom]; simp⟩
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hh
    exact ⟨i+1,mem_range.mp hi,hx'⟩
  rw [show base s = b from rfl,← ht]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨i,hi,hx'⟩ := hz _ hx
  apply hp.out _ hx
  exact ⟨i,hi,x,hx',by simpa using (zero_mem_nsmul (n:=2) (b.pad i))⟩

lemma first (s : Layout d t J) (ha : 0 ∈ A) : Layer (base s) A (top N) 0 := by
  refine ⟨by simp,by simp,names_inside s ha,fun y hy => Or.inr ?_⟩
  let x := (d.p.f y).val
  have he : y-x ∈ early d := by
    apply nsmul_subset_nsmul (Subset.refl _) (Net.errors_zero d.p.zero d.p.r)
      (show 1 ≤ (8:ℕ) by decide)
    simpa [x] using d.p.offset y hy
  rcases s.forms _ (d.full y hy) with hx|⟨k,hk,z,hz,hx⟩
  · refine ⟨0,Nat.zero_le _,0,mem_singleton_self _,?_⟩
    change y-0 ∈ radius s 0
    rw [sub_zero,radius,ite_eq_left rfl]
    apply subset_add_left _ (zero_mem_nsmul (Color.signed_zero _))
    rw [← sub_add_cancel y x]
    exact add_mem_add he (Color.mem_signed hx)
  · refine ⟨k+1,(mem_Ico.mp hk).2,z,show z ∈ targets s (k+1) by simp [targets,hk,hz],?_⟩
    change y-z ∈ radius s (k+1)
    rw [radius, ite_eq_right (Nat.succ_ne_zero _), add_zero, index, Nat.add_sub_cancel,
        max_eq_right (mem_Ico.mp hk).1, ← sub_add_sub_cancel y x z]
    exact add_mem_add he hx

end

section
/-! Sum the radii of the levels using each alphabet with their geometric
weights. The residual alphabet has only the single term i=0. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} {N J t : ℕ} {d : First A N}

def price (b H J k : ℕ) := ∑ i ∈ range (H+1) with index J i = k, 2 * b^i

lemma power_sum (b H : ℕ) : ∑ i ∈ range (H+1), b^i ≤ (b+1)^H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_range_succ,pow_succ (b+1),pow_succ b,mul_add,mul_one,add_comm _ ((b+1)^H)]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _))

lemma price_le (b H J k : ℕ) : price b H J k ≤ 2*(b+1)^(k+1) := by
  have hs : ((range (H+1)).filter fun i => index J i = k) ⊆ range (k+1+1) := by
    intro i hi
    have h := (mem_filter.mp hi).2
    unfold index at h
    exact mem_range.mpr (by omega)
  rw [price,← mul_sum]
  exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset hs).trans (power_sum _ _))

def bits (r : ℕ) := 3+5*r
def volume (r H : ℕ) := 2^(1+bits r*H)
def exponent (r : ℕ) := 2+2*bits r

lemma next_pow (r H : ℕ) : (power r+1)^H * 2 ≤ volume r H := by
  have hb : power r+1 ≤ 2^bits r := by
    rw [power,bits,show 3+5*r=2+5*r+1 by omega,pow_succ]
    have := one_le_pow₀ (n:=2+5*r) (by decide : 1 ≤ (2:ℕ))
    omega
  rw [volume,add_comm 1,pow_succ,pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)

lemma polynomial (r H J k : ℕ) (hk : 1 ≤ k) :
    price (power r) H J k*2 ≤ (2^k)^exponent r := by
  calc
    _ ≤ 2 * ((power r+1)^(k+1)*2) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (price_le _ _ _ _)
    _ ≤ 2 * volume r (k+1) := Nat.mul_le_mul_left _ (next_pow _ _)
    _ ≤ (2^k)^exponent r := by
      rw [volume,← pow_succ',← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      unfold exponent
      nlinarith [Nat.mul_le_mul_right (bits r) hk]

lemma total_bound (s : Layout d t J) (P : Finset G) (r : ℕ) (hJ : J < top N) :
    total (base s) (power r) (top N) 0 P ⊆
      volume r (top N) • (early d + signed P) + 2 • signed s.X +
      ∑ k ∈ Ico J (top N), (price (power r) (top N) J k*2) • shifts d t k := by
  let b := power r
  let H := top N
  let S := Ico J H
  have hm : ∀ i ∈ range (H+1), index J i ∈ S := by
    intro i hi
    rw [mem_range] at hi
    apply mem_Ico.mpr
    unfold index
    change J < H at hJ
    omega
  have rearrange :
      (∑ i ∈ range (H+1), b^i • (2 • shifts d t (index J i))) =
        ∑ k ∈ S, price b H J k • shifts d t k := by
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun k _ => ?_
    rw [price,sum_smul]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2, mul_nsmul]
  change 2 • (b^H • (0 + signed P) +
    ∑ i ∈ range (H+1), b^i • radius s i) ⊆
    volume r H • (early d + signed P) + 2 • signed s.X +
      ∑ k ∈ S, (price b H J k*2) • shifts d t k
  rw [zero_add]
  simp only [radius,nsmul_add,sum_add_distrib]
  rw [rearrange]
  have hx : (∑ i ∈ range (H+1), b^i • (if i=0 then signed s.X else 0)) = signed s.X := by
    simp [smul_ite]
  rw [hx]
  have he : (∑ i ∈ range (H+1), b^i • early d) =
      (∑ i ∈ range (H+1), b^i) • early d := sum_smul.symm
  rw [he,smul_sum,← add_assoc,← add_assoc,add_comm (2 • (b^H • signed P))]
  simp only [← mul_nsmul]
  exact add_subset_add (add_subset_add (add_subset_add
    (nsmul_subset_nsmul (Subset.refl _) (early_zero _)
      ((Nat.mul_le_mul_right _ (power_sum _ _)).trans (next_pow _ _)))
    (nsmul_subset_nsmul (Subset.refl _) (Color.signed_zero _)
      ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ b) _)).trans (next_pow _ _))))
    (Subset.refl _)) (Subset.refl _)

end

end
end Green27.ShortProof.Radius

/-!
# Compressing the cover from the dyadic layout

PROVED. The number of candidate centers and the accumulated marks fit the
gauge bounds. The weights in the packing estimate give one polynomial
bound per shift alphabet.
-/

namespace Green27.ShortProof.Color

open Finset Real Atlas Tableaux
open scoped Pointwise

theorem compress {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {N t J k : ℕ} {d : First A N} (s : Layout d t J) (reg : Window N t J)
    (ha : 0 ∈ A) (hj : 10 ≤ J) (hk : 0 < k) (hu : Escapes A k) (hcard : A.card ≤ K N*k) :
    ∃ (P Q : Finset G) (n : ℕ → ℕ),
      (P.card : ℝ) ≤ gauge N ^ 110 ∧ (Q.card : ℝ) ≤ 3*t*((K N : ℝ)/t)^2 ∧
      (∀ j ∈ Ico J (top N), n j ≤ (2^j)^(Radius.exponent 128)) ∧
      A ⊆ Q + Radius.volume 128 (top N) • (early d + signed P) +
        2 • signed s.X + ∑ j ∈ Ico J (top N), n j • shifts d t j := by
  classical
  let r : ℕ := 128
  let x := gauge N
  let D := density (K N) t
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one reg.one
  have hxD : x^128 ≤ D := reg.k_lower.trans reg.k_le_d
  have hD : 2 ≤ D := by
    have hlarge : (2 : ℝ) ≤ x := (by norm_num : (2 : ℝ) ≤ 128).trans reg.large
    exact hlarge.trans ((le_self_pow₀ reg.one (by decide : 128 ≠ 0)).trans hxD)
  have htarget (j : ℕ) (hjn : j < top N) :
      ((Radius.targets s (j+1)).card : ℝ) ≤ 20*x^150 := by
    have hscale := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ)^j) (reg.scale hjn).2 2
    calc
      ((Radius.targets s (j+1)).card : ℝ)
          ≤ 10 * (D * ((2 : ℝ)^j)^2) := by
            exact Radius.counts s j
      _ ≤ 10 * ((2*x^130) * (x^10)^2) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul reg.d_upper hscale (by positivity) (by positivity)
      _ = 20*x^150 := by ring
  have hsize : ((Radius.base s).W.card : ℝ) ≤
      (∑ j ∈ range (top N), ((Radius.targets s (j+1)).card : ℝ)) + 1 := by
    have hn : (Radius.base s).W.card ≤ (∑ j ∈ range (top N), (Radius.targets s (j+1)).card) + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
    exact_mod_cast hn
  have hW : ((Radius.base s).W.card : ℝ) ≤ x^154 := by
    have hsum : (∑ j ∈ range (top N), ((Radius.targets s (j+1)).card : ℝ)) ≤
        (top N : ℝ) * (20*x^150) := by
      calc
        _ ≤ ∑ _j ∈ range (top N), (20*x^150) :=
          sum_le_sum (fun j hj' => htarget j (mem_range.mp hj'))
        _ = _ := by simp [nsmul_eq_mul]
    have hx3 : (61 : ℝ) ≤ x^3 := (by norm_num : (61 : ℝ) ≤ 128^3).trans
      (pow_le_pow_left₀ (by norm_num) reg.large 3)
    have hxpow : (1 : ℝ) ≤ x^151 := one_le_pow₀ reg.one
    calc
      ((Radius.base s).W.card : ℝ) ≤ (top N : ℝ) * (20*x^150) + 1 :=
        hsize.trans (add_le_add hsum le_rfl)
      _ ≤ 3*x*(20*x^150) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_right reg.levels (by positivity)) le_rfl
      _ = 60*x^151 + 1 := by ring
      _ ≤ 61*x^151 := by linarith only [hxpow]
      _ ≤ x^3*x^151 := mul_le_mul_of_nonneg_right hx3 (by positivity)
      _ = x^154 := by ring
  let u := ⌈x^77⌉₊
  have hub : x^77 ≤ (u:ℝ) := Nat.le_ceil _
  have hwn : (Radius.base s).W.card ≤ u^2 := by
    have hle := pow_le_pow_left₀ (pow_nonneg hx.le 77) hub 2
    rw [← pow_mul] at hle
    exact_mod_cast hW.trans hle
  have hup : 0 < u := Nat.ceil_pos.mpr (pow_pos hx _)
  obtain ⟨P,Q,hP,hQ,hA⟩ := Radius.packing_bound hk hcard hu hup hwn (Radius.first s ha)
  have hweight : Radius.weight (Radius.base s) (top N) ≤ D/4 := by
    have hgeom : (∑ i ∈ range (top N), 1/(2:ℝ)^i) ≤ 2 := by
      simp only [← one_div_pow]
      exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
        tsum_geometric_two
    calc
      _ ≤ ∑ i ∈ range (top N), D/8 * (1/(2:ℝ)^i) := by
        apply sum_le_sum
        intro i _
        rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
        have hp : (((2:ℝ)^i)^2)*(2:ℝ)^i ≤ 256^i := by
          rw [← pow_succ,← pow_mul,mul_comm i,pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        calc
          _ ≤ 10*(D*((2:ℝ)^i)^2)*2^i :=
            mul_le_mul_of_nonneg_right (Radius.counts s i) (by positivity)
          _ = (10*D)*(((2:ℝ)^i)^2*2^i) := by ring
          _ ≤ (10*D)*256^i := mul_le_mul_of_nonneg_left hp (by linarith only [hD])
          _ ≤ D/8 * 256^(i+1) := by
            rw [pow_succ]
            have := mul_nonneg (show 0 ≤ D by linarith only [hD]) (show 0 ≤ (256:ℝ)^i by positivity)
            linarith
      _ = D/8 * (∑ i ∈ range (top N), 1/(2:ℝ)^i) := (mul_sum _ _ _).symm
      _ ≤ D/8 * 2 := mul_le_mul_of_nonneg_left hgeom (by linarith only [hD])
      _ = D/4 := by ring
  have hQ' : (Q.card:ℝ) ≤ 3*D := by
    simp only [Radius.excess,Radius.full,Nat.zero_sub,Nat.cast_zero,zero_div,add_zero] at hQ
    have hkD : (K N:ℝ) ≤ D := reg.k_le_d
    linarith only [hQ,hweight,hD,hkD]
  have hbudget : (P.card : ℝ) ≤ x^110 := by
    have hur : (u:ℝ) ≤ 2*x^77 := by
      have h1 : (1:ℝ) ≤ x^77 := one_le_pow₀ reg.one
      have h2 : (u:ℝ) < x^77+1 := Nat.ceil_lt_add_one (pow_nonneg hx.le _)
      linarith
    have hx27 : (49152:ℝ) ≤ x^32 := (by norm_num : (49152:ℝ) ≤ 128^32).trans
      (pow_le_pow_left₀ (by norm_num) reg.large 32)
    calc
      (P.card:ℝ) ≤ (top N:ℝ) * (128*(64*(u:ℝ))) := by exact_mod_cast hP
      _ ≤ (3*x) * (128*(64*(2*x^77))) := by
        exact mul_le_mul reg.levels (by gcongr) (by positivity) (by positivity)
      _ = 49152*x^78 := by ring
      _ ≤ x^32*x^78 := mul_le_mul_of_nonneg_right hx27 (by positivity)
      _ = x^110 := by ring
  have ht : (0 : ℝ) < t := by exact_mod_cast (show 0 < t from reg.tpos)
  have hqeq : 3*D = 3*(t : ℝ)*((K N : ℝ)/t)^2 := by
    dsimp [D, density]
    field_simp
  let lengths (j : ℕ) := Radius.price (Radius.power r) (top N) J j*2
  refine ⟨P, Q, lengths, hbudget, hQ'.trans_eq hqeq, ?_, ?_⟩
  · intro j hj'
    exact Radius.polynomial r (top N) J j (by have := (mem_Ico.mp hj').1; omega)
  · have hcover := hA.trans (add_subset_add (Subset.refl Q) (Radius.total_bound s P r reg.j_lt))
    simpa only [add_assoc] using hcover

end Green27.ShortProof.Color
