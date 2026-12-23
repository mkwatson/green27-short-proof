module

public import SpotProgram.ShortProof.Centers
public import SpotProgram.ShortProof.Scales

@[expose] public section

namespace Green27.ShortProof
open Finset

/-- Doubling the cap increases the sum only at entries above the old cap.
Every capped sum is over the same set, `U J`. -/
theorem capped_sum {L : Type*} [DecidableEq L] {J H : ℕ} {D m : ℝ}
    (hJ : J < H) (hd : 0 < D) (hp : 0 ≤ m) (f : L → ℝ) (U : ℕ → Finset L)
    (hs : ∀ j ∈ Ico J H, ((U j).card : ℝ) * (D*((2 : ℝ)^j)^2) ≤ m)
    (hf : ∀ j ∈ Ico J H, ∀ u, D*(2 : ℝ)^j < f u → u ∈ U j) :
    (∑ u ∈ U J, min (f u) (D*(2 : ℝ)^H)) ≤ 3*m / (2 : ℝ)^J := by
  let P (j : ℕ) := ∑ u ∈ U J, min (f u) (D*(2 : ℝ)^j)
  have cost (j) (hj : j ∈ Ico J H) :
      ((U j).card : ℝ) * (D*(2:ℝ)^j) ≤ m / (2:ℝ)^j := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_assoc,mul_assoc,← sq]
    exact hs j hj
  have bound (j : ℕ) (hj : J ≤ j) :
      j ≤ H → P j + 2*(m / (2:ℝ)^j) ≤ 3*m / (2:ℝ)^J := by
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      have hb : P J ≤ ∑ _u ∈ U J, D*(2:ℝ)^J := sum_le_sum fun _ _ => min_le_right _ _
      rw [sum_const,nsmul_eq_mul] at hb
      rw [mul_div_assoc]
      linarith only [hb.trans (cost J (mem_Ico.mpr ⟨le_rfl,hJ⟩))]
    | succ j hj ih =>
      intro hjH
      have hmem := mem_Ico.mpr (show J ≤ j ∧ j < H from ⟨hj,hjH⟩)
      let q := D*(2:ℝ)^j
      have hq : 0 ≤ q := mul_nonneg hd.le (by positivity)
      have inc (u) : min (f u) (D*2^(j+1)) ≤
          min (f u) q + (if u ∈ U j then q else 0) := by
        rw [pow_succ,← mul_assoc, mul_two]
        by_cases hle : f u ≤ q
        · rw [min_eq_left hle]
          exact (min_le_left _ _).trans (le_add_of_nonneg_right (by split <;> simp [hq]))
        · have hu := hf j hmem u (lt_of_not_ge hle)
          rw [ite_eq_left hu,min_eq_right (le_of_not_ge hle)]
          exact min_le_right _ _
      have hh := sum_le_sum (s:=U J) (fun u _ => inc u)
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at hh
      have hs' : ((U J).filter fun u => u ∈ U j) ⊆ U j := fun _ h => (mem_filter.mp h).2
      have hstep : P (j+1) ≤ P j + m / (2:ℝ)^j :=
        hh.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_le_card hs')) hq).trans (cost _ hmem)))
      rw [pow_succ,div_mul_eq_div_div]
      linarith only [ih (Nat.le_of_succ_le hjH),hstep]
  exact (le_add_of_nonneg_right (by positivity)).trans (bound H hJ.le le_rfl)

/-- Delete the exceptional set and charge the remaining deletions to one
capped sum. Every intersection with the retained set has size at most the cap. -/
theorem residual_count {L : Type*} [DecidableEq L] {t n J : ℕ}
    (reg : Window n t J) (hj : 10 ≤ J) (I : Finset L) (i : L)
    (X : Finset L) (hX : 64*X.card ≤ I.card)
    (A : L → Finset L) (hA : ∀ u, (A u \ X).card ≤ degreeCut n)
    (U : ℕ → Finset L)
    (hU : ∀ j ∈ Ico J (top n), ∀ u,
      Color.cap (K n) t (2^j) ≤ (A u).card → u ∈ U j)
    (hsmall : ∀ j ∈ Ico J (top n),
      ((U j).card : ℝ) * (density (K n) t * ((2 : ℝ)^j)^2) ≤ I.card) :
    ∃ Y ⊆ I.erase i, 32*((I.erase i).card - Y.card) ≤ I.card ∧
      (∀ y ∈ Y, y ∉ X) ∧ (∀ u, (Y ∩ A u).card ≤ Color.cap (K n) t (2^J)) := by
  classical
  let D := density (K n) t
  let f (u : L) : ℝ := (A u).card
  let W (u : L) := A u \ X
  have ht : 0 < t := reg.tpos
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hd : 0 < D := (Nat.cast_pos.mpr (K_pos reg.positive)).trans_le reg.k_le_d
  have near : ∀ j ∈ Ico J (top n), ∀ u, D*(2:ℝ)^j < f u → u ∈ U j := by
    intro j h u hg
    apply hU j h
    change 2^j*(K n)^2 / t + 1 ≤ (A u).card
    apply (Nat.div_lt_iff_lt_mul ht).mpr
    have he : (2:ℝ)^j*(K n:ℝ)^2 / t < ((A u).card:ℝ) :=
      (show (2:ℝ)^j*(K n:ℝ)^2 / t = D*(2:ℝ)^j by unfold D density; ring).trans_lt hg
    exact_mod_cast (div_lt_iff₀ ht').mp he
  have htop : (degreeCut n:ℝ) ≤ D*(2:ℝ)^(top n) := by
    rw [mul_comm]
    exact (show (degreeCut n:ℝ) ≤ (2:ℝ)^(top n)*K n by exact_mod_cast reg.cut).trans
      (mul_le_mul_of_nonneg_left reg.k_le_d (by positivity))
  have hw (u : L) : ((W u).card:ℝ) ≤ min (f u) (D*(2:ℝ)^(top n)) := by
    have hf : ((W u).card:ℝ) ≤ f u := Nat.cast_le.mpr (card_le_card sdiff_subset)
    refine le_min hf ?_
    exact (Nat.cast_le.mpr (hA u)).trans htop
  let Z := (U J).biUnion W
  have hcount : (Z.card:ℝ) ≤ 3*(I.card:ℝ) / (2:ℝ)^J := by
    have h := card_biUnion_le (s := U J) (t := W)
    apply (Nat.cast_le (α:=ℝ) |>.mpr h).trans
    rw [Nat.cast_sum]
    exact (sum_le_sum fun u _ => hw u).trans
      (capped_sum reg.j_lt hd (Nat.cast_nonneg _) f U hsmall near)
  have hq : (1024:ℝ) ≤ (2:ℝ)^J :=
    (show (1024:ℝ) ≤ 2^10 by norm_num).trans (pow_le_pow_right₀ (by norm_num) hj)
  have hdiff : (Z.card:ℝ) * (2:ℝ)^J ≤ 3*I.card :=
    (le_div_iff₀ (by positivity)).mp hcount
  let B := X ∪ Z
  have hr : 64*(X.card:ℝ) ≤ I.card := by exact_mod_cast hX
  have hs : (B.card:ℝ) ≤ (X.card:ℝ) + Z.card := by exact_mod_cast card_union_le X Z
  have h : 32*(B.card:ℝ) ≤ I.card := by
    linarith only [hr,hs,hdiff,Nat.cast_nonneg (α:=ℝ) I.card,
      mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg Z.card)]
  have hB : 32*B.card ≤ I.card := by exact_mod_cast h
  let Y := (I.erase i) \ B
  have hloss : (I.erase i).card - Y.card ≤ B.card := by
    have hb : (I.erase i).card ≤ Y.card + B.card := card_le_card_sdiff_add_card
    omega
  have hav (y : L) (hy : y ∈ Y) : y ∉ X := fun hx =>
    (mem_sdiff.mp hy).2 (mem_union_left _ hx)
  refine ⟨Y,sdiff_subset,(Nat.mul_le_mul_left 32 hloss).trans hB,hav,?_⟩
  intro u
  by_cases hu : u ∈ U J
  · have he : Y ∩ A u = ∅ := eq_empty_of_forall_notMem fun y hy => by
      obtain ⟨hy,ha⟩ := mem_inter.mp hy
      exact (mem_sdiff.mp hy).2
        (mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_sdiff.mpr ⟨ha,hav y hy⟩⟩))
    simp [he]
  have hcap : (A u).card < Color.cap (K n) t (2^J) :=
    lt_of_not_ge fun hc => hu (hU J (mem_Ico.mpr ⟨le_rfl,reg.j_lt⟩) u hc)
  exact (card_le_card inter_subset_right).trans hcap.le

end Green27.ShortProof

/-!
# A net in the space of differences

The incidence graph used to cover the centers is determined by S and the
error set alone. In particular it is independent of the row witnesses.
The same vertex cover number both sets the radius and buys the endpoints.
-/
namespace Green27.ShortProof
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {n t j J : ℕ}

abbrev First (A : Finset G) (n : ℕ) := Net.Prepared A (degreeCut n) (K n) n

namespace Atlas

def early (d : First A n) := 8 • Net.errors d.p.P d.p.r

theorem early_zero (d : First A n) : 0 ∈ early d :=
  zero_mem_nsmul (Net.errors_zero d.p.zero _)

theorem early_neg (d : First A n) : -early d = early d := by
  rw [early, ← neg_nsmul, Net.errors_symm]

def need (n t j : ℕ) := 2^j * K n^2 / (8*t)

/-- A neighborhood is cut out by a lower bound on a graph invariant
of a single difference. No outputs of a table occur in the definition. -/
def shifts (d : First A n) (t j : ℕ) : Finset G :=
  signed ((d.p.S - d.p.S).filter fun z =>
    Color.Supply (Color.points (Subtype.val : d.p.S → G)) (early d) (need n t j) z)

def near (d : First A n) (t j : ℕ) (i : d.p.S) :=
  univ.filter fun u : d.p.S => i.val-u.val ∈ shifts d t j

theorem shifts_anti (d : First A n) (t : ℕ) : Antitone (shifts d t) := by
  intro j k hle
  have hn : need n t j ≤ need n t k :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hle))
  have hsub : ∀ z : G, Color.Supply (Color.points (Subtype.val : d.p.S → G))
      (early d) (need n t k) z →
      Color.Supply (Color.points (Subtype.val : d.p.S → G)) (early d) (need n t j) z :=
    fun z h B hb => hn.trans (h B hb)
  intro z h
  simp only [shifts,signed,mem_insert,mem_union,mem_neg',mem_filter] at h ⊢
  exact h.imp_right (Or.imp (And.imp_right (hsub _)) (And.imp_right (hsub _)))

/-- All possible sources of a displacement give edges, regardless of
which alternatives one will eventually choose. Each end of an edge
determines its source because the inputs are separated. -/
theorem sources_near (d : First A n) (ht : 0 < t) {i : d.p.S}
    (u : d.p.S) (hf : Color.cap (K n) t (2^j) ≤ (Net.sources d.I d.err i u).card) :
    u ∈ near d t j i := by
  let Y := Net.sources d.I d.err i u
  have hbudget : 2 * need n t j ≤ Y.card := by
    refine le_trans ?_ hf
    apply Nat.le_of_mul_le_mul_left _ ht
    calc
      _ = 2*t*need n t j := by ring
      _ ≤ 8*t*need n t j := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2^j*K n^2 := Nat.mul_div_le _ _
      _ ≤ _ := Color.cap_large ht
  refine mem_filter.mpr ⟨mem_univ _, Color.mem_signed
    (mem_filter.mpr ⟨sub_mem_sub i.property u.property, ?_⟩)⟩
  intro C hc
  have h₁ : (Y.filter fun y => y.val ∈ C).card ≤ C.card :=
    card_le_card_of_injOn Subtype.val (fun _ h => (mem_filter.mp h).2) Subtype.val_injective.injOn
  let U := Y.filter fun y => y.val ∉ C
  have wit (y : d.p.S) (hy : y ∈ U) : ∃ v : d.p.S, v.val ∈ C ∧
      i.val-u.val-(v.val-y.val) ∈ d.err := by
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    obtain ⟨v,_,he⟩ := (mem_filter.mp hy).2
    exact ⟨v,(hc _ (Color.mem_points _ v) _ (Color.mem_points _ y)
      (.inl (d.suberr he))).resolve_right hn,he⟩
  have hyI (y : d.p.S) (hy : y ∈ U) : y ∈ d.I :=
    (mem_erase.mp (mem_filter.mp (mem_filter.mp hy).1).1).2
  let _ : Nonempty d.p.S := ⟨i⟩
  choose! f hf he using wit
  have h₂ : U.card ≤ C.card := by
    apply card_le_card_of_injOn (fun y => (f y).val) hf
    intro y hy z hz h
    apply d.apart y (hyI y hy) z (hyI z hz)
    have hneg := neg_mem_neg (he z hz)
    rw [d.negerr] at hneg
    change (f y).val = (f z).val at h
    have hsum := add_mem_add (he y hy) hneg
    rw [h] at hsum
    convert hsum using 1
    abel
  have hsum := card_filter_add_card_filter_not (s:=Y) fun y => y.val ∈ C
  unfold U at h₂
  omega

theorem meeting (d : First A n) {i u y : d.p.S}
    (hy : u ∈ near d t j y) (hi : u ∈ near d t j i) :
    i.val-y.val ∈ 2 • shifts d t j := by
  have h := neg_mem_neg (mem_filter.mp hy).2
  rw [show -shifts d t j = shifts d t j from Color.symm _,neg_sub] at h
  rw [two_nsmul,← sub_add_sub_cancel i.val u.val y.val]
  exact add_mem_add (mem_filter.mp hi).2 h

theorem shift_supply {B : Finset G} (d : First A n) (hb : insert 0 d.p.S ⊆ B)
    (ht : t ≤ B.card) (hn : B.card ≤ (K n)^2) (hq : 128 ≤ 2^j) (hl : 2^j ≤ t) :
    shifts d t j ⊆ B-B ∧
    Color.Offers B (shifts d t j) (early d) (Color.demand B.card t (2^j)) 0 := by
  have ht' : 0 < t := by omega
  have hz := hb (mem_insert_self _ _)
  have hs : d.p.S ⊆ B := (subset_insert _ _).trans hb
  have hp : Color.points (Subtype.val : d.p.S → G) ⊆ B :=
    Color.points_sub hz (fun i => hs i.property)
  have hd : Color.demand B.card t (2^j) ≤ need n t j := by
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 8*t)).mpr ?_
    rw [mul_left_comm]
    exact (Color.demand_le ht ht' hq).trans (Nat.mul_le_mul_left _ hn)
  have hd' : Color.demand B.card t (2^j) ≤ B.card := by
    have h := Color.demand_slots ht ht' hq
    have h' := (Nat.mul_le_mul_right _ (Color.slots_ge hl (by omega : 0 < 2^j))).trans h.2
    omega
  constructor
  · apply Color.signed_sub _ hz
    exact (filter_subset _ _).trans (sub_subset_sub hs hs)
  · apply Color.Offers.fixed
    intro z hc
    have expand (x : G) (h : Color.Supply (Color.points (Subtype.val : d.p.S → G))
        (early d) (need n t j) x) : Color.Supply B (early d) (Color.demand B.card t (2^j)) x :=
      fun S hS => hd.trans (h S (fun a ha b hB => hS a (hp ha) b (hp hB)))
    rcases mem_insert.mp hc with rfl|hc
    · exact Color.Supply.loops hd' (early_zero _)
    rcases mem_union.mp hc with h|h
    · exact expand _ (mem_filter.mp h).2
    obtain ⟨x,hx,rfl⟩ := mem_neg.mp h
    exact (expand _ (mem_filter.mp hx).2).neg (early_neg _)

structure StageSource (d : First A n) (t J : ℕ) (X : Finset G) : Prop where
  rows : ∃ R ⊆ d.I, X = R.image Subtype.val ∧ ∀ i ∈ R,
    Color.Usable d.I d.T i (Color.cap (K n) t (2^J))

structure Layout (d : First A n) (t J : ℕ) where
  names : ℕ → Finset G
  X : Finset G
  inside : ∀ j, names j ⊆ A
  count : ∀ j ∈ Ico J (top n),
    ((names j).card : ℝ) ≤ 10 * (density (K n) t * ((2:ℝ)^j)^2)
  forms : ∀ i ∈ d.I ∪ d.roots, i.val ∈ X ∨
    ∃ j ∈ Ico J (top n), ∃ b ∈ names j, i.val-b ∈ 2 • shifts d t j
  source : StageSource d t J X

/-! Choose centers independently at each dyadic scale. -/
theorem layout (d : First A n) (reg : Window n t J) (hj : 10 ≤ J) :
    Nonempty (Layout d t J) := by
  let s := Ico J (top n)
  let D := density (K n) t
  have hd : 0 < D := (Nat.cast_pos.mpr (K_pos reg.positive)).trans_le reg.k_le_d
  let small (i : d.p.S) := ∀ j ∈ s,
    ((near d t j i).card : ℝ) * (D * ((2:ℝ)^j)^2) ≤ d.I.card
  have selection (j : ℕ) : ∃ C : Finset d.p.S, (C.card:ℝ) ≤ 3*(D*((2:ℝ)^j)^2) ∧
      ∀ i ∈ d.I, (∃ y ∈ C, ∃ u ∈ near d t j y, u ∈ near d t j i) ∨
        ((near d t j i).card:ℝ) * (D*((2:ℝ)^j)^2) ≤ d.I.card := by
    rcases d.sizes with he|⟨hk,hm⟩
    · exact ⟨∅,by simp; positivity,fun i hi => False.elim (by simp [he] at hi)⟩
    have hI : 0 < (d.I.card : ℝ) := Nat.cast_pos.mpr ((K_pos reg.positive).trans_le hk)
    have hM : (Fintype.card d.p.S : ℝ) ≤ 3*d.I.card := by
      rw [Fintype.card_coe]
      exact_mod_cast hm
    obtain ⟨C,hc,h⟩ := score_net (near d t j) (D:=D*((2:ℝ)^j)^2) hI (by positivity) hM
    exact ⟨C,hc,fun i _ => h i⟩
  choose C hc h using selection
  let R := d.I.filter small
  let names (j : ℕ) := (C j ∪ d.roots).image Subtype.val
  refine ⟨⟨names,R.image Subtype.val,?_,?_,?_,⟨R,filter_subset _ _,rfl,?_⟩⟩⟩
  · exact fun _ => image_subset_iff.mpr fun i _ => d.p.sub i.property
  · intro j _
    have hC := hc j
    have hR : (d.roots.card:ℝ) ≤ 4*D :=
      (show (d.roots.card:ℝ) ≤ 4*K n by exact_mod_cast d.small).trans
        (mul_le_mul_of_nonneg_left reg.k_le_d (by norm_num))
    have hm : (names j).card ≤ (C j).card + d.roots.card :=
      card_image_le.trans (card_union_le _ _)
    refine (Nat.cast_le.mpr hm).trans ?_
    rw [Nat.cast_add]
    have hu : D ≤ D*((2:ℝ)^j)^2 := le_mul_of_one_le_right hd.le
      (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    change _ ≤ 10*(D*((2:ℝ)^j)^2)
    linarith only [hd,hC,hR,hu]
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · by_cases hs : small i
      · exact .inl (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hs⟩))
      unfold small at hs
      push Not at hs
      obtain ⟨j,hj',hbig⟩ := hs
      obtain ⟨y,hy,u,huy,hui⟩ := (h j i hi).resolve_right hbig.not_ge
      exact .inr ⟨j,hj',_,mem_image_of_mem _ (mem_union_left _ hy),meeting d huy hui⟩
    · refine .inr ⟨J,mem_Ico.mpr ⟨le_rfl,reg.j_lt⟩,_,mem_image_of_mem _ (mem_union_right _ hi),?_⟩
      rw [sub_self]
      exact zero_mem_nsmul (Color.signed_zero _)
  · intro i hi
    obtain ⟨hI,hsmall⟩ := mem_filter.mp hi
    obtain ⟨B,hB,hsources,hrow⟩ := d.exceptions i hI
    obtain ⟨Y,hy,hm,hout,hdeg⟩ := residual_count reg hj d.I i B hB
      (Net.sources d.I d.err i) hsources (fun j => near d t j i)
      (fun _ _ => sources_near d reg.tpos) hsmall
    refine ⟨Y,hy,hm,fun c u => (card_le_card ?_).trans (hdeg u)⟩
    intro y hy'
    obtain ⟨hy',hc⟩ := mem_filter.mp hy'
    have hs := hrow y (hy hy') (hout y hy') c
    rw [hc] at hs
    exact mem_inter.mpr ⟨hy',hs⟩

end Atlas
end
end Green27.ShortProof
