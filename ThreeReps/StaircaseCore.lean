import Mathlib.Data.Int.Interval
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The staircase bound. All sumsets are pointwise finset sums, with repetition. -/
open Finset Real
open scoped Pointwise
namespace ThreeReps
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def firsts (A : Finset G) (t : G) : Finset G := A.filter fun y => t - y ∈ A

def pairs (A : Finset G) (t : G) : Finset (Sym2 G) :=
  (firsts A t).image fun y => s(y, t - y)

def KReps (k : ℕ) (A : Finset G) : Prop :=
  ∀ t ∈ A + A, k ≤ (pairs A t).card

noncomputable def M (k p : ℕ) : ℕ :=
  sInf {n : ℕ | ∃ A : Finset (ZMod p), A.card = n ∧ A.Nonempty ∧ KReps k A}

lemma ordered_le_twice (A : Finset G) (t : G) :
    (firsts A t).card ≤ 2 * (pairs A t).card := by
  apply card_le_mul_card_image
  intro b hb
  obtain ⟨y, _, rfl⟩ := mem_image.mp hb
  refine le_trans (card_le_card (t := {y, t-y}) ?_) (by
    exact (card_insert_le _ _).trans (by simp))
  intro z hz
  rcases Sym2.eq_iff.mp (mem_filter.mp hz).2 with e | e
  · exact mem_insert.mpr (.inl e.1)
  · exact mem_insert.mpr (.inr (mem_singleton.mpr e.1))

private lemma sum_in {ι : Type*} (I : Finset ι) {C : Finset G} (f : ι → G)
    (hf : ∀ i, f i ∈ C) : ∑ i ∈ I, f i ∈ I.card • C := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    rw [sum_insert hi, card_insert_of_notMem hi, succ_nsmul, add_comm (f i)]
    exact add_mem_add ih (hf i)

/-- A collision of halves I,J gives halves I,Jᶜ with a shared position.
Replace the shared entry in each half by a decomposition of its double. -/
theorem ordered_staircase {C : Finset G} {D h : ℕ}
    (hd : ∀ x ∈ C, D ≤ (firsts C (x+x)).card)
    {t : G} (ht : t ∈ h • C + h • C) :
    min (Nat.centralBinom h) D ≤ (firsts (h • C) t).card := by
  rw [← add_nsmul, ← two_mul] at ht
  obtain ⟨g, hg⟩ := mem_nsmul.mp ht
  let f : Fin (2*h) → G := fun i => g i
  have hf : ∀ i, f i ∈ C := fun i => (g i).property
  have total : ∑ i, f i = t := by rwa [Fin.sum_ofFn] at hg
  let S := powersetCard h (univ : Finset (Fin (2*h)))
  have halves (I : Finset (Fin (2*h))) (hi : I ∈ S) :
      I.card = h ∧ Iᶜ.card = h ∧ (∑ i ∈ I, f i) + ∑ i ∈ Iᶜ, f i = t := by
    have ci := (mem_powersetCard.mp hi).2
    exact ⟨ci, by rw [card_compl, Fintype.card_fin, ci]; omega,
      (sum_add_sum_compl I f).trans total⟩
  have maps : Set.MapsTo (fun I => ∑ i ∈ I, f i) (↑S : Set (Finset _))
      ↑(firsts (h • C) t) := by
    intro I hi
    obtain ⟨ci, cc, e⟩ := halves I hi
    apply mem_filter.mpr
    rw [← e, add_sub_cancel_left]
    exact ⟨by simpa only [ci] using sum_in I f hf, by simpa only [cc] using sum_in Iᶜ f hf⟩
  by_cases big : Nat.centralBinom h ≤ (firsts (h • C) t).card
  · exact le_trans (min_le_left _ _) big
  have small : (firsts (h • C) t).card < S.card := by
    simpa [S, card_powersetCard, Nat.centralBinom] using lt_of_not_ge big
  obtain ⟨I, hi, J, hj, ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to small maps
  obtain ⟨ci, _, _⟩ := halves I hi
  obtain ⟨cj, cc, e⟩ := halves J hj
  obtain ⟨i, ii, ij⟩ : ∃ i ∈ I, i ∉ J := by
    by_contra! no
    exact ne (eq_of_subset_of_card_le no (by omega))
  have ic := mem_compl.mpr ij
  let u := ∑ j ∈ I.erase i, f j
  let v := ∑ j ∈ Jᶜ.erase i, f j
  have split : u + f i + (v + f i) = t := by
    unfold u v
    rw [sum_erase_add _ _ ii, sum_erase_add _ _ ic, eq, e]
  have put (K : Finset (Fin (2*h))) (ki : i ∈ K) (ck : K.card = h)
      (x : G) (hx : x ∈ C) : (∑ j ∈ K.erase i, f j) + x ∈ h • C := by
    have ce : (K.erase i).card + 1 = h := (card_erase_add_one ki).trans ck
    have H := add_mem_add (sum_in (K.erase i) f hf) hx
    rwa [← succ_nsmul, ce] at H
  refine (min_le_right _ _).trans ((hd _ (hf i)).trans
    (card_le_card_of_injOn (fun y => u+y) ?_ (fun _ _ _ _ he => add_left_cancel he)))
  intro y hy
  obtain ⟨hy, hz⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨put I ii ci y hy, ?_⟩
  rw [show t - (u+y) = v + (f i + f i - y) by rw [← split]; abel]
  exact put _ ic cc _ hz

theorem sumset_reps {C : Finset G} {k h : ℕ} (bh : 2*k ≤ Nat.centralBinom h)
    (hd : ∀ x ∈ C, 2*k-1 ≤ (firsts C (x+x)).card) : KReps k (h • C) := by
  intro t ht
  have := (ordered_staircase hd ht).trans (ordered_le_twice _ _)
  omega

/-- Integer offsets of radius r reduced modulo p. -/
def box (p r : ℕ) : Finset (ZMod p) :=
  (Icc (-(r : ℤ)) r).image fun z : ℤ => (z : ZMod p)

lemma in_box {p r : ℕ} {z : ℤ} (hl : -(r : ℤ) ≤ z) (hr : z ≤ r) :
    (z : ZMod p) ∈ box p r := mem_image.mpr ⟨z, mem_Icc.mpr ⟨hl, hr⟩, rfl⟩

lemma card_box (p r : ℕ) : (box p r).card ≤ 2*r+1 := by
  apply card_image_le.trans
  rw [Int.card_Icc]
  omega

lemma box_lower {p m : ℕ} (hp : 2*m+1 ≤ p) : 2*m+1 ≤ (box p m).card := by
  unfold box
  rw [card_image_iff.mpr ?_, Int.card_Icc]
  · omega
  intro a ha b hb eq
  obtain ⟨ha₁, ha₂⟩ := mem_Icc.mp ha
  obtain ⟨hb₁, hb₂⟩ := mem_Icc.mp hb
  have dv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp eq
  have := Int.eq_zero_of_abs_lt_dvd dv (by rw [abs_lt]; constructor <;> omega)
  omega

/-- At each scale, insert the two signed centres. Their doubles differ from
the corresponding centres at the previous scale by at most one. -/
lemma centres (p L : ℕ) :
    ∃ B : Finset (ZMod p), B.card ≤ 2*L+1 ∧ 0 ∈ B ∧
      ((p / 2^L : ℕ) : ZMod p) ∈ B ∧ -((p / 2^L : ℕ) : ZMod p) ∈ B ∧
      ∀ z ∈ B, ∃ w ∈ B, z+z-w ∈ box p 1 := by
  have zero : (0 : ZMod p) ∈ box p 1 := by
    simpa using (in_box (p := p) (r := 1) (z := 0) (by decide) (by decide))
  induction L with
  | zero =>
    refine ⟨{0}, by simp, by simp, by simp, by simp, ?_⟩
    intro z hz
    obtain rfl := mem_singleton.mp hz
    exact ⟨0, by simp, by simpa using zero⟩
  | succ L ih =>
    obtain ⟨B, hb, h0, hq, hn, prev⟩ := ih
    let q := p / 2^L
    let x : ZMod p := ↑(q / 2)
    have hx : x+x-(q : ZMod p) ∈ box p 1 := by
      have h := in_box (p := p) (r := 1) (z := ↑(q/2 : ℕ) + ↑(q/2 : ℕ) - (q : ℤ))
        (by omega) (by omega)
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast] at h
      exact h
    have hy : -x + -x - -(q : ZMod p) ∈ box p 1 := by
      have h := in_box (p := p) (r := 1) (z := -↑(q/2 : ℕ) + -↑(q/2 : ℕ) - -(q : ℤ))
        (by omega) (by omega)
      simp only [Int.cast_sub, Int.cast_add, Int.cast_neg, Int.cast_natCast] at h
      exact h
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    refine ⟨insert x (insert (-x) B), ?_, by simp [h0], mem_insert_self ..,
      mem_insert_of_mem (mem_insert_self ..), ?_⟩
    · have := card_insert_le x (insert (-x) B)
      have := card_insert_le (-x) B
      omega
    intro z hz
    simp only [mem_insert] at hz
    rcases hz with rfl | rfl | hz
    · exact ⟨_, mem_insert_of_mem (mem_insert_of_mem hq), hx⟩
    · exact ⟨_, mem_insert_of_mem (mem_insert_of_mem hn), hy⟩
    · obtain ⟨w, hw, he⟩ := prev z hz
      exact ⟨w, mem_insert_of_mem (mem_insert_of_mem hw), he⟩

lemma translated_firsts {p m : ℕ} (hp : 2*m+1 ≤ p)
    {C : Finset (ZMod p)} {t : ZMod p} (w : ZMod p)
    (ok : ∀ v : ℤ, -(m : ℤ) ≤ v → v ≤ m → w+v ∈ C ∧ t-(w+v) ∈ C) :
    2*m+1 ≤ (firsts C t).card := by
  refine (box_lower hp).trans (card_le_card_of_injOn (fun y => w+y) ?_
    (fun _ _ _ _ e => add_left_cancel e))
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  exact mem_filter.mpr (ok v (mem_Icc.mp hv).1 (mem_Icc.mp hv).2)

lemma scale {p D : ℕ} (hd : 0 < D) (hp : D ≤ p) :
    ∃ L : ℕ, D ≤ p / 2^L ∧ p / 2^L < 2*D := by
  let L := Nat.log 2 (p / D)
  refine ⟨L, ?_, ?_⟩
  · have lo : 2^L ≤ p / D :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt (Nat.div_pos hp hd))
    rw [Nat.le_div_iff_mul_le (by positivity), mul_comm]
    exact (Nat.le_div_iff_mul_le hd).mp lo
  · have hi : p / D < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.div_lt_iff_lt_mul hd, pow_succ] at hi
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact hi.trans_eq (by ring)

/-- The dyadic core, together with a cover by translates of a single interval. -/
theorem core_cover {p m : ℕ} (hp : 2*m+1 ≤ p) :
    ∃ (C B : Finset (ZMod p)) (L : ℕ), 0 ∈ C ∧
      (∀ x ∈ C, 2*m+1 ≤ (firsts C (x+x)).card) ∧
      C ⊆ B + box p (5*m+1) ∧ B.card ≤ 2*L+1 ∧ (2*m+1)*2^L ≤ p := by
  obtain ⟨L, hlo, hhi⟩ := scale (by omega) hp
  let q := p / 2^L
  change 2*m+1 ≤ q at hlo
  change q < 2*(2*m+1) at hhi
  obtain ⟨B, hb, h0, hq, hn, prev⟩ := centres p L
  let C := box p (q+m) ∪ (B + box p m)
  have central {z : ℤ} (l : -(q : ℤ)-m ≤ z) (r : z ≤ (q : ℤ)+m) :
      (z : ZMod p) ∈ C := mem_union_left _ (in_box (by omega) (by omega))
  have side {z : ZMod p} (hz : z ∈ B) {u : ℤ} (l : -(m : ℤ) ≤ u) (r : u ≤ m) :
      z + u ∈ C := mem_union_right _ (add_mem_add hz (in_box l r))
  refine ⟨C, B, L, by simpa using (central (z := 0) (by omega) (by omega)), ?_, ?_, hb,
    (Nat.le_div_iff_mul_le (by positivity)).mp hlo⟩
  · intro x hx
    by_cases mid : x ∈ box p q
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp mid
      obtain ⟨al, ar⟩ := mem_Icc.mp ha
      apply translated_firsts hp (a : ZMod p)
      intro v vl vr
      rw [show (a : ZMod p) + a - (a + v) = ↑(a-v) by push_cast; abel, ← Int.cast_add]
      exact ⟨central (by omega) (by omega), central (by omega) (by omega)⟩
    have outer : x ∈ B + box p m := by
      rcases mem_union.mp hx with h | h
      · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
        obtain ⟨al, ar⟩ := mem_Icc.mp ha
        by_cases low : a < -(q : ℤ)
        · refine mem_add.mpr ⟨_, hn, _, in_box (z := a+q) (by omega) (by omega), ?_⟩
          change -(q : ZMod p) + ↑(a + (q : ℤ)) = _
          push_cast
          abel
        · have high : (q : ℤ) < a := lt_of_not_ge fun h => mid (in_box (by omega) h)
          refine mem_add.mpr ⟨_, hq, _, in_box (z := a-q) (by omega) (by omega), ?_⟩
          change (q : ZMod p) + ↑(a - (q : ℤ)) = _
          push_cast
          abel
      · exact h
    obtain ⟨z, hz, u', hu', rfl⟩ := mem_add.mp outer
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hu'
    obtain ⟨ul, ur⟩ := mem_Icc.mp hu
    obtain ⟨w, hw, he⟩ := prev z hz
    obtain ⟨e, he, ee⟩ := mem_image.mp he
    obtain ⟨el, er⟩ := mem_Icc.mp he
    apply translated_firsts hp w
    intro v vl vr
    refine ⟨side hw vl vr, ?_⟩
    rw [show z + (u : ZMod p) + (z + u) - (w + v) = ↑(e + u + u - v) by
          push_cast; rw [ee]; abel]
    exact central (by omega) (by omega)
  · intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp h
      obtain ⟨al, ar⟩ := mem_Icc.mp ha
      exact mem_add.mpr ⟨_, h0, _, in_box (z := a) (by omega) (by omega), zero_add _⟩
    · obtain ⟨z, hz, y, hy, rfl⟩ := mem_add.mp h
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hy
      obtain ⟨al, ar⟩ := mem_Icc.mp ha
      exact add_mem_add hz (in_box (by omega) (by omega))

end ThreeReps
