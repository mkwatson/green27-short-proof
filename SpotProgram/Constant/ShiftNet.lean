module

public import SpotProgram.Constant.NetTable
public import SpotProgram.Constant.ScaleWindow
public import SpotProgram.Constant.ScoreNet
public import SpotProgram.Constant.ColorScale

@[expose] public section

/-!
# A net in the space of differences

The incidence graph used to cover the centers is determined by S and the
error set alone. In particular it is independent of the row witnesses.
The same vertex cover number both sets the radius and buys the endpoints.
-/
namespace Green27.Constant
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

def need (n t j : ℕ) := 2^j * K n^2 / (2*t)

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

theorem near_anti (d : First A n) (t : ℕ) (j k : ℕ) (hle : j ≤ k) (i : d.p.S) :
    near d t k i ⊆ near d t j i :=
  fun _ h => mem_filter.mpr ⟨mem_univ _,shifts_anti d t hle (mem_filter.mp h).2⟩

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
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 2*t)).mpr ?_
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
    ((names j).card : ℝ) ≤ (1/64) * (density (K n) t * ((2:ℝ)^j)^3)
  bill : (∑ j ∈ Ico J (top n), ((names j).card:ℝ) / (8:ℝ)^j) ≤ (1/64)*density (K n) t
  forms : ∀ i ∈ d.I ∪ d.roots, i.val ∈ X ∨
    ∃ j ∈ Ico J (top n), ∃ b ∈ names j, i.val-b ∈ 2 • shifts d t j
  source : StageSource d t J X

end Atlas
end
end Green27.Constant
