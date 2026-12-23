module

public import SpotProgram.Statement
public import SpotProgram.PairWeights.SumCounts
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.WellFounded
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Push
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section

open Green27 (NoUniqueSums m)

/-! A saturation argument for minimal sets. No prime or finiteness assumption
on the ambient group, and no sumset profile. -/
namespace Green27.PairWeights.Dual
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] {A : Finset G}

def Minimal (A : Finset G) : Prop :=
  A.Nonempty ∧ NoUniqueSums A ∧ ∀ X ⊂ A, X.Nonempty → ¬ NoUniqueSums X

def Period (A : Finset G) (M : ℕ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∃ q : ℕ, 0 < q ∧ q ≤ M ∧ q • (x-y) = 0

theorem extract (hn : A.Nonempty) (ha : NoUniqueSums A) :
    ∃ X ⊆ A, Minimal X := by
  classical
  let family : Set (Finset G) := {X | X ⊆ A ∧ X.Nonempty ∧ NoUniqueSums X}
  obtain ⟨X,⟨hx,h₁,h₂⟩,hm⟩ := Finset.isWellFounded_ssubset.has_min family
    ⟨A,Subset.rfl,hn,ha⟩
  exact ⟨X,hx,h₁,h₂,fun Y hy hne hY => hm Y ⟨hy.1.trans hx,hne,hY⟩ hy⟩

theorem Period.mono {M N : ℕ} {B : Finset G} (hp : Period A M) (hab : A ⊆ B)
    (hm : M ≤ N) : Period B N := by
  obtain ⟨x,hx,y,hy,ne,q,pos,le,h⟩ := hp
  exact ⟨x,hab hx,y,hab hy,ne,q,pos,le.trans hm,h⟩

theorem different (hn : A.Nonempty) (ha : NoUniqueSums A) :
    ∃ a ∈ A, ∃ b ∈ A, a ≠ b := by
  obtain ⟨a,h⟩ := hn
  obtain ⟨b,hb,c,_,eq,ne⟩ := ha a h a h
  exact ⟨a,h,b,hb,fun e => ne (.inl ⟨e,add_left_cancel (by simpa only [e] using eq)⟩)⟩

variable [DecidableEq G]

/-- All possible individual summands of a word of length t+1. -/
def letters (A : Finset G) (t : ℕ) (z : G) :=
  A.filter fun a => z-a ∈ t • A

private theorem possible {z : G} {t : ℕ} (hz : z ∈ (t+1) • A) :
    (letters A t z).Nonempty := by
  rw [succ_nsmul] at hz
  obtain ⟨x,hx,a,ha,rfl⟩ := mem_add.mp hz
  exact ⟨a,mem_filter.mpr ⟨ha,by simpa using hx⟩⟩

private theorem insert_letter {z a b : G} {t : ℕ} (ha : a ∈ A)
    (hb : b ∈ letters A t (z-a)) : b ∈ letters A (t+1) z := by
  obtain ⟨h,h'⟩ := mem_filter.mp hb
  apply mem_filter.mpr
  refine ⟨h,?_⟩
  rw [succ_nsmul,show z-b = z-a-b+a by abel]
  exact add_mem_add h' ha

/-- If a word misses a letter, deleting one summand can be made to
strictly shrink its set of possible summands. This is the one-letter
slice argument. Minimality is for unordered sums, including doubles. -/
theorem shrink (hm : Minimal A) {z : G} {t : ℕ} (hz : z ∈ (t+1+1) • A)
    (h : letters A (t+1) z ≠ A) :
    ∃ a ∈ letters A (t+1) z, letters A t (z-a) ⊂ letters A (t+1) z := by
  let X := letters A (t+1) z
  have sub : X ⊆ A := filter_subset _ _
  have bad := hm.2.2 X (Finset.ssubset_iff_subset_ne.mpr ⟨sub,h⟩) (possible hz)
  unfold NoUniqueSums at bad
  obtain ⟨a,ha⟩ := not_forall.mp bad
  obtain ⟨ha,fail⟩ := not_imp.mp ha
  obtain ⟨b,hb⟩ := not_forall.mp fail
  obtain ⟨hb,fail⟩ := not_imp.mp hb
  refine ⟨a,ha,fun _ hx => insert_letter (sub ha) hx,fun back => ?_⟩
  have both : z-a-b ∈ t • A := (mem_filter.mp (back hb)).2
  obtain ⟨c,hc,d,hd,e,ne⟩ := hm.2.1 _ (sub ha) _ (sub hb)
  rw [sub_sub,e] at both
  apply fail
  refine ⟨c,mem_filter.mpr ⟨hc,?_⟩,d,mem_filter.mpr ⟨hd,?_⟩,e,ne⟩
  · rw [succ_nsmul,show z-c = z-(c+d)+d by abel]
    exact add_mem_add both hd
  · rw [succ_nsmul,show z-d = z-(c+d)+c by abel]
    exact add_mem_add both hc

theorem letters_bound (hm : Minimal A) {t : ℕ} {z : G} (hz : z ∈ (t+1) • A)
    (h : letters A t z ≠ A) : t+1 ≤ (letters A t z).card := by
  induction t generalizing z with
  | zero => exact card_pos.mpr (possible hz)
  | succ t ih =>
    obtain ⟨a,ha,smaller⟩ := shrink hm hz h
    have miss : letters A t (z-a) ≠ A := by
      intro eq
      exact smaller.2 (by rw [eq]; exact filter_subset _ _)
    exact Nat.succ_le_of_lt ((ih (mem_filter.mp ha).2 miss).trans_lt
      (card_lt_card smaller))

/-- From length |A| on, every word admits every first letter. -/
theorem all_letters (hm : Minimal A) {m : ℕ} (h : A.card ≤ m)
    {z a : G} (hz : z ∈ m • A) (ha : a ∈ A) : z-a ∈ (m-1) • A := by
  cases m with
  | zero => exact False.elim ((card_pos.mpr hm.1).not_ge h)
  | succ t =>
    have eq : letters A t z = A := by
      by_contra miss
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨show letters A t z ⊆ A from filter_subset _ _,miss⟩)
      exact lt.not_ge (h.trans (letters_bound hm hz miss))
    exact (mem_filter.mp (show a ∈ letters A t z by rw [eq]; exact ha)).2

theorem stable (hm : Minimal A) {m : ℕ} (h : A.card ≤ m)
    {a b z : G} (ha : a ∈ A) (hb : b ∈ A) (hz : z ∈ m • A) (j : ℕ) :
    z+j • (a-b) ∈ m • A := by
  induction j with
  | zero => simpa using hz
  | succ j ih =>
    have step := add_mem_add (all_letters hm h ih hb) ha
    have pos : 1 ≤ m := (card_pos.mpr hm.1).trans_le h
    rw [← succ_nsmul, Nat.sub_add_cancel pos] at step
    rw [succ_nsmul, ← add_assoc, show z+j • (a-b)+(a-b) = z+j • (a-b)-b+a by abel]
    exact step

omit [DecidableEq G] in
/-- A finite orbit, without requiring the ambient group to be finite. -/
theorem of_orbit {S : Finset G} {z d : G} (h : ∀ i : ℕ, z+i • d ∈ S) :
    ∃ q : ℕ, 0 < q ∧ q ≤ S.card ∧ q • d = 0 := by
  let f (i : Fin (S.card+1)) : S := ⟨z+i.val • d,h _⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have ordered (i j : Fin (S.card+1)) (lt : i < j) (e : f i = f j) :
      ∃ q : ℕ, 0 < q ∧ q ≤ S.card ∧ q • d = 0 := by
    have hi : i.val < j.val := lt
    have he : i.val • d = j.val • d := add_left_cancel (congrArg Subtype.val e)
    refine ⟨j.val-i.val,by omega,by omega,?_⟩
    apply add_right_cancel (b := i.val • d)
    rw [← add_nsmul, Nat.sub_add_cancel hi.le, he, zero_add]
  exact (lt_or_gt_of_ne ne).elim (fun hlt => ordered _ _ hlt eq) (fun hlt => ordered _ _ hlt eq.symm)

/-- Elementary exponential fallback for every minimal core. -/
theorem elementary (hm : Minimal A) : Period A (4^A.card) := by
  obtain ⟨a,ha,b,hb,ne⟩ := different hm.1 hm.2.1
  obtain ⟨z,hz⟩ := Nonempty.nsmul (n := A.card) hm.1
  obtain ⟨q,hq,le,hkill⟩ := of_orbit (stable hm le_rfl ha hb hz)
  refine ⟨a,ha,b,hb,ne,q,hq,le.trans ?_,hkill⟩
  calc
    (A.card • A).card ≤ (A.card + A.card).choose A.card := card_nsmul_le_choose _ _
    _ ≤ 2^(A.card + A.card) := Nat.choose_le_two_pow _ _
    _ = 4^A.card := by rw [← two_mul, pow_mul]; rfl

end Green27.PairWeights.Dual
