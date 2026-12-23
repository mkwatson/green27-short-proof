module

public import SpotProgram.PairWeights.Exit
public import SpotProgram.PairWeights.ColorRows
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Packing outside a union of balls

At resolution E we count separated names outside the enlarged balls of
levels up to j. All names are available at every resolution. No partition
of A or association of its points with particular names is needed.
-/
namespace Green27.PairWeights.Radius
open Finset
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

structure Base (G : Type*) [AddCommGroup G] [DecidableEq G] where
  W : Finset G
  F : ℕ → Finset G
  Z : ℕ → Finset G
  names : ∀ i, F i ⊆ W
  bottom : F 0 = {0}
  pad : ∀ i, 0 ∈ Z i
  sym : ∀ i, -Z i = Z i
  anti : Antitone Z

variable {d : Base G} {A E R T U : Finset G} {j : ℕ} {x y z : G}

def ball (A E : Finset G) (x : G) := A.filter (fun y => y-x ∈ E)

def Near (d : Base G) (j : ℕ) (E : Finset G) (x : G) :=
  ∃ i ≤ j, ∃ z ∈ d.F i, x-z ∈ E + 2 • d.Z i

lemma Near.mono (h : Near d j E x) (hp : E ⊆ R) : Near d j R x := by
  obtain ⟨i,hi,z,hz,h⟩ := h
  exact ⟨i,hi,z,hz,add_subset_add hp (Subset.refl _) h⟩

lemma Near.move (h : Near d j E y) (hr : x-y ∈ R) : Near d j (R+E) x := by
  obtain ⟨i,hi,z,hz,h⟩ := h
  refine ⟨i,hi,z,hz,?_⟩
  rw [add_assoc,← sub_add_sub_cancel x y z]
  exact add_mem_add hr h

structure Pack (d : Base G) (j : ℕ) (E T : Finset G) : Prop where
  sub : T ⊆ d.W
  out : ∀ x ∈ T, ¬ Near d j E x
  apart : ∀ x ∈ T, ∀ y ∈ T, x-y ∈ E → x=y

def families (d : Base G) (j : ℕ) (E : Finset G) :=
  d.W.powerset.filter (Pack d j E)

def packing (d : Base G) (j : ℕ) (E : Finset G) := (families d j E).sup card

lemma Pack.bound (h : Pack d j E T) : T.card ≤ packing d j E :=
  le_sup (f:=card) (show T ∈ families d j E from mem_filter.mpr ⟨mem_powerset.mpr h.sub,h⟩)

lemma largest (d : Base G) (j : ℕ) (E : Finset G) :
    ∃ T, Pack d j E T ∧ T.card = packing d j E := by
  have h : (families d j E).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    exact ⟨empty_subset _,by simp,by simp⟩
  obtain ⟨T,hT,he⟩ := exists_mem_eq_sup _ h card
  exact ⟨T,(mem_filter.mp hT).2,he.symm⟩

lemma Pack.net (h : Pack d j E T) (he : T.card = packing d j E) (hs : -E = E)
    (hx : x ∈ d.W) (hn : ¬ Near d j E x) (hz : 0 ∈ E) :
    ∃ y ∈ T, x-y ∈ E := by
  by_contra! hbad
  have hm : x ∉ T := fun hx => hbad x hx (by simpa using hz)
  have hp : Pack d j E (insert x T) := by
    refine ⟨insert_subset hx h.sub,fun a ha => ?_,?_⟩
    · rcases mem_insert.mp ha with rfl|ha
      · exact hn
      exact h.out _ ha
    intro a ha b hb hab
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · rfl
    · exact (hbad _ hb' hab).elim
    · exact (hbad _ ha' (by simpa only [hs,neg_sub] using neg_mem_neg hab)).elim
    exact h.apart _ ha' _ hb' hab
  have := hp.bound
  rw [card_insert_of_notMem hm,he] at this
  omega

structure Layer (d : Base G) (A : Finset G) (j : ℕ) (E : Finset G) : Prop where
  zero : 0 ∈ E
  sym : -E = E
  inside : d.W ⊆ A
  spans : ∀ a ∈ A, (∃ x ∈ d.W, a-x ∈ E) ∨ ∃ i ≤ j, ∃ z ∈ d.F i, a-z ∈ d.Z i

lemma Layer.mono (h : Layer d A j E) (he : E ⊆ R) (hr : -R = R) : Layer d A j R :=
  ⟨he h.zero,hr,h.inside,fun _ ha => (h.spans _ ha).imp_left
    fun ⟨x,hx,h⟩ => ⟨x,hx,he h⟩⟩

def Center (d : Base G) (j : ℕ) (R T : Finset G) (x : G) :=
  x ∈ d.W ∧ (x ∈ T ∨ Near d j R x)

structure View (d : Base G) (A : Finset G) (j : ℕ) (R T : Finset G) : Prop where
  zero : 0 ∈ R
  sym : -R = R
  spans : ∀ y ∈ A, (∃ x, Center d j R T x ∧ y-x ∈ R) ∨
    ∃ i ≤ j, ∃ z ∈ d.F i, y-z ∈ d.Z i

lemma Layer.view (h : Layer d A j E) (hp : Pack d j E T) (ht : T.card = packing d j E) :
    View d A j (2 • E) T := by
  refine ⟨zero_mem_nsmul h.zero,by rw [← neg_nsmul,h.sym],fun a ha => ?_⟩
  have hsub : E ⊆ 2 • E := by rw [two_nsmul]; exact subset_add_left _ h.zero
  rcases h.spans _ ha with ⟨x,hx,he⟩|hl
  · left
    by_cases hn : Near d j E x
    · exact ⟨x,⟨hx,.inr (hn.mono hsub)⟩,hsub he⟩
    obtain ⟨y,hy,hy'⟩ := hp.net ht h.sym hx hn h.zero
    refine ⟨y,⟨hp.sub hy,.inl hy⟩,?_⟩
    rw [two_nsmul,← sub_add_sub_cancel a x y]
    exact add_mem_add he hy'
  exact .inr hl

/-- Removing one level from the excluded region can add at most one
separated point per newly available ball. -/
lemma change_level (h : Layer d A (j+1) E) :
    let R := 2 • (E + 2 • d.Z (j+1))
    Layer d A j R ∧ packing d j R ≤ packing d (j+1) E + (d.F (j+1)).card := by
  let Z := d.Z (j+1)
  let R := 2 • (E + 2 • Z)
  have hz : 0 ∈ Z := d.pad _
  have h0 : 0 ∈ E + 2 • Z := by simpa using add_mem_add h.zero (zero_mem_nsmul (n:=2) hz)
  have hsub : E + 2 • Z ⊆ R := by
    rw [show R = (E + 2 • Z) + (E + 2 • Z) from two_nsmul _]
    exact subset_add_left _ h0
  have he : E ⊆ R := (subset_add_left _ (zero_mem_nsmul hz)).trans hsub
  constructor
  · refine ⟨he h.zero,by rw [← neg_nsmul,neg_add,← neg_nsmul,h.sym,d.sym],h.inside,fun a ha => ?_⟩
    rcases h.spans a ha with ⟨x,hx,hx'⟩|⟨i,hi,z,hz',hmem⟩
    · exact .inl ⟨x,hx,he hx'⟩
    rcases hi.eq_or_lt with rfl|hi
    · refine .inl ⟨z,d.names _ hz',hsub (subset_add_right _ h.zero ?_)⟩
      rw [two_nsmul]
      exact subset_add_left _ hz hmem
    exact .inr ⟨i,by omega,z,hz',hmem⟩
  obtain ⟨U,hu,hu'⟩ := largest d j R
  let B := U.filter (Near d (j+1) E)
  have keep : Pack d (j+1) E (U \ B) := by
    refine ⟨sdiff_subset.trans hu.sub,fun x hx hn => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩),?_⟩
    exact fun x hx y hy he' => hu.apart _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 (he he')
  have each (x : G) (hx : x ∈ B) : ∃ z ∈ d.F (j+1), x-z ∈ E + 2 • Z := by
    obtain ⟨hu',i,hi,z,hz',he'⟩ := mem_filter.mp hx
    rcases hi.eq_or_lt with rfl|hi
    · exact ⟨z,hz',he'⟩
    exact (hu.out x hu' (Near.mono ⟨i,by omega,z,hz',he'⟩ he)).elim
  choose! f hf ha using each
  have hb : B.card ≤ (d.F (j+1)).card := by
    apply card_le_card_of_injOn f hf
    intro x hx y hy eq
    have h1 := ha x hx
    rw [eq] at h1
    apply hu.apart _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1
    have h2 : -(y-f y) ∈ E + 2 • Z := by
      have hn : -Z = Z := d.sym _
      simpa only [neg_add,← neg_nsmul,hn,h.sym] using neg_mem_neg (ha y hy)
    rw [show x-y = (x-f y) + -(y-f y) by abel]
    change _ ∈ 2 • (E + 2 • Z)
    rw [two_nsmul]
    exact add_mem_add h1 h2
  have hle := keep.bound
  have hpart : (U \ B).card + B.card = U.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  change packing d j R ≤ _
  omega

end
end Green27.PairWeights.Radius
