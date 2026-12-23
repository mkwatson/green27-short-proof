module

public import SpotProgram.ShortProof.Centers

@[expose] public section

namespace Green27.ShortProof.Radius
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section

section
/-!
# Packing outside a union of balls

At resolution E we count separated names outside the enlarged balls of
levels up to j. All names are available at every resolution. No partition
of A or association of its points with particular names is needed.
-/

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

section
/-! A rectangle exit provides a mark that works with either endpoint.
A marked name either approaches the excluded region or another packing point. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {d : Base G} {A E T P Q : Finset G} {j : ℕ} {x y z w u v : G}

def links (E P : Finset G) := 4 • E + 2 • signed P

lemma links_sym (he : -E = E) (P : Finset G) : -links E P = links E P := by
  rw [links,neg_add,← neg_nsmul,← neg_nsmul,he,Color.symm]

lemma links_zero (he : 0 ∈ E) (P : Finset G) : 0 ∈ links E P := by
  simpa [links] using add_mem_add (zero_mem_nsmul (n:=4) he)
    (zero_mem_nsmul (n:=2) (Color.signed_zero P))

lemma links_basic (h : x ∈ 4 • E) (P : Finset G) : x ∈ links E P :=
  subset_add_left _ (zero_mem_nsmul (Color.signed_zero P)) h

def Hit (d : Base G) (j : ℕ) (E T P : Finset G) (x : G) :=
  Near d j (E + links E P) x ∨ ∃ y ∈ T, y ≠ x ∧ x-y ∈ links E P

lemma signed_mono (h : P ⊆ Q) : signed P ⊆ signed Q :=
  insert_subset_insert _ (union_subset_union h (neg_subset_neg h))

lemma hit (hz : Center d j E T z) (hne : z ≠ u)
    (he : u-z ∈ links E P) : Hit d j E T P u := by
  rcases hz.2 with ht|hn
  · exact .inr ⟨z,ht,hne,he⟩
  left
  rw [add_comm]
  exact hn.move he

def Offer (d : Base G) (j : ℕ) (E T : Finset G) (u v : G) :=
  ∃ w ∈ d.W, ∀ P : Finset G, w ∈ P →
    (u ∈ P → Hit d j E T P v) ∧ (v ∈ P → Hit d j E T P u)

lemma marked (hx : x ∈ P) (hy : y ∈ P) : x-y ∈ 2 • signed P := by
  rw [two_nsmul,sub_eq_add_neg]
  exact add_mem_add (Color.mem_signed hx) (Color.symm P ▸ neg_mem_neg (Color.mem_signed hy))

lemma ordinary (h : View d A j E T) (hu : ¬Hit d j E T ∅ u)
    (hv : ¬Hit d j E T ∅ v) (hx : x ∈ ball A E u) (hy : y ∈ ball A E v)
    (hz : z ∈ A) (hw : w ∈ A) (hs : x+y = z+w)
    (hout : ¬((z ∈ ball A E u ∧ w ∈ ball A E v) ∨ (w ∈ ball A E u ∧ z ∈ ball A E v)))
    {a b : G} (ha : Center d j E T a) (he : z-a ∈ E)
    (hb : Center d j E T b) (hf : w-b ∈ E) : Offer d j E T u v := by
  have hl : u+v-(a+b) ∈ 4 • E := by
    rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul]
    convert add_mem_add (add_mem_add he hf)
      (add_mem_add (h.sym ▸ neg_mem_neg (mem_filter.mp hx).2)
        (h.sym ▸ neg_mem_neg (mem_filter.mp hy).2) : -(x-u) + -(y-v) ∈ E+E) using 1
    calc
      _ = u+v-(a+b)-(x+y)+(z+w) := by rw [hs]; abel
      _ = _ := by abel
  have hu' : a ≠ u := by
    rintro rfl
    have hn : b ≠ v := fun h' => hout (.inl
      ⟨mem_filter.mpr ⟨hz,he⟩,mem_filter.mpr ⟨hw,h' ▸ hf⟩⟩)
    rw [add_sub_add_left_eq_sub] at hl
    exact hv (hit hb hn (links_basic hl ∅))
  have hv' : a ≠ v := by
    rintro rfl
    have hn : b ≠ u := fun h' => hout (.inr
      ⟨mem_filter.mpr ⟨hw,h' ▸ hf⟩,mem_filter.mpr ⟨hz,he⟩⟩)
    rw [add_comm u a,add_sub_add_left_eq_sub] at hl
    exact hu (hit hb hn (links_basic hl ∅))
  refine ⟨b,hb.1,fun P hp => ⟨fun hm => hit ha hv' ?_,fun hm => hit ha hu' ?_⟩⟩
  · unfold links
    convert add_mem_add hl (marked hp hm) using 1
    abel
  · unfold links
    convert add_mem_add hl (marked hp hm) using 1
    abel

lemma lower (h : View d A j E T) (hx : x ∈ ball A E u) (hy : y ∈ ball A E v)
    (hs : x+y = z+w) {i : ℕ} (hi : i ≤ j)
    {a b : G} (ha : a ∈ d.F i) (he : z-a ∈ d.Z i)
    (hb : b ∈ d.W) (hf : w-b ∈ E + d.Z i) : Offer d j E T u v := by
  obtain ⟨m,hm,n,hn,heq⟩ := mem_add.mp hf
  have hl : u+v-(a+b) ∈ 4 • E + 2 • d.Z i := by
    rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul,two_nsmul]
    have h₁ : -(x-u) ∈ E := h.sym ▸ neg_mem_neg (mem_filter.mp hx).2
    have h₂ : -(y-v) ∈ E := h.sym ▸ neg_mem_neg (mem_filter.mp hy).2
    convert add_mem_add (add_mem_add (add_mem_add hm h.zero) (add_mem_add h₁ h₂))
      (add_mem_add he hn) using 1
    calc
      _ = u+v-(a+b)-(x+y)+(z+w) := by rw [hs]; abel
      _ = _ := by rw [sub_eq_iff_eq_add.mp heq.symm]; abel
  refine ⟨b,hb,fun P hp => ⟨fun hm' => .inl ⟨i,hi,a,ha,?_⟩,fun hm' => .inl ⟨i,hi,a,ha,?_⟩⟩⟩
  all_goals
    refine add_subset_add (subset_add_right _ h.zero) (Subset.refl _) ?_
    rw [links,add_right_comm]
    convert add_mem_add hl (marked hp hm') using 1
    abel

lemma pair (h : View d A j E T) (ha : HasExit A (ball A E u) (ball A E v))
    (hu : ¬Hit d j E T ∅ u) (hv : ¬Hit d j E T ∅ v) :
    Offer d j E T u v := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,he,hout⟩ := ha
  rcases h.spans z hz with ⟨a,ha',hz'⟩|⟨i,hi,a,ha',hz'⟩ <;>
    rcases h.spans w hw with ⟨b,hb',hw'⟩|⟨l,hl,b,hb',hw'⟩
  · exact ordinary h hu hv hx hy hz hw he hout ha' hz' hb' hw'
  · exact lower h hx hy (he.trans (add_comm _ _)) hl hb' hw' ha'.1
      (subset_add_left _ (d.pad l) hz')
  · exact lower h hx hy he hi ha' hz' hb'.1 (subset_add_left _ (d.pad i) hw')
  · rcases le_total i l with hil|hli
    · exact lower h hx hy he hi ha' hz' (d.names _ hb')
        (subset_add_right _ h.zero (d.anti hil hw'))
    · exact lower h hx hy (he.trans (add_comm _ _)) hl hb' hw' (d.names _ ha')
        (subset_add_right _ h.zero (d.anti hli hz'))

end

section
/-! The loss in the packing number is measured by disjoint clusters.
A singleton cluster must consist of an unmarked, isolated point. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {d : Base G} {A E R T U P X : Finset G} {j k c r : ℕ}

lemma contacts (h : View d A j R T) (hT : T ⊆ d.W) (ha : d.W ⊆ A)
    (hk : 0 < k) (hc : A.card ≤ c*k) (hex : Escapes A k)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) :
    ∃ P : Finset G, P.card ≤ 64*r ∧ ∃ X ⊆ T, T.card-c ≤ 8*X.card ∧
      ∀ i ∈ X, Hit d j R T P i := by
  let Q := ball A R
  let C := T.filter (Hit d j R T ∅)
  let U := T \ C
  have hu : U ⊆ T := sdiff_subset
  have miss (x : G) (hx : x ∈ U) : ¬ Hit d j R T ∅ x :=
    fun h' => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hu hx,h'⟩)
  by_cases enough : T.card-c ≤ 8*C.card
  · exact ⟨∅,by simp,C,filter_subset _ _,enough,fun _ hi => (mem_filter.mp hi).2⟩
  have hd : (U : Set G).PairwiseDisjoint Q := by
    intro x hx y hy hxy
    apply disjoint_left.mpr
    intro a hax hay
    apply miss x hx
    refine .inr ⟨y,hu hy,Ne.symm hxy,links_basic ?_ _⟩
    have hn : -(a-x) ∈ R := h.sym ▸ neg_mem_neg (mem_filter.mp hax).2
    have hv := add_mem_add hn (mem_filter.mp hay).2
    rw [show -(a-x)+(a-y) = x-y by abel,← two_nsmul] at hv
    exact nsmul_subset_nsmul (Subset.refl _) h.zero (by decide : 2 ≤ (4:ℕ)) hv
  let L := U.filter fun x => k ≤ (Q x).card
  let B := U \ L
  have hl : L ⊆ U := filter_subset _ _
  have hb : B ⊆ U := sdiff_subset
  have hL : L.card ≤ c := by
    have hdl : (L : Set G).PairwiseDisjoint Q := fun _ hi _ hj hn => hd (hl hi) (hl hj) hn
    apply Nat.le_of_mul_le_mul_right _ hk
    calc
      _ = ∑ _ ∈ L, k := by simp [mul_comm]
      _ ≤ ∑ x ∈ L, (Q x).card := sum_le_sum fun x hx => (mem_filter.mp hx).2
      _ ≤ c*k := by
        rw [← card_biUnion hdl]
        exact (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)).trans hc
  have hU : U.card + C.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hB : B.card + L.card = U.card := card_sdiff_add_card_eq_card hl
  have hs (x : G) (hx : x ∈ B) : Q x ⊆ A ∧ (Q x).Nonempty ∧ (Q x).card < k :=
    ⟨filter_subset _ _,⟨x,mem_filter.mpr ⟨ha (hT (hu (hb hx))),by simpa using h.zero⟩⟩,
      lt_of_not_ge fun hv => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hb hx,hv⟩)⟩
  have valid (x : G) (hx : x ∈ B) :
      ∀ y ∈ B, Offer d j R T x y := by
    intro y hy
    obtain ⟨hsub,hn,hsmall⟩ := hs x hx
    obtain ⟨hsub',hn',hsmall'⟩ := hs y hy
    exact pair h (hex _ hsub _ hsub' hn hn' hsmall hsmall') (miss x (hb hx)) (miss y (hb hy))
  obtain ⟨P,_,hp,X,hX,hx,hh⟩ := score_pins d.W B r hr hw (hb.trans (hu.trans hT))
    (Hit d j R T) valid
  exact ⟨P,by omega,X,hX.trans (hb.trans hu),by omega,hh⟩

def zoom (E P : Finset G) := 2 • (2 • E + links (2 • E) P)

/-- Compare two packing numbers directly. Every coarse point has a nonempty
cluster in T, and a hit at the nearest point forces a second member. -/
lemma contract (h : Layer d A j E) (hp : Pack d j E T) (ht : T.card = packing d j E)
    (hx : X ⊆ T) (hh : ∀ i ∈ X, Hit d j (2 • E) T P i) :
    Layer d A j (zoom E P) ∧ 2*packing d j (zoom E P) + X.card ≤ 2*T.card := by
  let R := 2 • E + links (2 • E) P
  have hz : 0 ∈ links (2 • E) P := links_zero (zero_mem_nsmul h.zero) _
  have h0 : 0 ∈ R := by simpa using add_mem_add (zero_mem_nsmul (n:=2) h.zero) hz
  have hr : -R = R := by
    have h2 : -(2 • E : Finset G) = 2 • E := by rw [← neg_nsmul,h.sym]
    unfold R
    rw [neg_add,links_sym h2,h2]
  have he : E ⊆ R := by
    apply Subset.trans _ (subset_add_left _ hz)
    rw [two_nsmul]
    exact subset_add_left _ h.zero
  have hb : R ⊆ zoom E P := by
    change R ⊆ 2 • R
    rw [two_nsmul]
    exact subset_add_left _ h0
  obtain ⟨U,hu,hu'⟩ := largest d j (zoom E P)
  refine ⟨h.mono (he.trans hb) (by change -(2 • R : Finset G) = 2 • R; rw [← neg_nsmul,hr]),?_⟩
  rw [← hu']
  apply cluster_count (U:=U) id hr hx hu.apart
  intro u hu'
  have hn : ¬Near d j E u := fun ha => hu.out _ hu' (ha.mono (he.trans hb))
  obtain ⟨x,hx',he'⟩ := hp.net ht h.sym (hu.sub hu') hn h.zero
  refine ⟨x,hx',he he',fun hm => ?_⟩
  rcases hh _ hm with near|⟨y,hy,hne,hy'⟩
  · apply (hu.out _ hu' ?_).elim
    change Near d j (2 • R) u
    rw [two_nsmul]
    exact near.move (he he')
  refine ⟨y,hy,hne,?_⟩
  change u-y ∈ R
  rw [← sub_add_sub_cancel u x y]
  exact add_mem_add (by rw [two_nsmul]; exact subset_add_left _ h.zero he') hy'

/-- The excess over twice the allowed number of large balls contracts geometrically. -/
def excess (d : Base G) (j : ℕ) (E : Finset G) (c : ℕ) := packing d j E - 2*c

lemma step (h : Layer d A j E) (hk : 0 < k) (hc : A.card ≤ c*k) (ha : Escapes A k)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) :
    ∃ P : Finset G, P.card ≤ 64*r ∧ Layer d A j (zoom E P) ∧
      16*excess d j (zoom E P) c ≤ 15*excess d j E c := by
  obtain ⟨T,hp,ht⟩ := largest d j E
  obtain ⟨P,hP,X,hX,hb,hh⟩ := contacts (h.view hp ht) hp.sub h.inside hk hc ha hr hw
  obtain ⟨hnext,hdrop⟩ := contract h hp ht hX hh
  refine ⟨P,hP,hnext,?_⟩
  unfold excess
  omega

end

section
/-! A fixed number of comparisons discounts the packing number by 256.
The multiplier on the radius is also an absolute constant. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {d : Base G} {A E : Finset G} {j k c r : ℕ}

lemma inflate (he : 0 ∈ E) (P T : Finset G) :
    zoom E P + signed T ⊆ 32 • (E + signed (P ∪ T)) := by
  have hzoom : zoom E P = 20 • E + 4 • signed P := by
    rw [zoom,links,← add_assoc,← succ_nsmul',nsmul_add,← mul_nsmul,← mul_nsmul,← mul_nsmul]
  rw [hzoom,add_assoc,nsmul_add]
  have hs := signed_mono (show P ⊆ P ∪ T from subset_union_left)
  have ht := signed_mono (show T ⊆ P ∪ T from subset_union_right)
  refine add_subset_add (nsmul_subset_nsmul (Subset.refl _) he (by decide)) ?_
  refine (add_subset_add (nsmul_subset_nsmul_left hs) ht).trans ?_
  rw [← succ_nsmul]
  exact nsmul_subset_nsmul (Subset.refl _) (Color.signed_zero _) (by decide)

lemma run (hk : 0 < k) (hc : A.card ≤ c*k) (ha : Escapes A k)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) (m : ℕ) (h : Layer d A j E) :
    ∃ P U : Finset G, Layer d A j U ∧ P.card ≤ m*(64*r) ∧
      16^m * excess d j U c ≤ 15^m * excess d j E c ∧
      ∀ T : Finset G, U + signed T ⊆ (2^(5*m)) • (E + signed (P ∪ T)) := by
  induction m generalizing E with
  | zero => exact ⟨∅,E,h,by simp,by simp,fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨P,hp,hz,hstep⟩ := step h hk hc ha hr hw
    obtain ⟨Q,U,hu,hq,hle,hb⟩ := ih hz
    refine ⟨P ∪ Q,U,hu,?_,?_,?_⟩
    · rw [Nat.succ_mul]
      have := card_union_le P Q
      omega
    · rw [pow_succ',pow_succ]
      calc
        _ = 16 * (16^m * excess d j U c) := by ring
        _ ≤ 16 * (15^m * excess d j (zoom E P) c) := Nat.mul_le_mul_left _ hle
        _ = 15^m * (16 * excess d j (zoom E P) c) := by ring
        _ ≤ 15^m * (15 * excess d j E c) := Nat.mul_le_mul_left _ hstep
        _ = _ := by ring
    · intro T
      rw [union_assoc,show 5*(m+1) = 5+5*m by omega,pow_add,
        show (2:ℕ)^5 = 32 by decide,mul_nsmul]
      exact (hb T).trans (nsmul_subset_nsmul_left (inflate h.zero P (Q ∪ T)))

def power (m : ℕ) := 2^(2+5*m)

lemma combine (m : ℕ) (P Z : Finset G) (he : 0 ∈ E) :
    (2^(5*m)) • (2 • (E + 2 • Z) + signed P) ⊆ power m • ((E + signed P) + Z) := by
  rw [power,pow_add,show (2:ℕ)^2 = 4 by decide,mul_nsmul]
  refine nsmul_subset_nsmul_left ?_
  rw [nsmul_add,← mul_nsmul,nsmul_add,nsmul_add,add_right_comm]
  refine add_subset_add (add_subset_add ?_ ?_) (Subset.refl _)
  · exact nsmul_subset_nsmul (Subset.refl _) he (by decide)
  · exact (one_nsmul _).symm.le.trans
      (nsmul_subset_nsmul (Subset.refl _) (Color.signed_zero _) (by decide))

lemma compare_level (hk : 0 < k) (hc : A.card ≤ c*k) (ha : Escapes A k)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) (h : Layer d A (j+1) E) :
    ∃ P U : Finset G, Layer d A j U ∧ P.card ≤ 128*(64*r) ∧
      256 * excess d j U c ≤ excess d (j+1) E c + (d.F (j+1)).card ∧
      ∀ T : Finset G, U + signed T ⊆ power 128 • ((E + signed (P ∪ T)) + d.Z (j+1)) := by
  obtain ⟨hnext,hsize⟩ := change_level h
  obtain ⟨P,U,hu,hp,hcount,hbound⟩ := run hk hc ha hr hw 128 hnext
  refine ⟨P,U,hu,hp,?_,fun T => (hbound T).trans ?_⟩
  · have hshrink : 256 * 15^128 ≤ (16:ℕ)^128 := by decide
    have hle : 256 * excess d j U c ≤ excess d j (2 • (E + 2 • d.Z (j+1))) c := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (15:ℕ)^128)
      rw [← mul_assoc,mul_comm _ 256]
      exact (Nat.mul_le_mul_right _ hshrink).trans hcount
    exact hle.trans (by unfold excess; omega)
  · exact combine 128 (P ∪ T) (d.Z (j+1)) h.zero

end

section
/-! A weighted packing inequality. The number of names at level i is
discounted by 256^i. The radius is charged with the reciprocal trend. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {d : Base G} {A E U P R : Finset G} {j k c r : ℕ}

def total (d : Base G) (b j : ℕ) (E P : Finset G) :=
  2 • (b^j • (E + signed P) + ∑ i ∈ range (j+1), b^i • d.Z i)

def weight (d : Base G) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ((d.F (i+1)).card : ℝ) / 256^(i+1)

lemma bottom (h : Layer d A 0 E) (b c : ℕ) :
    ∃ Q : Finset G, Q.card ≤ 1 + 2*c + excess d 0 E c ∧ A ⊆ Q + total d b 0 E ∅ := by
  obtain ⟨T,hp,ht⟩ := largest d 0 E
  have ht0 : total d b 0 E ∅ = 2 • E + 2 • d.Z 0 := by
    have hz : signed (∅ : Finset G) = 0 := by change _ = {0}; simp [signed]
    simp [total,hz]
  have hz : 0 ∈ 2 • d.Z 0 := zero_mem_nsmul (d.pad _)
  refine ⟨insert 0 T,by have := card_insert_le (0:G) T; unfold excess; omega,?_⟩
  rw [ht0]
  intro y hy
  rcases h.spans y hy with ⟨x,hx,he⟩|⟨i,hi,z,hz',hf⟩
  · by_cases hn : Near d 0 E x
    · obtain ⟨i,hi,z,hz',hf⟩ := hn.move he
      obtain rfl : i = 0 := by omega
      rw [d.bottom,mem_singleton] at hz'
      subst z
      rw [sub_zero,← two_nsmul] at hf
      exact subset_add_right _ (mem_insert_self _ _) hf
    obtain ⟨z,hz',he'⟩ := hp.net ht h.sym hx hn h.zero
    refine mem_add.mpr ⟨z,mem_insert_of_mem hz',y-z,subset_add_left _ hz ?_,add_sub_cancel _ _⟩
    rw [two_nsmul,← sub_add_sub_cancel y x z]
    exact add_mem_add he he'
  obtain rfl : i = 0 := by omega
  rw [d.bottom,mem_singleton] at hz'
  subst z
  rw [sub_zero] at hf
  refine subset_add_right _ (mem_insert_self _ _) (subset_add_right _ (zero_mem_nsmul h.zero) ?_)
  rw [two_nsmul]
  exact subset_add_left _ (d.pad _) hf

lemma push {b : ℕ}
    (h : U + signed R ⊆ b • ((E + signed (P ∪ R)) + d.Z (j+1))) :
    total d b j U R ⊆ total d b (j+1) E (P ∪ R) := by
  unfold total
  apply nsmul_subset_nsmul_left
  rw [sum_range_succ _ (j+1),add_comm _ (b^(j+1) • d.Z (j+1)),← add_assoc]
  apply add_subset_add _ (Subset.refl _)
  rw [← nsmul_add,pow_succ',mul_nsmul]
  exact nsmul_subset_nsmul_left h

lemma balance (hc : 256 * excess d j U c ≤ excess d (j+1) E c + (d.F (j+1)).card) :
    weight d j + (excess d j U c : ℝ)/256^j ≤
      weight d (j+1) + (excess d (j+1) E c : ℝ)/256^(j+1) := by
  have h : 256*(excess d j U c : ℝ) ≤ (excess d (j+1) E c : ℝ) + (d.F (j+1)).card := by
    exact_mod_cast hc
  rw [weight,weight,sum_range_succ,add_assoc,← add_div]
  refine add_le_add le_rfl ?_
  rw [add_comm,pow_succ,← div_div,le_div_iff₀ (by norm_num),div_mul_eq_mul_div,mul_comm]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- A bound in terms of a single weighted count of the original balls.
The bound also allows arbitrary additional points at the initial resolution. -/
theorem packing_bound (hk : 0 < k) (hc : A.card ≤ c*k) (ha : Escapes A k)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) (h : Layer d A j E) :
    ∃ P Q : Finset G, P.card ≤ j * (128*(64*r)) ∧
      (Q.card:ℝ) ≤ 1 + 2*c + (weight d j + (excess d j E c:ℝ)/256^j) ∧
      A ⊆ Q + total d (power 128) j E P := by
  induction j generalizing E with
  | zero =>
    obtain ⟨Q,hq,hs⟩ := bottom h (power 128) c
    refine ⟨∅,Q,by simp,?_,hs⟩
    simp only [weight,range_zero,sum_empty,pow_zero,div_one,zero_add]
    exact_mod_cast hq
  | succ j ih =>
    obtain ⟨P,U,hu,hp,hle,hb⟩ := compare_level hk hc ha hr hw h
    obtain ⟨R,Q,hr',hq,hs⟩ := ih hu
    refine ⟨P ∪ R,Q,?_,hq.trans (add_le_add le_rfl (balance hle)),?_⟩
    · rw [Nat.succ_mul]
      have := card_union_le P R
      omega
    exact hs.trans (add_subset_add (Subset.refl _) (push (hb R)))

end

end
end Green27.ShortProof.Radius
