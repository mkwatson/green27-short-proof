module

public import SpotProgram.ShortProof.Selection

@[expose] public section

/-! The data used by the residual-row argument. Output sums in one row
determine their partner, even though the equations allow errors. -/
namespace Green27.ShortProof.Tableaux
open Finset
open scoped Pointwise
variable {G L : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq L]

def signed (B : Finset G) : Finset G := insert 0 (B ∪ -B)

abbrev Table (L : Type*) := L → L → Bool → L

def output (v : L → G) (T : Table L) (i y : L) := v (T i y true) + v (T i y false)

structure TableBounds (I : Finset L) (v : L → G) (T : Table L) (E : Finset G) : Prop where
  equation : ∀ i ∈ I, ∀ y ∈ I.erase i, v i + v y - (v (T i y true) + v (T i y false)) ∈ E
  unique : ∀ i ∈ I, Set.InjOn (output v T i) (↑(I.erase i) : Set L)

end Green27.ShortProof.Tableaux

namespace Green27.ShortProof.Color
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section

section
/-! Moving between a table and its graph of differences. -/
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {L : Type*}
  [DecidableEq L] [Fintype L] {x : L → G} {A B E P : Finset G} {d m : ℕ}
  {z : G} {R S I : Finset L}

def points (x : L → G) := insert 0 (univ.image x)

omit [DecidableEq L] in
theorem zero_points (x : L → G) : 0 ∈ points x := mem_insert_self _ _

omit [DecidableEq L] in
theorem mem_points (x : L → G) (i : L) : x i ∈ points x :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))

omit [DecidableEq L] in
theorem points_card (x : L → G) : (points x).card ≤ Fintype.card L + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _)

omit [DecidableEq L] in
theorem points_sub (h0 : 0 ∈ A) (h : ∀ i, x i ∈ A) : points x ⊆ A :=
  insert_subset h0 (image_subset_iff.mpr fun i _ => h i)

theorem signed_zero (A : Finset G) : 0 ∈ signed A := mem_insert_self _ _

theorem symm (A : Finset G) : -signed A = signed A := by
  ext a
  simp [signed,or_comm,or_assoc]

theorem mem_signed {v : G} (h : v ∈ A) : v ∈ signed A :=
  mem_insert_of_mem (mem_union_left _ h)

theorem signed_sub (h : A ⊆ B-B) (hz : 0 ∈ B) : signed A ⊆ B-B := by
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · simpa using sub_mem_sub hz hz
  rcases mem_union.mp hy with hy|hy
  · exact h hy
  · obtain ⟨a,ha,rfl⟩ := mem_neg.mp hy
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_sub.mp (h ha)
    simpa using sub_mem_sub hc hb

omit [DecidableEq L] in
theorem images_sub (x : L → G) (R : Finset L) :
    signed (R.image x) ⊆ points x - points x := by
  apply signed_sub _ (zero_points _)
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  simpa using sub_mem_sub (mem_points x i) (zero_points x)

theorem signed_card (A : Finset G) : ((signed A).erase 0).card ≤ 2*A.card := by
  have h : (signed A).erase 0 ⊆ A ∪ -A := erase_insert_subset _ _
  apply (card_le_card h).trans
  have hh := card_union_le A (-A)
  rwa [card_neg,← two_mul] at hh

theorem Supply.neg (hs : -P = P) (h : Supply B P d z) : Supply B P d (-z) := by
  intro S ht
  apply h S
  intro a ha b hb he
  apply ht a ha b hb
  rcases he with he|he
  · right
    rw [show -z-(b-a) = -(z-(a-b)) by abel,← hs]
    exact neg_mem_neg he
  · left
    rw [show -z-(a-b) = -(z-(b-a)) by abel,← hs]
    exact neg_mem_neg he

def Selectable (x : L → G) (R : Finset L) (E : Finset G) (d m : ℕ) : Prop :=
  ∀ (ι : Type u) [DecidableEq ι] (I : Finset ι) (i : ι → L), (∀ a ∈ I, i a ∈ R) →
    ∃ S : Finset L, S.card ≤ m ∧ ∃ J ⊆ I, I.card ≤ 2*J.card ∧
      ∀ a ∈ J, Supply (points x) (E + 5 • signed (S.image x)) d (x (i a))

omit [DecidableEq L] in
theorem Selectable.offers (h : Selectable x R E d m) (he : -E = E) (hz : 0 ∈ E)
    (hd : d ≤ (points x).card) : Offers (points x) (signed (R.image x)) E d (2*m) := by
  by_cases hn : R.Nonempty
  case neg =>
    have hs : ∀ z ∈ signed (R.image x), Supply (points x) E d z := by
      intro z hh
      simp [not_nonempty_iff_eq_empty.mp hn,signed] at hh
      subst z
      exact Supply.loops hd hz
    intro ι _ I y hI
    obtain ⟨T,hT,hn,ht,ha⟩ := Offers.fixed hs _ I y hI
    exact ⟨T,hT,hn,ht.trans (Nat.zero_le _),ha⟩
  intro ι _ I y hy
  obtain ⟨j,hj⟩ := hn
  have hf (a : ι) : ∃ i ∈ R, a ∈ I → y a = 0 ∨ y a = x i ∨ y a = -x i := by
    by_cases ha : a ∈ I
    · rcases mem_insert.mp (hy _ ha) with h0|hm
      · exact ⟨j,hj,fun _ => .inl h0⟩
      rcases mem_union.mp hm with h'|h'
      · obtain ⟨i,hi,he⟩ := mem_image.mp h'
        exact ⟨i,hi,fun _ => .inr (.inl he.symm)⟩
      · obtain ⟨u,hu,he⟩ := mem_neg.mp h'
        obtain ⟨i,hi,heu⟩ := mem_image.mp hu
        exact ⟨i,hi,fun _ => .inr (.inr (by rw [heu,he]))⟩
    · exact ⟨j,hj,fun h' => (ha h').elim⟩
  choose i hi hi' using hf
  obtain ⟨S,hS,J,hJ,hc,hr⟩ := h _ I i (fun a _ => hi a)
  refine ⟨signed (S.image x),signed_zero _,symm _,(signed_card _).trans
    (Nat.mul_le_mul_left _ (card_image_le.trans hS)),hc.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  refine mem_filter.mpr ⟨hJ ha,?_⟩
  rcases hi' a (hJ ha) with e|e|e <;> rw [e]
  · exact Supply.loops hd (by simpa using add_mem_add hz (zero_mem_nsmul (n:=5)
      (signed_zero (S.image x))))
  · exact hr a ha
  · exact (hr a ha).neg (by rw [neg_add,he,← neg_nsmul,symm])

/-- A different second output gives a different partner. Each selected
vertex can therefore cover at most two of these edges. -/
theorem Row.supply (r : Row L L) (inj : Function.Injective x)
    (h : ∀ y ∈ r.Y, z + x y - (x (r.u y) + x (r.v y)) ∈ E)
    (hs : 2*d ≤ (r.reached S).card) :
    Supply (points x) (E + 5 • signed (S.image x)) d z := by
  intro T ht
  let V := r.reached S
  have hright : (V.filter fun v => x v ∈ T).card ≤ T.card :=
    card_le_card_of_injOn x (fun _ h => (mem_filter.mp h).2) inj.injOn
  let U := V.filter fun v => x v ∉ T
  have hy (v : L) (hv : v ∈ U) : ∃ y, x y ∈ T ∧ r.v y = v := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hv
    obtain ⟨y,hY,hu,hv⟩ := Row.mem_reached.mp hm
    have hx : x (r.u y) ∈ 5 • signed (S.image x) := by
      apply nsmul_subset_nsmul (Subset.refl _) (signed_zero _) (by decide : 1 ≤ (5:ℕ))
      rw [one_nsmul]
      exact mem_signed (mem_image_of_mem _ hu)
    have he : Edge (E+5 • signed (S.image x)) z (x v) (x y) := by
      left
      rw [← hv,show z-(x (r.v y)-x y) =
        z+x y-(x (r.u y)+x (r.v y))+x (r.u y) by abel]
      exact add_mem_add (h y hY) hx
    exact ⟨y,(ht _ (mem_points _ _) _ (mem_points _ _) he).resolve_left hn,hv⟩
  choose! f hf hfv using hy
  have hleft : U.card ≤ T.card := by
    apply card_le_card_of_injOn (fun v => x (f v)) (fun _ h => hf _ h)
    exact fun a ha b hb he => (hfv _ ha).symm.trans ((congrArg r.v (inj he)).trans (hfv _ hb))
  have hh := card_filter_add_card_filter_not (s:=V) fun v => x v ∈ T
  unfold U at hleft
  change 2*d ≤ V.card at hs
  omega

omit [DecidableEq L] in
/-- A common set of partners with expressions in a small alphabet.
Capturing both outputs makes every loop an admissible edge. -/
theorem pool_supply {i y a b j u v : L}
    (h1 : x i + x y - (x a + x b) ∈ E) (h2 : x j + x y - (x u + x v) ∈ E)
    (he : -E = E) (hd : d ≤ (points x).card)
    (ha : a ∈ S) (hb : b ∈ S) (hj : j ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
    Supply (points x) (2 • E + 5 • signed (S.image x)) d (x i) := by
  apply Supply.loops hd
  let Z := signed (S.image x)
  have hi (w) (hw : w ∈ S) : x w ∈ Z := mem_signed (mem_image_of_mem _ hw)
  have hi' (w) (hw : w ∈ S) : -x w ∈ Z :=
    mem_insert_of_mem (mem_union_right _ (neg_mem_neg (mem_image_of_mem _ hw)))
  have h2' : -(x j+x y-(x u+x v)) ∈ E := by rw [← he]; exact neg_mem_neg h2
  have hE : x i+x y-(x a+x b) + -(x j+x y-(x u+x v)) ∈ 2 • E := by
    rw [two_nsmul]
    exact add_mem_add h1 h2'
  have hZ : x a + x b + x j + -x u + -x v ∈ 5 • Z := by
    rw [show (5:ℕ) = 1+1+1+1+1 by decide,succ_nsmul,succ_nsmul,succ_nsmul,
      succ_nsmul,one_nsmul]
    exact add_mem_add (add_mem_add (add_mem_add (add_mem_add (hi a ha)
      (hi b hb)) (hi j hj)) (hi' u hu)) (hi' v hv)
  exact mem_add.mpr ⟨_,hE,_,hZ,by abel⟩

end

section
/-!
# Edges from expansion or a common set of partners

In each row test whether one coordinate avoids every small subset of
the alphabet. If both tests fail, their two witnesses capture many
partners. This is the only row needed to create a common set of partners.
-/
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {L : Type*}
  [DecidableEq L] [Fintype L] {x : L → G} {E : Finset G} {d H : ℕ}
  {R Y I : Finset L} {T : Table L} {i : L}

def DegreeLe (T : Table L) (i : L) (Y : Finset L) (H : ℕ) : Prop :=
  ∀ (c : Bool) (u : L), (Y.filter fun y => T i y c = u).card ≤ H

def Usable (I : Finset L) (T : Table L) (i : L) (H : ℕ) : Prop :=
  ∃ Y ⊆ I.erase i, 32*((I.erase i).card - Y.card) ≤ I.card ∧ DegreeLe T i Y H

omit [Fintype L] in
lemma DegreeLe.mono {U : Finset L} (h : DegreeLe T i Y H) (hu : U ⊆ Y) :
    DegreeLe T i U H :=
  fun c u => (card_le_card (filter_subset_filter _ hu)).trans (h c u)

omit [Fintype L] in
def orient (T : Table L) (i : L) (c : Bool) (Y : Finset L) : Row L L :=
  ⟨Y,fun y => T i y (!c),fun y => T i y c⟩

omit [Fintype L] [DecidableEq G] in
theorem orient_equation (ht : TableBounds I x T E) (hi : i ∈ I) {c : Bool}
    (hy : Y ⊆ I.erase i) :
    ∀ y ∈ (orient T i c Y).Y,
      x i + x y - (x ((orient T i c Y).u y) + x ((orient T i c Y).v y)) ∈ E := by
  intro y h
  have he := ht.equation _ hi y (hy h)
  cases c
  · exact he
  · simpa [orient,add_comm (x (T i y true)) (x (T i y false))] using he

omit [DecidableEq G] in
theorem orient_regular (ht : TableBounds I x T E) (hi : i ∈ I) {c : Bool}
    (hM : Fintype.card L ≤ 3*I.card) (hy : Y ⊆ I.erase i) (hb : DegreeLe T i Y H)
    (ho : ∀ V : Finset L, V.card < d →
      I.card ≤ 16*(Y.filter fun y => T i y c ∉ V).card) :
    (orient T i c Y).Regular H d 64 := by
  refine ⟨hb (!c),?_,fun V hV => ?_⟩
  case refine_2 =>
    have := ho V hV
    change Fintype.card L ≤ 64*(Y.filter fun y => T i y c ∉ V).card
    omega
  intro u v
  apply card_le_one_iff.mpr
  have aux (y : L) (h : y ∈ ((orient T i c Y).Y.filter fun y =>
      (orient T i c Y).u y = u ∧ (orient T i c Y).v y = v)) :
      y ∈ I.erase i ∧ output x T i y = x u + x v := by
    obtain ⟨hm,ha,hb⟩ := mem_filter.mp h
    refine ⟨hy hm,?_⟩
    cases c <;> simp [orient,output] at ha hb ⊢ <;> simp [ha,hb,add_comm]
  intro y z hy hz
  exact ht.unique i hi (aux y hy).1 (aux z hz).1 ((aux y hy).2.trans (aux z hz).2.symm)

omit [DecidableEq G] in
/-- A second application of the same expansion test captures both outputs. -/
theorem capture [Nonempty L] {ι : Type u} [DecidableEq ι] {F : Finset ι} {j : ι → L}
    {U : ι → Finset L} (ht : TableBounds I x T E)
    (hM : Fintype.card L ≤ 3*I.card) (hs : I.card ≤ H^2) (hH : 0 < H)
    (hf : ∀ a ∈ F, j a ∈ I ∧ U a ⊆ I.erase (j a) ∧
      I.card ≤ 8*(U a).card ∧ DegreeLe T (j a) (U a) H) :
    ∃ S : Finset L, S.card ≤ 960*H ∧ ∃ J ⊆ F, F.card ≤ 2*J.card ∧
      ∀ a ∈ J, ∃ y ∈ U a, T (j a) y true ∈ S ∧ T (j a) y false ∈ S := by
  let D := I.card/(16*H)+1
  let r := fun a => orient T (j a) false (U a)
  have hsmall : 16*(H*(D-1)) ≤ I.card := by
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  have hD : D ≤ 2*H := by
    apply Nat.le_of_mul_le_mul_left _ hH
    rw [show H*(2*H) = 2*H^2 by ring]
    have h1 := Nat.mul_div_le I.card (16*H)
    have h2 : H ≤ H^2 := Nat.le_self_pow (by decide) _
    rw [mul_assoc] at h1
    unfold D
    rw [Nat.mul_succ]
    omega
  have hlarge : I.card ≤ 16*H*D := (Nat.lt_mul_div_succ I.card (by omega : 0 < 16*H)).le
  have hrow (a) (ha : a ∈ F) : (r a).Regular H D 64 := by
    obtain ⟨hj,hU,hc,hb⟩ := hf _ ha
    apply orient_regular ht hj hM hU hb
    intro V hV
    have hv : ((U a).filter fun y => T (j a) y false ∈ V).card ≤ H*V.card := by
      apply card_le_mul_card_image_of_maps_to (f := fun y => T (j a) y false)
        (fun _ h => (mem_filter.mp h).2)
      exact fun v _ => (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (hb false v)
    have hh := Nat.mul_le_mul_left H (show V.card ≤ D-1 by omega)
    have hpart := card_filter_add_card_filter_not (s:=U a) fun y => T (j a) y false ∈ V
    omega
  obtain ⟨P,hP,A,hA,ha,hπ⟩ := Row.choose_first hrow
  have hv (a) (haa : a ∈ A) : Fintype.card L ≤ (48*H)*((r a).reached P).card := by
    apply hM.trans
    calc
      _ ≤ 3*((16*H)*((r a).reached P).card) :=
        Nat.mul_le_mul_left _ (hlarge.trans (Nat.mul_le_mul_left _ (hπ _ haa)))
      _ = _ := by ring
  obtain ⟨Q,hQ,J,hJ,hj,hρ⟩ := hit (I:=A) (fun a => (r a).reached P) hv
  refine ⟨P ∪ Q,by have := card_union_le P Q; omega,J,hJ.trans hA,by omega,?_⟩
  intro a haa
  obtain ⟨v,hv,hm⟩ := hρ a haa
  obtain ⟨y,hy,hu,rfl⟩ := Row.mem_reached.mp hm
  exact ⟨y,hy,mem_union_left _ hu,mem_union_right _ hv⟩

/-- Either each row expands in one direction or one row encodes many partners. -/
theorem supply_rows [Nonempty L] (ht : TableBounds I x T E)
    (he : -E = E) (hz : 0 ∈ E) (inj : Function.Injective x)
    (hr : R ⊆ I) (hM : Fintype.card L ≤ 3*I.card)
    (hn : 64 ≤ I.card) (hd : d ≤ (points x).card) (hs : I.card ≤ H^2)
    (ha : ∀ i ∈ R, Usable I T i H) (hd' : d ≤ H) :
    Offers (points x) (signed (R.image x)) (2 • E) d (2*(1024*H)) := by
  apply Selectable.offers _ (by rw [← neg_nsmul,he]) (zero_mem_nsmul hz) hd
  unfold Usable at ha
  choose! Y hy hmiss hb using ha
  have hlen (i) (hi : i ∈ R) : I.card ≤ (Y i).card + (I.card/32+1) := by
    have := hmiss i hi
    have := card_erase_add_one (hr hi)
    omega
  by_cases wide : ∀ i ∈ R, ∃ c : Bool, ∀ V : Finset L, V.card < 2*d →
      I.card ≤ 4*((Y i).filter fun y => T i y c ∉ V).card
  · choose! c hc using wide
    intro ι _ F j hj
    let r := fun a => orient T (j a) (c (j a)) (Y (j a))
    have hh (a) (h : a ∈ F) : (r a).Regular H (2*d) 64 := by
      have hi := hj _ h
      apply orient_regular ht (hr hi) hM (hy _ hi) (hb _ hi)
      intro V hV
      have := hc _ hi V hV
      omega
    obtain ⟨S,hs,J,hJ,hcJ,hhJ⟩ := Row.choose_first hh
    refine ⟨S,by omega,J,hJ,by omega,?_⟩
    intro a h
    have hsub : E ⊆ 2 • E := by rw [two_nsmul]; exact subset_add_left _ hz
    apply Row.supply (r a) inj _ (hhJ _ h)
    have hi := hj _ (hJ h)
    exact fun y hy' => hsub (orient_equation (c:=c (j a)) ht (hr hi) (hy _ hi) y hy')
  push Not at wide
  obtain ⟨i,hi,fail⟩ := wide
  obtain ⟨P,hp,hp'⟩ := fail true
  obtain ⟨Q,hq,hq'⟩ := fail false
  let V := (Y i).filter fun y => T i y true ∈ P ∧ T i y false ∈ Q
  have hV : I.card ≤ 4*V.card := by
    have hsub : Y i ⊆ V ∪ (((Y i).filter fun y => T i y true ∉ P) ∪
        ((Y i).filter fun y => T i y false ∉ Q)) := by
      intro y h
      by_cases hu : T i y true ∈ P
      · by_cases hv : T i y false ∈ Q
        · exact mem_union_left _ (mem_filter.mpr ⟨h,hu,hv⟩)
        exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨h,hv⟩))
      exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨h,hu⟩))
    have h := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
    have := hlen _ hi
    omega
  have hH : 0 < H := by
    by_contra! h
    rw [show H=0 by omega] at hs
    simp at hs
    omega
  intro ι _ F j hj
  let U := fun a => V ∩ Y (j a)
  have hU (a : ι) (hh : a ∈ F) : j a ∈ I ∧ U a ⊆ I.erase (j a) ∧
      I.card ≤ 8*(U a).card ∧ DegreeLe T (j a) (U a) H := by
    have ha := hj _ hh
    refine ⟨hr ha,inter_subset_right.trans (hy _ ha),?_,(hb _ ha).mono inter_subset_right⟩
    have h : V ∪ Y (j a) ⊆ I := union_subset
      ((filter_subset _ _).trans ((hy _ hi).trans (erase_subset _ _)))
      ((hy _ ha).trans (erase_subset _ _))
    have := card_le_card h
    have := card_union_add_card_inter V (Y (j a))
    have := hlen _ ha
    unfold U
    omega
  obtain ⟨S,hS,J,hJ,hc,hh⟩ := capture ht hM hs hH hU
  refine ⟨insert i (S ∪ (P ∪ Q)),?_,J,hJ,hc,?_⟩
  · have := card_insert_le i (S ∪ (P ∪ Q))
    have := card_union_le S (P ∪ Q)
    have := card_union_le P Q
    omega
  intro a h
  obtain ⟨y,hy',hu,hv⟩ := hh a h
  obtain ⟨hyV,hyJ⟩ := mem_inter.mp hy'
  obtain ⟨hyi,hyP,hyQ⟩ := mem_filter.mp hyV
  have ha := hj _ (hJ h)
  exact pool_supply (ht.equation _ (hr ha) y (hy _ ha hyJ))
    (ht.equation _ (hr hi) y (hy _ hi hyi)) he hd
    (mem_insert_of_mem (mem_union_left _ hu)) (mem_insert_of_mem (mem_union_left _ hv))
    (mem_insert_self _ _) (mem_insert_of_mem (mem_union_right _ (mem_union_left _ hyP)))
    (mem_insert_of_mem (mem_union_right _ (mem_union_right _ hyQ)))

end

section
/-!
# Numerical parameters for the two applications of the saving estimate

Use the same endpoint budget for shifts admitting many edges
and for the residual rows.
-/

def slots (t q : ℕ) := 64*t/q + 1
def demand (m t q : ℕ) := 4*(m/slots t q + 1)
def cap (K t q : ℕ) := q*K^2/t + 1

variable {m K t q j : ℕ}

theorem slots_pos (t q : ℕ) : 0 < slots t q := Nat.succ_pos _

theorem slots_le (hq : 128 ≤ q) (ht : 0 < t) : slots t q ≤ t := by
  have hh := (Nat.mul_le_mul_right (64*t/q) hq).trans (Nat.mul_div_le (64*t) q)
  unfold slots
  omega

theorem slots_ge (ht : q ≤ t) (hq : 0 < q) : 64 ≤ slots t q := by
  have hh : 64 ≤ 64*t/q := (Nat.le_div_iff_mul_le hq).mpr (Nat.mul_le_mul_left _ ht)
  unfold slots
  omega

theorem demand_slots (ht : t ≤ m) (ht' : 0 < t) (hq : 128 ≤ q) :
    4*m ≤ slots t q*demand m t q ∧ slots t q*demand m t q ≤ 8*m := by
  have h1 := Nat.mul_div_le m (slots t q)
  have h2 : m < slots t q*(m/slots t q + 1) := Nat.lt_mul_div_succ m (slots_pos t q)
  have h3 := (slots_le hq ht').trans ht
  have h4 : slots t q*demand m t q = 4*(slots t q*(m/slots t q + 1)) := by
    unfold demand
    ring
  rw [Nat.mul_succ] at h2 h4
  omega

theorem demand_le (ht : t ≤ m) (ht' : 0 < t) (hq : 128 ≤ q) :
    8*(demand m t q*t) ≤ q*m := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  calc
    _ = (64*t)*demand m t q := by ring
    _ ≤ q*slots t q*demand m t q := Nat.mul_le_mul_right _
      (Nat.lt_mul_div_succ (64*t) (by omega : 0 < q)).le
    _ = q*(slots t q*demand m t q) := by ring
    _ ≤ q*(8*m) := Nat.mul_le_mul_left _ (demand_slots ht ht' hq).2
    _ = _ := by ring

theorem cap_large (ht : 0 < t) : q*K^2 ≤ t*cap K t q := (Nat.lt_mul_div_succ _ ht).le

theorem cap_sq (ht : 0 < t) (hk : t ≤ K) (hq : 128 ≤ q) : K^2 ≤ (cap K t q)^2 := by
  apply Nat.pow_le_pow_left _ 2
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t*K ≤ K*K := Nat.mul_le_mul_right _ hk
    _ = K^2 := (sq _).symm
    _ ≤ q*K^2 := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := cap_large ht

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {L : Type*}
  [DecidableEq L] [Fintype L] {x : L → G} {P : Finset G} {I R : Finset L} {T : Table L}

omit [DecidableEq L] in
theorem vertices (hinj : Function.Injective x) (ht : t ≤ I.card)
    (hq : 128 ≤ q) (hqt : q ≤ t) (hM : Fintype.card L ≤ 3*I.card) :
    demand I.card t q ≤ (points x).card ∧
    (points x).card ≤ slots t q*demand I.card t q := by
  have h1 := demand_slots ht (by omega) hq
  have h2 := (Nat.mul_le_mul_right _ (slots_ge hqt (by omega : 0 < q))).trans h1.2
  have h3 := points_card x
  have h4 : I.card ≤ (points x).card := by
    apply card_le_card_of_injOn x (fun i _ => mem_points x i) hinj.injOn
  omega

theorem remainder_supply [Nonempty L] (hinj : Function.Injective x) (h : TableBounds I x T P)
    (he : -P = P) (hz : 0 ∈ P) (ht : t ≤ I.card) (hn : I.card ≤ K^2)
    (hq : 128 ≤ 2^j) (hqt : 2^j ≤ t) (hM : Fintype.card L ≤ 3*I.card)
    (hk : t ≤ K) (hr : R ⊆ I) (hl : ∀ i ∈ R,
    Usable I T i (cap K t (2^j))) :
    Offers (points x) (signed (R.image x)) (2 • P) (demand I.card t (2^j))
      (2*(1024*cap K t (2^j))) := by
  have ht' : 0 < t := by omega
  refine supply_rows h he hz hinj hr hM (by omega) (vertices hinj ht hq hqt hM).1
    (hn.trans (cap_sq ht' hk hq)) hl ?_
  have h1 := (demand_le ht ht' hq).trans ((Nat.mul_le_mul_left _ hn).trans (cap_large ht'))
  apply Nat.le_of_mul_le_mul_right _ ht'
  rw [mul_comm (cap K t (2^j))]
  omega

end

end
end Green27.ShortProof.Color
