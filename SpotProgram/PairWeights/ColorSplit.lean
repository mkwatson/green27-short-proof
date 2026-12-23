module

public import SpotProgram.PairWeights.ColorRows

@[expose] public section

/-!
# Edges from expansion or a common set of partners

In each row test whether one coordinate avoids every small subset of
the alphabet. If both tests fail, their two witnesses capture many
partners. This is the only row needed to create a common set of partners.
-/
namespace Green27.PairWeights.Color
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section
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
def orient (T : Table L) (i : L) (c : Bool) (Y : Finset L) : Row L :=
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
end Green27.PairWeights.Color
