module

public import SpotProgram.Constant.ColorRows

@[expose] public section

/-!
# Edges from expansion or a common set of partners

Test both coordinates together against every small subset of the alphabet.
A failed test in a single row encodes a common pool of partners.
-/
namespace Green27.Constant.Color
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {L : Type*}
  [DecidableEq L] [Fintype L] {x : L → G} {E : Finset G} {d H : ℕ}
  {R Y I : Finset L} {T : Table L} {i : L}

def DegreeLe (T : Table L) (i : L) (Y : Finset L) (H : ℕ) : Prop :=
  ∀ u, (Y.filter fun y => ∃ c, T i y c = u).card ≤ H

def Usable (I : Finset L) (T : Table L) (i : L) (H : ℕ) : Prop :=
  ∃ Y ⊆ I.erase i, 16*((I.erase i).card - Y.card) ≤ I.card ∧ DegreeLe T i Y H

omit [Fintype L] in
lemma DegreeLe.mono {U : Finset L} (h : DegreeLe T i Y H) (hu : U ⊆ Y) :
    DegreeLe T i U H :=
  fun u => (card_le_card (filter_subset_filter _ hu)).trans (h u)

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

/-- Look in both directions. A source contributes once even at a double. -/
def around (T : Table L) (i : L) (Y S : Finset L) : Finset L :=
  (orient T i true Y).reached S ∪ (orient T i false Y).reached S

omit [Fintype L] in
lemma around_mem {S : Finset L} {y : L} (hy : y ∈ Y) (c : Bool)
    (hu : T i y (!c) ∈ S) : T i y c ∈ around T i Y S := by
  cases c
  · exact mem_union_right _ (Row.mem_reached.mpr ⟨y,hy,hu,rfl⟩)
  · exact mem_union_left _ (Row.mem_reached.mpr ⟨y,hy,hu,rfl⟩)

omit [Fintype L] in
lemma around_grow (T : Table L) (i : L) (Y S : Finset L) (v : L) :
    around T i Y S ⊆ around T i Y (insert v S) :=
  union_subset_union (Row.grow _ _ _) (Row.grow _ _ _)

omit [Fintype L] [DecidableEq G] in
/-- Charge each partner to one of its outputs. At a fixed charged output
all the opposite outputs are different, by separation of the inputs. -/
lemma pay (ht : TableBounds I x T E) (hi : i ∈ I) (hy : Y ⊆ I.erase i)
    (hb : DegreeLe T i Y H) {W S : Finset L} (hw : W ⊆ Y) (gain : L → ℕ)
    (hg : ∀ u, H ≤ gain u ∨
      (around T i Y (insert u S)).card - (around T i Y S).card ≤ gain u)
    (hc : ∀ y ∈ W, ∃ c, T i y c ∉ around T i Y S ∨ H ≤ gain (T i y (!c))) :
    ∀ U : Finset L, (∀ y ∈ W, ∀ c, T i y c ∈ U) → W.card ≤ ∑ u ∈ U, gain u := by
  choose! c h using hc
  let a y := T i y (!(c y))
  let b y := T i y (c y)
  have he (y : L) : output x T i y = x (a y) + x (b y) := by
    unfold a b output
    cases c y <;> simp [add_comm]
  intro U hu
  have hh : ∑ u ∈ U, (W.filter fun y => a y = u).card = W.card := by
    rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun y h => hu y h _)]
  rw [← hh]
  apply sum_le_sum
  intro u _
  by_cases hlarge : H ≤ gain u
  · refine (card_le_card ?_).trans ((hb u).trans hlarge)
    intro y hy'
    obtain ⟨hy',h'⟩ := mem_filter.mp hy'
    exact mem_filter.mpr ⟨hw hy',_,h'⟩
  have hle := (hg u).resolve_left hlarge
  rw [← card_sdiff_of_subset (around_grow T i Y S u)] at hle
  apply le_trans _ hle
  apply card_le_card_of_injOn b
  · intro y hy'
    obtain ⟨hy',h'⟩ := mem_filter.mp hy'
    have hsmall : ¬ H ≤ gain (a y) := by rw [h']; exact hlarge
    exact mem_sdiff.mpr ⟨around_mem (hw hy') (c y) (mem_insert.mpr (.inl h')),
      (h y hy').resolve_right hsmall⟩
  intro y hy' z hz' e
  obtain ⟨hy',h1⟩ := mem_filter.mp hy'
  obtain ⟨hz',h2⟩ := mem_filter.mp hz'
  apply ht.unique i hi (hy (hw hy')) (hy (hw hz'))
  rw [he y,he z,h1,h2,e]

omit [DecidableEq G] in
/-- When an internal edge is found, replace the reach score by H+2D.
Before D neighbors this frees H units for each already reached label.
After D neighbors, the remaining reward times their count suffices. -/
theorem capture [Nonempty L] {ι : Type u} [DecidableEq ι] {F : Finset ι} {j : ι → L}
    {U : ι → Finset L} (ht : TableBounds I x T E)
    (hM : 10*Fintype.card L ≤ 11*I.card) (hs : 64*I.card ≤ H^2) (hH : 64 ≤ H)
    (hf : ∀ a ∈ F, j a ∈ I ∧ U a ⊆ I.erase (j a) ∧
      2*I.card ≤ 5*(U a).card ∧ DegreeLe T (j a) (U a) H) :
    ∃ S : Finset L, 8*S.card ≤ 51*H ∧ ∃ J ⊆ F, F.card ≤ 2*J.card ∧
      ∀ a ∈ J, ∃ y ∈ U a, T (j a) y true ∈ S ∧ T (j a) y false ∈ S := by
  let D := I.card/H + 1
  have hD : 32*D ≤ H := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < H)
    rw [mul_left_comm H 32 D]
    have h1 := Nat.mul_div_le I.card H
    have h2 : 64*H ≤ H*H := Nat.mul_le_mul_right _ hH
    rw [sq] at hs
    unfold D
    rw [Nat.mul_succ]
    omega
  have hlarge : I.card ≤ H*D := (Nat.lt_mul_div_succ I.card (by omega : 0 < H)).le
  let near := fun a S => around T (j a) (U a) S
  let good := fun a (S : Finset L) => ∃ v ∈ S, v ∈ near a S
  let score := fun a S => if good a S then H+2*D else min (H+D) (near a S).card
  have bound (a) (_ : a ∈ F) (S) : score a S ≤ H+2*D := by unfold score; split <;> omega
  have mono (a) (_ : a ∈ F) (S) (v) : score a S ≤ score a (insert v S) := by
    have hm : near a S ⊆ near a (insert v S) := around_grow _ _ _ _ _
    have h : good a S → good a (insert v S) := by
      rintro ⟨u,hu,hn⟩
      exact ⟨u,mem_insert_of_mem hu,hm hn⟩
    have := card_le_card hm
    unfold score
    split_ifs <;> grind
  have step (a) (ha : a ∈ F) (S) (hn : ¬ good a S) :
      Fintype.card L ≤ 3 * ∑ v, (score a (insert v S)-score a S) := by
    let g := fun v => score a (insert v S)-score a S
    let V := near a S
    have hit (v) (hv : v ∈ V) : score a (insert v S) = H+2*D :=
      ite_eq_left (show good a (insert v S) from ⟨v,mem_insert_self _ _,around_grow _ _ _ _ _ hv⟩)
    have h0 : score a S = min (H+D) V.card := ite_eq_right hn
    obtain ⟨hj,hU,hc,hb⟩ := hf _ ha
    by_cases hlt : V.card < D
    · have big (v) (hv : v ∈ V) : H ≤ g v := by unfold g; rw [hit v hv,h0]; omega
      have hm (v) : H ≤ g v ∨
          (around T (j a) (U a) (insert v S)).card - V.card ≤ g v := by
        unfold g
        rw [h0]
        change _ ∨ (near a (insert v S)).card - _ ≤ _
        unfold score
        split <;> omega
      have hx (y) (_ : y ∈ U a) : ∃ c, T (j a) y c ∉ V ∨ H ≤ g (T (j a) y (!c)) := by
        by_cases h : T (j a) y true ∈ V
        · exact ⟨false,.inr (big _ h)⟩
        exact ⟨true,.inl h⟩
      have hpay := pay ht hj hU hb (Subset.refl _) g hm hx univ (fun _ _ _ => mem_univ _)
      change _ ≤ 3*∑ v, g v
      omega
    have hcnt : V.card * (H+2*D - min (H+D) V.card) ≤ ∑ v, g v := by
      calc
        _ = ∑ _v ∈ V, (H+2*D - min (H+D) V.card) := by simp
        _ ≤ ∑ v ∈ V, g v := sum_le_sum fun v hv => by unfold g; rw [hit _ hv,h0]
        _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
    have hcost : H*D ≤ V.card * (H+2*D - min (H+D) V.card) := by
      by_cases h : H ≤ V.card
      · exact Nat.mul_le_mul h (by omega)
      let z := H - V.card
      have he : H = V.card + z := by unfold z; omega
      calc
        H*D = V.card*D + z*D := by rw [← add_mul,← he]
        _ ≤ V.card*D + z*V.card := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
        _ = V.card*(D+z) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
    change _ ≤ 3*∑ v, g v
    omega
  obtain ⟨S,hS,J,hJ,hc,hh⟩ := select 2 score good bound mono step
  refine ⟨S,by omega,J,hJ,by omega,?_⟩
  intro a ha
  obtain ⟨v,hv,hv'⟩ := hh a ha
  rcases mem_union.mp hv' with h|h
  · obtain ⟨y,hy,hu,rfl⟩ := Row.mem_reached.mp h
    exact ⟨y,hy,hv,hu⟩
  · obtain ⟨y,hy,hu,rfl⟩ := Row.mem_reached.mp h
    exact ⟨y,hy,hu,hv⟩

/-- Either each row expands in one direction or one row encodes many partners. -/
theorem supply_rows [Nonempty L] (ht : TableBounds I x T E)
    (he : -E = E) (hz : 0 ∈ E) (inj : Function.Injective x)
    (hr : R ⊆ I) (hM : 10*Fintype.card L ≤ 11*I.card)
    (hn : 128 ≤ I.card) (hs : 64*I.card ≤ H^2)
    (ha : ∀ i ∈ R, Usable I T i H) (hd' : 24*d ≤ H) (hH : 64 ≤ H) :
    Covers (points x) (signed (R.image x)) (2 • E) d (2*(7*H)) := by
  apply Selectable.offers _ (by rw [← neg_nsmul,he]) (zero_mem_nsmul hz)
  unfold Usable at ha
  choose! Y hy hmiss hb using ha
  have hlen (i) (hi : i ∈ R) : I.card ≤ (Y i).card + (I.card/16+1) := by
    have := hmiss i hi
    have := card_erase_add_one (hr hi)
    omega
  by_cases wide : ∀ i ∈ R, ∀ V : Finset L, V.card < 4*d →
      11*I.card ≤ 30*((Y i).filter fun y => ¬(T i y true ∈ V ∧ T i y false ∈ V)).card
  · intro ι _ F j hj
    let near := fun a S => around T (j a) (Y (j a)) S
    let score := fun a S => min (4*d+H) (near a S).card
    let good := fun a S => 4*d ≤ (near a S).card
    have bound (a) (_ : a ∈ F) (S) : score a S ≤ 4*d+H := min_le_left _ _
    have mono (a) (_ : a ∈ F) (S) (v) : score a S ≤ score a (insert v S) :=
      min_le_min le_rfl (card_le_card (around_grow _ _ _ _ _))
    have step (a) (ha : a ∈ F) (S) (hn : ¬ good a S) :
        Fintype.card L ≤ 3 * ∑ v, (score a (insert v S)-score a S) := by
      have hj' := hj _ ha
      let V := near a S
      let W := (Y (j a)).filter fun y => ¬(T (j a) y true ∈ V ∧ T (j a) y false ∈ V)
      let g := fun v => score a (insert v S) - score a S
      have hv : V.card < 4*d := lt_of_not_ge hn
      have hm (v) : H ≤ g v ∨ (near a (insert v S)).card - V.card ≤ g v := by
        change H ≤ min (4*d+H) (near a (insert v S)).card - min (4*d+H) V.card ∨
          _ ≤ min (4*d+H) (near a (insert v S)).card - min (4*d+H) V.card
        omega
      have hx (y) (hh : y ∈ W) : ∃ c, T (j a) y c ∉ V ∨ H ≤ g (T (j a) y (!c)) := by
        by_cases h : T (j a) y true ∈ V
        · exact ⟨false,.inl fun h' => (mem_filter.mp hh).2 ⟨h,h'⟩⟩
        exact ⟨true,.inl h⟩
      have hpay := pay ht (hr hj') (hy _ hj') (hb _ hj') (filter_subset _ _) g hm hx
        univ (fun _ _ _ => mem_univ _)
      change W.card ≤ ∑ v, g v at hpay
      have hw : 11*I.card ≤ 30*W.card := wide _ hj' V hv
      change _ ≤ 3*∑ v, g v
      omega
    obtain ⟨S,hs,J,hJ,hcJ,hhJ⟩ := select 2 score good bound mono step
    refine ⟨S,by omega,J,hJ,by omega,?_⟩
    intro a h
    have hsub : E ⊆ 2 • E := by rw [two_nsmul]; exact subset_add_left _ hz
    have hi := hj _ (hJ h)
    have hh : 4*d ≤ (around T (j a) (Y (j a)) S).card := hhJ _ h
    have hdir : ∃ c, 2*d ≤ ((orient T (j a) c (Y (j a))).reached S).card := by
      unfold around at hh
      have := hh.trans (card_union_le _ _)
      by_contra! he
      have := he true
      have := he false
      omega
    obtain ⟨c,hc⟩ := hdir
    left
    apply Row.supply _ inj _ hc
    exact fun y hy' => hsub (orient_equation (c:=c) ht (hr hi) (hy _ hi) y hy')
  push Not at wide
  obtain ⟨i,hi,P,hp,hp'⟩ := wide
  let V := (Y i).filter fun y => T i y true ∈ P ∧ T i y false ∈ P
  have hV : 12*I.card ≤ 25*V.card := by
    have h : V.card + ((Y i).filter fun y => ¬(T i y true ∈ P ∧ T i y false ∈ P)).card =
        (Y i).card := card_filter_add_card_filter_not (s:=Y i) (fun y => T i y true ∈ P ∧ T i y false ∈ P)
    push Not at h
    have := hlen _ hi
    omega
  intro ι _ F j hj
  let U := fun a => V ∩ Y (j a)
  have hU (a : ι) (hh : a ∈ F) : j a ∈ I ∧ U a ⊆ I.erase (j a) ∧
      2*I.card ≤ 5*(U a).card ∧ DegreeLe T (j a) (U a) H := by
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
  refine ⟨insert i (S ∪ P),?_,J,hJ,hc,?_⟩
  · have := card_insert_le i (S ∪ P)
    have := card_union_le S P
    omega
  intro a h
  obtain ⟨y,hy',hu,hv⟩ := hh a h
  obtain ⟨hyV,hyJ⟩ := mem_inter.mp hy'
  obtain ⟨hyi,hyP,hyQ⟩ := mem_filter.mp hyV
  have ha := hj _ (hJ h)
  right
  exact pool_supply (ht.equation _ (hr ha) y (hy _ ha hyJ))
    (ht.equation _ (hr hi) y (hy _ hi hyi)) he
    (mem_insert_of_mem (mem_union_left _ hu)) (mem_insert_of_mem (mem_union_left _ hv))
    (mem_insert_self _ _) (mem_insert_of_mem (mem_union_right _ hyP))
    (mem_insert_of_mem (mem_union_right _ hyQ))

end
end Green27.Constant.Color
