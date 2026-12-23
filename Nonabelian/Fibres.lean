import Nonabelian.Quota
import Nonabelian.Layer
import Staircase.Chart

/-! A small number of cosets of the centre forces a complete quota
inside one coset. The number of cosets may grow logarithmically. -/
open Finset Subgroup Filter Group
open Real (log)
open scoped Classical Pointwise IsMulCommutative
namespace Green27.Product
open Coincidence
noncomputable section

variable {G H : Type} [Group G] [AddCommGroup H] [DecidableEq H]
  {h k n : ℕ} {A : Finset G}

private lemma peak [Finite H] (B : Finset H) (ne : B.Nonempty) (hh : 2 ≤ h) {m : ℕ}
    (dv : Nat.card H ∣ m) (hp : (2*(h+1))^(B.card+3) < m.minFac) :
    ∃ x ∈ B, ∀ r : List H, r.length = h → (∀ y ∈ r, y ∈ B) →
      r.sum = h • x → ∀ y ∈ r, y = x := by
  cases subsingleton_or_nontrivial H with
  | inl hs =>
    obtain ⟨x,hx⟩ := ne
    exact ⟨x,hx,fun _ _ _ _ _ _ => hs.elim ..⟩
  | inr hn =>
    let := Fintype.ofFinite H
    have big : 1 < Nat.card H := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    let V := insert 0 B
    have vc : V.card ≤ B.card+1 := card_insert_le _ _
    have bound : (2*(h*1+1))^(V.card+2) < (Nat.card H).minFac := by
      rw [mul_one]
      exact ((Nat.pow_le_pow_right (by omega : 0 < 2*(h+1)) (by omega :
        V.card+2 ≤ B.card+3)).trans_lt hp).trans_le
          (Nat.minFac_le_of_dvd (Nat.minFac_prime big.ne').two_le ((Nat.minFac_dvd _).trans dv))
    obtain ⟨w,same⟩ := chart_of_cover (a := fun x : B => x.val)
      (by omega : 0 < h) (by decide : 0 < 1) (show 0 ∈ V by simp [V])
      (fun x => by rw [one_nsmul]; exact mem_insert_of_mem x.prop) bound
    have inj := same.injective (by omega) Subtype.val_injective
    have : Nonempty B := ne.to_subtype
    obtain ⟨x,_,mx⟩ := univ.exists_max_image w univ_nonempty
    refine ⟨x,x.property,?_⟩
    intro r len mem sum y hy
    let f := HFold.word (r : Multiset H) len
    have word : (↑(List.ofFn f) : Multiset H) = ↑r := HFold.word_spec ..
    have sub (i : Fin h) : f i ∈ B := by
      apply mem
      apply Multiset.mem_coe.mp
      rw [← word]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    let a (i : Fin h) : B := ⟨f i,sub i⟩
    have eq : diagram h (fun x : B => x.val) a (fun _ => x) := by
      change (∑ i, f i) = ∑ _i : Fin h, x.val
      calc
        _ = (↑(List.ofFn f) : Multiset H).sum := by simp [List.sum_ofFn]
        _ = (r : Multiset H).sum := congrArg Multiset.sum word
        _ = _ := by simpa using sum
    rw [show diagram h (fun x : B => x.val) = diagram h w from same] at eq
    have hm := Multiset.mem_coe.mpr hy
    rw [← word] at hm
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hm)
    suffices a i = x from congrArg Subtype.val this
    apply inj
    apply le_antisymm (mx _ (mem_univ _))
    by_contra! lt
    exact (sum_lt_sum (s := univ) (f := fun j => w (a j)) (g := fun _ => w x)
      (fun j _ => mx _ (mem_univ _)) ⟨i,mem_univ _,lt⟩).ne eq

lemma Near.word (na : Near A (n+1)) {a : G} (ha : a ∈ A)
    (r : List G) (mem : ∀ x ∈ r, x ∈ A) :
    π G n r.prod = (π G n a)^r.length * emb (r.map (label n a)).sum := by
  induction r with
  | nil => simp [emb]
  | cons x r ih =>
    have hx := mem x (by simp)
    have rest := ih (fun y hy => mem y (by simp [hy]))
    rw [List.prod_cons,map_mul,na.split ha hx,rest,block,List.length_cons,pow_succ',
      List.map_cons,List.sum_cons]

lemma Near.model (na : Near A (n+1)) {a : G} (ha : a ∈ A) (h : ℕ)
    (inj : Set.InjOn (label n a) A) : Model A h (label n a) := by
  refine ⟨inj,?_⟩
  intro r l hr hl mr ml e
  have f := congrArg (π G n) e
  rw [na.word ha r mr,na.word ha l ml,hr,hl] at f
  exact emb_inj (mul_left_cancel f)

variable [Finite G]

abbrev centralImage (A : Finset G) := A.image (π G 1)

private lemma slice_down {t : ℕ} (leq : t ≤ n) (na : Near A (n+1)) (ne : A.Nonempty) (q : Quota A h k)
    (hh : 2 ≤ h) (hp : (2*(h+1))^((A.image (π G t)).card+3) < (Nat.card G).minFac) :
    ∃ D ⊆ A, D.Nonempty ∧ Quota D h k ∧ Near D n := by
  obtain ⟨a,ha⟩ := ne
  let f := label n a
  let B := A.image f
  have le : B.card ≤ (A.image (π G t)).card := by
    have lift (x : B) : ∃ y ∈ A, f y = x.val := mem_image.mp x.property
    choose r hr er using lift
    rw [← Fintype.card_coe B,← Fintype.card_coe (A.image (π G t))]
    apply Fintype.card_le_of_injective (fun x : B =>
      (⟨π G t (r x),mem_image_of_mem _ (hr x)⟩ : A.image (π G t)))
    intro x y e
    have low : π G t (r x) = π G t (r y) := congrArg Subtype.val e
    have high : π G n (r x) = π G n (r y) := by
      apply (QuotientGroup.eq).mpr
      exact upperCentralSeries_mono G leq (QuotientGroup.eq.mp low)
    apply Subtype.ext
    rw [← er,← er y]
    unfold f label
    rw [map_mul,map_mul,high]
  obtain ⟨x,hx,top⟩ := peak B ((show A.Nonempty from ⟨a,ha⟩).image f) hh (section_dvd G n)
    ((Nat.pow_le_pow_right (by omega : 0 < 2*(h+1)) (Nat.add_le_add le le_rfl)).trans_lt hp)
  obtain ⟨b,hb,eb⟩ := mem_image.mp hx
  let D := A.filter fun y => f y = x
  refine ⟨D,filter_subset _ _,⟨b,mem_filter.mpr ⟨hb,eb⟩⟩,?_,?_⟩
  · intro l len mem
    have ml (y) (hy : y ∈ l) := (mem_filter.mp (mem y hy)).1
    have sl : (l.map f).sum = h • x := by
      have t : l.map f = l.map (fun _ => x) :=
        List.map_congr_left fun y hy => (mem_filter.mp (mem y hy)).2
      rw [t]; simp [len]
    obtain ⟨W,cw,good⟩ := q l len ml
    refine ⟨W,cw,?_⟩
    intro m hm
    obtain ⟨cm,sub,r,rfl,prod⟩ := good m hm
    have lr : r.length = h := cm
    have sum := congrArg (π G n) prod
    rw [na.word ha r sub,na.word ha l ml,lr,len] at sum
    have sr : (r.map f).sum = h • x := (emb_inj (mul_left_cancel sum)).trans sl
    have fm : ∀ z ∈ r.map f, z ∈ B := by
      intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact mem_image_of_mem f (sub _ hy)
    refine ⟨cm,?_,r,rfl,prod⟩
    intro y hy
    exact mem_filter.mpr ⟨sub _ hy,top _ (by simpa using lr) fm sr _
      (List.mem_map.mpr ⟨y,hy,rfl⟩)⟩
  intro u hu v hv
  obtain ⟨hu,eu⟩ := mem_filter.mp hu
  obtain ⟨hv,ev⟩ := mem_filter.mp hv
  exact na.down ha hu hv (eu.trans ev.symm)

/-- A complete quota descends into a single coset of the centre. -/
theorem central_fibre [Group.IsNilpotent G] (ne : A.Nonempty) (q : Quota A h k)
    (hh : 2 ≤ h) (hp : (2*(h+1))^((centralImage A).card+3) < (Nat.card G).minFac) :
    ∃ D ⊆ A, D.Nonempty ∧ Quota D h k ∧ Near D 1 := by
  suffices ∀ n : ℕ, Near A (n+1) → ∃ D ⊆ A, D.Nonempty ∧ Quota D h k ∧ Near D 1 from
    this (Group.nilpotencyClass G) (fun x hx y hy =>
      upperCentralSeries_mono G (Nat.le_succ _) (near_top A x hx y hy))
  intro n
  induction n generalizing A with
  | zero => exact fun na => ⟨_,subset_rfl,ne,q,na⟩
  | succ n ih =>
    intro na
    obtain ⟨D,sub,nd,qd,hd⟩ := slice_down (show 1 ≤ n+1 by omega) na ne q hh hp
    have le : (centralImage D).card ≤ (centralImage A).card := card_le_card (image_mono _ sub)
    obtain ⟨U,s,nu,qu,hu⟩ := ih nd qd
      ((Nat.pow_le_pow_right (by omega : 0 < 2*(h+1)) (Nat.add_le_add le le_rfl)).trans_lt hp) hd
    exact ⟨U,s.trans sub,nu,qu,hu⟩

omit [Finite G] in
private lemma quota_distinct {a : G} (ha : a ∈ A) (q : Quota A h k) (hk : 2 ≤ k) :
    ∃ x y : A, x ≠ y := by
  by_contra! same
  let l := List.replicate h a
  obtain ⟨W,cw,good⟩ := q l (by simp [l]) (fun x hx => (List.eq_of_mem_replicate hx).symm ▸ ha)
  obtain ⟨s,hs,t,ht,st⟩ := one_lt_card.mp (hk.trans cw)
  have only (m) (mem : m ∈ W) : m = Multiset.replicate h a := by
    refine Multiset.eq_replicate.mpr ⟨(good _ mem).1,fun x hx => ?_⟩
    exact congrArg Subtype.val (same (⟨x,(good _ mem).2.1 x hx⟩ : A) ⟨a,ha⟩)
  exact st ((only _ hs).trans (only _ ht).symm)

/-- All arities, without a restriction on central cosets. -/
theorem nilpotent_quota_order [Group.IsNilpotent G] (ne : A.Nonempty) (q : Quota A h k)
    (hh : 2 ≤ h) (hk : 2 ≤ k) :
    (Nat.card G).minFac ≤ (2*(h+1))^(A.card+3) := by
  by_contra! hp
  have small {D : Finset G} (sub : D ⊆ A) (t : ℕ) :
      (2*(h+1))^((D.image (π G t)).card+3) < (Nat.card G).minFac :=
    (Nat.pow_le_pow_right (by omega : 0 < 2*(h+1))
      (Nat.add_le_add (card_image_le.trans (card_le_card sub)) le_rfl)).trans_lt hp
  obtain ⟨D,sub,nd,qd,hd⟩ := central_fibre ne q hh (small subset_rfl 1)
  obtain ⟨U,_,nu,qu,hu⟩ := slice_down (le_refl 0) hd nd qd hh (small sub 0)
  obtain ⟨a,ha⟩ := nu
  obtain ⟨x,y,d⟩ := quota_distinct ha qu hk
  exact d (Subtype.ext (hu.zero x.property y.property))

theorem few_cosets_lower (hh : 2 ≤ h) (hk : 2 ≤ k) {ε : ℝ} (ep : 0 < ε)
    (es : ε < (exponent h k:ℝ)) :
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G],
      P = (Nat.card G).minFac → ∀ A : Finset G, A.Nonempty → Quota A h k →
      (2*(h+1))^((centralImage A).card+3) < P →
      (log P)^((exponent h k:ℝ)-ε) ≤ A.card := by
  obtain ⟨M,hm⟩ := eventually_atTop.1 (model_lower hh hk ep es)
  filter_upwards [eventually_ge_atTop M] with P large G _ _ _ pe A ne q hp
  obtain ⟨D,sub,nd,qd,hd⟩ := central_fibre ne q hh (hp.trans_eq pe)
  obtain ⟨a,ha⟩ := nd
  have inj : Set.InjOn (label 0 a) D := fun _ hx _ hy e =>
    inv_mul_eq_one.mp (show _ = (1:G) from hd.down ha hx hy e)
  have Mdl := hd.model ha h inj
  have diff := quota_distinct ha qd hk
  obtain ⟨x,y,d⟩ := diff
  have : Nontrivial (Section G 0) := ⟨_,_,fun e => d (Subtype.ext (inj x.property y.property e))⟩
  let := Fintype.ofFinite (Section G 0)
  have hi : 1 < Nat.card (Section G 0) := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  let Q := (Nat.card (Section G 0)).minFac
  have le : P ≤ Q := pe.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime hi.ne').two_le
    ((Nat.minFac_dvd _).trans (section_dvd G 0)))
  have logle := Real.log_le_log (Nat.cast_pos.mpr (show 0 < P by rw [pe]; exact Nat.minFac_pos _)) (Nat.cast_le.mpr le)
  exact (Real.rpow_le_rpow (Real.log_natCast_nonneg P) logle (sub_nonneg.mpr es.le)).trans
    ((hm Q (large.trans le) G _ rfl D _ ⟨a,ha⟩ Mdl qd).trans (Nat.cast_le.mpr (card_le_card sub)))

end
end Green27.Product
