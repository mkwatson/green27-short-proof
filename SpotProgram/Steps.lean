module

public import SpotProgram.Partners

@[expose] public section

/-!
The same small set of partners is used for all rows. A single dilation
orients the moves, while an integer box counts all short path offsets.
-/

namespace Spot.Blueprint

open Finset

variable {p : ℕ}
variable {R J : Finset (ZMod p)} {L i : ℕ} {d x y v : ZMod p}

private theorem bin_gap {a b q r : ℕ} (hq : 0 < q) (h : r*a/q = r*b/q) :
    -(q : ℤ) < (r : ℤ) * ((a : ℤ)-b) ∧ (r : ℤ) * ((a : ℤ)-b) < q := by
  have ha := Nat.div_mul_le_self (r*a) q
  have hb := Nat.div_mul_le_self (r*b) q
  have ha' := Nat.lt_div_mul_add (a := r*a) hq
  have hb' := Nat.lt_div_mul_add (a := r*b) hq
  rw [h] at ha ha'
  rw [mul_sub, ← Nat.cast_mul, ← Nat.cast_mul]
  omega

/-- Simultaneously put the |J|-1 differences to the first point in
short intervals. The last partner in that ordering advances every path. -/
theorem orient_partner [hp : Fact p.Prime] (hne : J.Nonempty) (hL : 0 < L)
    (hsize : (2*L+1)^(J.card-1) < p) :
    ∃ y ∈ J, ∃ δ : ZMod p, ∀ v ∈ J, y ≠ v →
      0 < (δ*(y-v)).val ∧ L * (δ*(y-v)).val < p := by
  classical
  obtain ⟨o,ho⟩ := hne
  let r := 2*L+1
  have hr : 0 < r := Nat.succ_pos _
  have hp0 := hp.out.pos
  let bin : ZMod p → (J.erase o) → Fin r := fun a z =>
    ⟨r * (a * (z.val-o)).val / p, (Nat.div_lt_iff_lt_mul hp0).mpr
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr)⟩
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by
    simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card,
      card_erase_of_mem ho, r] using hsize)
  let w (z : ZMod p) : ℤ := ((a*(z-o)).val : ℤ) - (b*(z-o)).val
  have cast (z : ZMod p) : (w z : ZMod p) = (a-b)*(z-o) := by
    simp only [w, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_mul]
  have bound (z : ZMod p) (hz : z ∈ J) : -(p : ℤ) < r*w z ∧ (r : ℤ)*w z < p := by
    by_cases h : z = o
    · subst z
      simp [w,hp0]
    exact bin_gap hp0 (congrArg Fin.val (congrFun he ⟨z,mem_erase.mpr ⟨h,hz⟩⟩))
  obtain ⟨y,hy,hmax⟩ := J.exists_max_image w ⟨o,ho⟩
  refine ⟨y,hy,a-b,?_⟩
  intro v hv hne
  have hlt : w v < w y := lt_of_le_of_ne (hmax v hv) (by
    intro h
    have e := congrArg (Int.cast : ℤ → ZMod p) h
    rw [cast,cast] at e
    exact hne (sub_left_inj.mp (mul_left_cancel₀ (sub_ne_zero.mpr hab) e.symm)))
  have hpos : 0 < w y - w v := by omega
  have hmul : (L : ℤ) * (w y - w v) < p := by
    have e := sub_lt_sub (bound y hy).2 (bound v hv).1
    dsimp only [r] at e
    push_cast at e
    linarith
  let t := (w y - w v).toNat
  have ht : (t : ℤ) = w y - w v := Int.toNat_of_nonneg hpos.le
  have ht0 : 0 < t := by omega
  have htp : L*t < p := by
    rw [← ht] at hmul
    exact_mod_cast hmul
  have ht' : t < p := lt_of_le_of_lt (Nat.le_mul_of_pos_left t hL) htp
  have e : (t : ZMod p) = (a-b)*(y-v) := by
    rw [← Int.cast_natCast, ht, Int.cast_sub, cast, cast, ← mul_sub]
    congr 1
    abel
  rw [← e,ZMod.val_natCast_of_lt ht']
  exact ⟨ht0,htp⟩

section Box
variable {V : Type*} [AddCommGroup V] [DecidableEq V] {J : Finset V} {d y v : V}

noncomputable def stepBox (J : Finset (V)) (y : V) (L : ℕ) :
    Finset (V) :=
  univ.image (fun f : (J.erase y) → Fin (L+1) =>
    ∑ v : (J.erase y), (f v).val • (y-v.val))

theorem stepBox_card (hy : y ∈ J) : (stepBox J y L).card ≤ (L+1)^(J.card-1) := by
  apply card_image_le.trans
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    card_erase_of_mem hy,le_refl]

theorem zero_mem_stepBox : 0 ∈ stepBox J y L := by
  exact mem_image.mpr ⟨fun _ => 0, mem_univ _, by simp⟩

theorem stepBox_mono (hi : i ≤ L) : stepBox J y i ⊆ stepBox J y L := by
  intro d hd
  obtain ⟨f,_,rfl⟩ := mem_image.mp hd
  exact mem_image.mpr ⟨fun v => ⟨(f v).val, lt_of_lt_of_le (f v).isLt (by omega)⟩,
    mem_univ _, rfl⟩

theorem stepBox_add (hd : d ∈ stepBox J y i) (hv : v ∈ J) (hne : y ≠ v) :
    d+(y-v) ∈ stepBox J y (i+1) := by
  obtain ⟨f,_,rfl⟩ := mem_image.mp hd
  let z : (J.erase y) := ⟨v,mem_erase.mpr ⟨Ne.symm hne,hv⟩⟩
  let g (a : (J.erase y)) : Fin (i+1+1) :=
    ⟨(f a).val + if a = z then 1 else 0, by have := (f a).isLt; split <;> omega⟩
  refine mem_image.mpr ⟨g,mem_univ _,?_⟩
  simp only [g,add_smul,ite_smul,one_smul,zero_smul,sum_add_distrib]
  simp [z]

end Box

/-- Rows reachable by one of the offsets in the box, whether or not
they lie on the eventual path. -/
noncomputable def reachable (R J : Finset (ZMod p)) (y : ZMod p) (L : ℕ) (x : ZMod p) :=
  R.filter fun z => z-x ∈ stepBox J y L

theorem reachable_many [NeZero p] {δ : ZMod p}
    (hδ : ∀ v ∈ J, y ≠ v → 0 < (δ*(y-v)).val ∧ L * (δ*(y-v)).val < p)
    (hx : x ∈ R) (hmove : ∀ z ∈ reachable R J y L x, SplitIn R J z y) :
    L+1 ≤ (reachable R J y L x).card := by
  let N := reachable R J y L x
  let w (z : ZMod p) := (δ * (z-x)).val
  let low (z : ZMod p) := N.filter fun t => w t ≤ w z
  have h (i : ℕ) (hi : i ≤ L) : ∃ z ∈ R, z-x ∈ stepBox J y i ∧
      L*w z ≤ i*p ∧ i+1 ≤ (low z).card := by
    induction i with
    | zero =>
      have hx0 : x-x ∈ stepBox J y 0 := by rw [sub_self]; exact zero_mem_stepBox
      have hxN : x ∈ N := mem_filter.mpr ⟨hx, stepBox_mono hi hx0⟩
      refine ⟨x,hx,hx0,by simp [w],?_⟩
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hxN,le_rfl⟩⟩
    | succ i ih =>
      obtain ⟨z,hz,hd,hb,hc⟩ := ih (by omega)
      have hzN : z ∈ N := mem_filter.mpr ⟨hz, stepBox_mono (by omega) hd⟩
      obtain ⟨u,hu,v,hv,eq,ne⟩ := hmove z hzN
      have e : u-x = (z-x)+(y-v) := by
        calc
          _ = u+v-x-v := by abel
          _ = _ := by rw [← eq]; abel
      have hu' : u-x ∈ stepBox J y (i+1) := e.symm ▸ stepBox_add hd hv ne
      have huN : u ∈ N := mem_filter.mpr ⟨hu,stepBox_mono hi hu'⟩
      obtain ⟨hpos,hstep⟩ := hδ v hv ne
      have hbound : L*(w z+(δ*(y-v)).val) < (i+1)*p := by
        rw [Nat.mul_add, Nat.add_mul, one_mul]
        exact Nat.add_lt_add_of_le_of_lt hb hstep
      have hlt : w z+(δ*(y-v)).val < p :=
        Nat.lt_of_mul_lt_mul_left (hbound.trans_le (Nat.mul_le_mul_right p hi))
      have e' : w u = w z+(δ*(y-v)).val := by
        unfold w
        rw [e,mul_add,ZMod.val_add_of_lt hlt]
      refine ⟨u,hu,hu',by rw [e']; exact hbound.le,?_⟩
      have hw : w z < w u := by omega
      have hsub : low z ⊂ low u := by
        constructor
        · intro t ht
          exact mem_filter.mpr ⟨(mem_filter.mp ht).1, (mem_filter.mp ht).2.trans hw.le⟩
        · intro hh
          exact hw.not_ge (mem_filter.mp (hh (mem_filter.mpr ⟨huN,le_rfl⟩))).2
      exact Nat.succ_le_of_lt (hc.trans_lt (card_lt_card hsub))
  obtain ⟨z,_,_,_,hc⟩ := h L le_rfl
  exact hc.trans (card_le_card (filter_subset _ _))

/-- Seed one pair per realized displacement. The entire path can then be
traversed, for purposes of a determination proof, using one equation. -/
theorem mark_offsets (R B : Finset (ZMod p)) :
    ∃ P ⊆ R, P.card ≤ 2*B.card ∧ ∀ x ∈ R, ∀ z ∈ R, z-x ∈ B → Linked P x z := by
  classical
  let D := B.filter fun d => ∃ z ∈ R, ∃ x ∈ R, z-x = d
  have hD : ∀ d : D, ∃ z ∈ R, ∃ x ∈ R, z-x = d.val := fun d => (mem_filter.mp d.property).2
  choose u hu v hv he using hD
  let P := univ.image u ∪ univ.image v
  refine ⟨P,union_subset (image_subset_iff.mpr fun d _ => hu d)
    (image_subset_iff.mpr fun d _ => hv d),?_,?_⟩
  · have h : (univ : Finset D).card ≤ B.card := by
      rw [card_univ,Fintype.card_coe]
      exact card_le_card (filter_subset _ _)
    exact (card_union_le _ _).trans (by
      have h₁ := (card_image_le (f := u)).trans h
      have h₂ := (card_image_le (f := v)).trans h
      omega)
  · intro x hx z hz hd
    let d : D := ⟨z-x,mem_filter.mpr ⟨hd,z,hz,x,hx,rfl⟩⟩
    refine ⟨u d,mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
      v d,mem_union_right _ (mem_image_of_mem _ (mem_univ _)),?_⟩
    have e : u d - v d = z - x := he d
    calc
      _ = (u d - v d) + x + v d := by abel
      _ = z + v d := by rw [e]; abel

end Spot.Blueprint
