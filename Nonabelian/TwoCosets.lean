import Nonabelian.Fibres

/-! Sharp noncommuting witnesses in two distinct cosets of the centre. -/

open Finset Subgroup Filter Group
open Real (log)
open scoped Classical Pointwise IsMulCommutative
namespace Green27.Product
open Coincidence
noncomputable section
variable {G : Type} [Group G] {h k : ℕ} {A : Finset G} {C : Finset (Z G)}

/-- Keep the ordered word of coset representatives and vary the central letters. -/
private lemma lift_central (f : G → Z G) (q : Uniform C h k)
    (mem : ∀ x ∈ A, f x ∈ C)
    (rewrite : ∀ x ∈ A, ∀ z ∈ C, ∃ y ∈ A, f y = z ∧ y = x*(emb (f x))⁻¹ * emb z) :
    Quota A h k := by
  let base (x : G) := x*(emb (f x))⁻¹
  have mul (l : List G) : l.prod = (l.map base).prod * emb (l.map f).sum := by
    induction l with
    | nil => simp [emb]
    | cons x l ih =>
      rw [List.prod_cons, ih,List.map_cons,List.map_cons,List.sum_cons,List.prod_cons,← block]
      simp [base]
  have lift (l : List G) (sub : ∀ x ∈ l, x ∈ A) (v : List (Z G))
      (length : v.length = l.length) (letters : ∀ z ∈ v, z ∈ C) :
      ∃ r : List G, (∀ y ∈ r, y ∈ A) ∧ r.map f = v ∧ r.map base = l.map base := by
    induction l generalizing v with
    | nil => exact ⟨[],by simp,by simpa using (List.length_eq_zero_iff.mp length).symm,rfl⟩
    | cons x l ih =>
      cases v with
      | nil => simp at length
      | cons z v =>
        obtain ⟨y,hy,fy,ey⟩ := rewrite x (sub x (by simp)) z (letters z (by simp))
        have eb : base y = base x := by unfold base; rw [fy,ey]; group
        obtain ⟨r,hr,fr,br⟩ := ih (fun t ht => sub t (by simp [ht])) v
          (by simpa using length) (fun t ht => letters t (by simp [ht]))
        exact ⟨y::r,by simpa using And.intro hy hr,by simp [fy,fr],by simp [eb,br]⟩
  intro l len ml
  have sub : ∀ z ∈ (↑(l.map f) : Multiset (Z G)), z ∈ C := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hz)
    exact mem _ (ml _ hx)
  obtain ⟨W,cw,good⟩ := q (l.map f).sum (by simpa [len] using sum_mem_letters sub)
  have make (m : Multiset (Z G)) (hm : m ∈ W) : ∃ r : List G, (∀ y ∈ r, y ∈ A) ∧
      r.map f = m.toList ∧ r.prod = l.prod := by
    obtain ⟨c,u,s⟩ := good m hm
    obtain ⟨r,hr,fr,br⟩ := lift l ml m.toList (by simp [c,len]) (by simpa using u)
    exact ⟨r,hr,fr,by rw [mul r,mul l,fr,br]; simp [s]⟩
  choose! r hr fr eq using make
  let pack (m : Multiset (Z G)) : Multiset G := ↑(r m)
  have back (m) (hm : m ∈ W) : (pack m).map f = m := by simp [pack,fr m hm]
  refine ⟨W.image pack,?_,?_⟩
  · rw [card_image_of_injOn (show Set.InjOn pack W from fun x hx y hy e =>
      (back x hx).symm.trans ((congrArg (Multiset.map f) e).trans (back y hy)))]
    exact cw
  intro v hv
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hv
  exact ⟨by rw [← Multiset.card_map f,back m hm];exact (good _ hm).1,
    hr m hm,r m,rfl,eq m hm⟩

def Mixed (A : Finset G) := ∃ x ∈ A, ∃ y ∈ A, x*y ≠ y*x

lemma two_translates {x y : G} (ne : x*y ≠ y*x) (nc : C.Nonempty) (q : Uniform C h k) :
    ∃ A : Finset G, A.Nonempty ∧ Mixed A ∧ Quota A h k ∧
      (centralImage A).card ≤ 2 ∧ A.card ≤ 2*C.card := by
  let t (b : Bool) := if b then y else x
  let p (b : Bool) (z : Z G) := t b * emb z
  have pi (b) (z) : π G 1 (p b z) = π G 1 (t b) := by
    have h : π G 1 (emb z) = 1 := by
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [upperCentralSeries_one]
      exact z.toMul.property
    unfold p; rw [map_mul,h,mul_one]
  have distinct : π G 1 x ≠ π G 1 y := by
    intro e
    have h : x⁻¹*y ∈ upperCentralSeries G 1 := QuotientGroup.eq.mp e
    rw [upperCentralSeries_one] at h
    have w := mem_center_iff.mp h x
    apply ne
    calc
      x*y = x*(x*(x⁻¹*y)) := by group
      _ = _ := by rw [w]; group
  have unique {b c : Bool} {z w : Z G} (e : p b z = p c w) : z = w := by
    have d := congrArg (π G 1) e
    rw [pi,pi] at d
    have bc : b = c := by
      cases b <;> cases c
      · rfl
      · exact (distinct d).elim
      · exact (distinct d.symm).elim
      · rfl
    subst c
    exact emb_inj (mul_left_cancel e)
  let A := C.image (p false) ∪ C.image (p true)
  have reprs (a) (ha : a ∈ A) : ∃ b, ∃ z ∈ C, p b z = a := by
    rcases mem_union.mp ha with hx|hy
    · exact ⟨false,mem_image.mp hx⟩
    exact ⟨true,mem_image.mp hy⟩
  have member (b) {z} (hz : z ∈ C) : p b z ∈ A := by
    cases b
    · exact mem_union_left _ (mem_image_of_mem _ hz)
    exact mem_union_right _ (mem_image_of_mem _ hz)
  choose! b f hf ef using reprs
  obtain ⟨z,hz⟩ := nc
  refine ⟨A,⟨_,member false hz⟩,⟨_,member false hz,_,member true hz,?_⟩,?_,?_,?_⟩
  · intro e
    change (x*emb z)*(y*emb z) = (y*emb z)*(x*emb z) at e
    rw [block,block] at e
    exact ne (mul_right_cancel e)
  · apply lift_central f q hf
    intro a ha w hw
    refine ⟨_,member (b a) hw,unique (ef _ (member (b a) hw)),?_⟩
    have e : t (b a) * emb (f a) = a := ef a ha
    change t (b a) * emb w = _
    rw [← eq_mul_inv_iff_mul_eq.mpr e]
  · have u : centralImage A ⊆ univ.image (fun i => π G 1 (t i)) := by
      intro a ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨b v,mem_univ _,(pi (b v) (f v)).symm.trans
        (congrArg (π G 1) (ef v hv))⟩
    exact (card_le_card u).trans (card_image_le.trans (by simp))
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

end
end Green27.Product
