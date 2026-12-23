import Staircase.TrailUniform
import Staircase.TrailProjection
import Staircase.RectangleWidth
import HFold.Projection

/-! The vertices are unordered h-tuples. Cyclic shifts inside each component
recover the input multiset from any one output multiset. -/
open Finset Filter Real Green27.Coincidence
open scoped Pointwise
namespace Green27.M4.Trail.ManyFold
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A R E : Finset G} {h k n L : ℕ}

def bag (u : Fin h → R) : Multiset G := ↑(List.ofFn fun t => (u t).val)

omit [DecidableEq G] in
lemma bag_sum (u : Fin h → R) : (bag u).sum = ∑ t, (u t).val := by
  simp [bag, List.sum_ofFn]

omit [AddCommGroup G] [DecidableEq G] in
lemma bag_mem (u : Fin h → R) : ∀ x ∈ bag u, x ∈ R := by
  intro x hx
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hx)
  exact (u i).property

omit [AddCommGroup G] in
lemma bag_range [Finite G] (u : Multiset G) (hu : u.card = h) (sub : ∀ x ∈ u, x ∈ R) :
    u ∈ Set.range (bag (R := R) (h := h)) := by
  let := Fintype.ofFinite G
  let z := HFold.word u hu
  have ez : (↑(List.ofFn z) : Multiset G) = u := HFold.word_spec ..
  have mem (i) : z i ∈ u := by
    rw [← ez]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact ⟨fun i => ⟨z i, sub _ (mem i)⟩,ez⟩

structure Rows (h k : ℕ) (R E : Finset G) (L : ℕ) where
  row : Fin k → (Fin h → R) → Fin h → R
  err : ∀ j u, (∑ i, (u i : G)) - (∑ i, (row j u i : G)) ∈ ball L E
  distinct : ∀ u, Function.Injective (fun j => bag (row j u))
  recover : ∀ j u v, row j u = row j v → bag u = bag v

def law (h k : ℕ) : TableLaw := fun _ _ _ n R E => Nonempty (Rows h k R E (n^(h+1)))

lemma Rows.fibres (D : Rows h k R E L) (j : Fin k) (U : Finset (Fin h → R)) :
    multiplicity U (D.row j) ≤ h^h := by
  classical
  apply multiplicity_of_bound
  intro u _
  let X := U.filter (fun v => D.row j v = D.row j u)
  let S := (bag u).toFinset
  have hs : S.card ≤ h := (Multiset.toFinset_card_le _).trans (by simp [bag])
  have mem (v : X) (i) : (v.val i).val ∈ S := by
    apply Multiset.mem_toFinset.mpr
    rw [← D.recover j v.val u (mem_filter.mp v.prop).2]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let f (v : X) (i : Fin h) : S := ⟨_,mem v i⟩
  have inj : Function.Injective f := by
    intro a b he
    exact Subtype.ext (funext fun i => Subtype.ext (congrArg (fun z : S => z.val) (congrFun he i)))
  have c := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at c
  exact c.trans (Nat.pow_le_pow_left hs _)

/-- The pair field in the inherited frame is unused. Its quota is zero. -/
lemma reduce (h : ℕ) (hk : 2 ≤ k) (G : Type) [AddCommGroup G] [DecidableEq G]
    (n : ℕ) (R E : Finset G) (hr : law h k G n R E) :
    Classes 0 R E (n^4) ∧ law h k G n R E ∧ ∀ x ∈ R, ∃ y ∈ R, x ≠ y := by
  refine ⟨?_,hr,?_⟩
  · refine ⟨⟨Eq,eq_equivalence⟩,?_,fun _ _ _ _ => ⟨Fin.elim0,fun i => i.elim0,
        fun i => i.elim0,fun i => i.elim0⟩⟩
    intro a _ b _ u _ v _ e
    change a+b = u+v at e
    rw [e,sub_self]
    exact zero_ball ..
  intro x hx
  obtain ⟨D⟩ := hr
  let u : Fin h → R := fun _ => ⟨x,hx⟩
  let j : Fin k := ⟨0,by omega⟩
  let l : Fin k := ⟨1,by omega⟩
  by_contra! bad
  have same (i : Fin k) : D.row i u = u :=
    funext fun t => Subtype.ext (bad _ (D.row i u t).property).symm
  have eq : j = l := D.distinct u (congrArg bag ((same j).trans (same l).symm))
  exact Nat.zero_ne_one (congrArg Fin.val eq)

/-- Move to representatives one letter at a time, staying inside hA. -/
private lemma walk (B : Parts A) (u v : Multiset G) (cu : u.card + v.card = h)
    (su : ∀ x ∈ u, x ∈ A) (sv : ∀ x ∈ v, x ∈ A) :
    (component (h • A) B.E).r (u.sum + v.sum) (u.sum + (v.map B.rep).sum) := by
  induction v using Multiset.induction_on generalizing u with
  | empty => simp only [Multiset.map_zero]; exact (component _ _).refl _
  | cons x v ih =>
    have hx := sv x (by simp)
    have hr := B.sub (B.mem x hx)
    have hv : ∀ z ∈ v, z ∈ A := fun z hz => sv z (by simp [hz])
    have c : (B.rep x ::ₘ u).card + v.card = h := by
      rw [Multiset.card_cons] at cu ⊢
      omega
    have step := ih (B.rep x ::ₘ u) c (by simp [hr]; exact su) hv
    have mem (z : G) (hz : z ∈ A) : z + u.sum + v.sum ∈ h • A := by
      have tot := sum_mem_letters (s := (z ::ₘ u) + v) (by
        intro y hy
        rcases Multiset.mem_add.mp hy with hy|hy
        · exact (Multiset.mem_cons.mp hy).elim (fun e => e.symm ▸ hz) (su y)
        exact hv y hy)
      rw [Multiset.card_add,Multiset.card_cons,Multiset.sum_add,Multiset.sum_cons] at tot
      rw [Multiset.card_cons] at c
      rwa [c] at tot
    have near : B.rep x + u.sum + v.sum - (x + u.sum + v.sum) ∈ ball 4 B.E := by
      rw [add_sub_add_right_eq_sub,add_sub_add_right_eq_sub]
      simpa using neg_ball (ball_mono (by decide : 1 ≤ 4) (ball_one (B.off x hx)))
    simp only [Multiset.map_cons,Multiset.sum_cons] at step ⊢
    rw [← add_assoc,add_comm u.sum,← add_assoc u.sum,add_comm u.sum]
    exact (component _ _).trans (adjacent (mem x hx) (mem _ hr) near) step

/-- Test all occupied fibers at once. A unique ordered split against
a translated component fixes a single inverse for every representation
of the selected total, including repeated letters. -/
theorem component_rich [Finite G] (B : Parts A) (q : Uniform A h k)
    (hl : 4 * (h • A).card ≤ L) (hn : A.card ≤ L)
    (free : ∀ X ⊆ ball L B.E, ∀ Y ⊆ ball L B.E, ¬ Ravel X Y)
    (s : G) (hs : s ∈ h • A) :
    ∃ W : Finset (Multiset G), k ≤ W.card ∧ ∀ u ∈ W, u.card = h ∧
      (∀ z ∈ u, z ∈ B.R) ∧ (component (h • A) B.E).r s u.sum := by
  classical
  let V := h • A
  let c := component V B.E
  let U := V.filter (fun z => c.r s z)
  have hU : U.Nonempty := ⟨s,mem_filter.mpr ⟨hs,c.refl _⟩⟩
  let := Fintype.ofFinite G
  let T := A.image B.rep
  let choices := univ.filter (fun f : G → G => ∀ i ∈ T, f i ∈ A ∧ B.rep (f i) = i)
  let value (f : G → G) := ∑ i ∈ T, (f i - i)
  let X := choices.image value
  let Y := U.image (· - s)
  have hx : X.Nonempty := by
    choose! f hf he using (fun i (hi : i ∈ T) => mem_image.mp hi)
    exact ⟨_,mem_image_of_mem value (mem_filter.mpr ⟨mem_univ f,fun i hi => ⟨hf i hi,he i hi⟩⟩)⟩
  have bound : X ⊆ ball L B.E := by
    intro a ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    apply ball_mono (show T.card*1 ≤ L by rw [mul_one]; exact card_image_le.trans hn)
    apply sum_ball
    intro i hi
    obtain ⟨ha,he⟩ := (mem_filter.mp hf).2 i hi
    exact ball_one (by simpa only [he] using B.off _ ha)
  have bound' : Y ⊆ ball L B.E := by
    intro b hb
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
    exact ball_mono hl (diameter hs (mem_filter.mp ht).1 (mem_filter.mp ht).2)
  have bad := free X bound Y bound'
  have uniq : ¬ ∀ a ∈ X, ∀ b ∈ Y, ∃ c ∈ X, ∃ d ∈ Y, a+b=c+d ∧ a ≠ c :=
    fun e => bad ⟨hx,hU.image _,e⟩
  push Not at uniq
  obtain ⟨a,ha,b,hb,single⟩ := uniq
  obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hb
  obtain ⟨htV,hst⟩ := mem_filter.mp ht
  obtain ⟨W,cw,good⟩ := q t htV
  have restore (u) (hu : u ∈ W) (x : G) (hx : x ∈ u) : f (B.rep x) = x := by
    obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨cv,sub,et⟩ := good _ hu
    have xa := sub x (by simp)
    have ix : B.rep x ∈ T := mem_image_of_mem _ xa
    let z := f (B.rep x)
    have ⟨hz,e⟩ : z ∈ A ∧ B.rep z = B.rep x := (mem_filter.mp hf).2 _ ix
    rw [Multiset.sum_cons] at et
    have nv : z+v.sum ∈ V := by
      have tot := sum_mem_letters (s := z ::ₘ v) (by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl|hy
        · assumption
        exact sub y (by simp [hy]))
      rw [Multiset.card_cons] at cv
      rwa [Multiset.sum_cons,Multiset.card_cons,cv] at tot
    have hd : z+v.sum-t ∈ ball 4 B.E := by
      rw [← et,add_sub_add_right_eq_sub]
      have h := ball_sub (ball_one (B.off z hz)) (ball_one (B.off x xa))
      rw [e,sub_sub_sub_cancel_right] at h
      exact ball_mono (by decide) h
    have hm : z+v.sum ∈ U := mem_filter.mpr ⟨nv,c.trans hst (adjacent htV nv hd)⟩
    let g := Function.update f (B.rep x) x
    have hg : g ∈ choices := by
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases h : i = B.rep x
      · subst i; simpa [g] using xa
      simpa [g,h] using (mem_filter.mp hf).2 i hi
    have diff : value f + x = value g + z := by
      unfold value
      rw [← add_sum_erase T _ ix,← add_sum_erase T (fun i => g i-i) ix]
      have same : ∑ i ∈ T.erase (B.rep x), (g i-i) = ∑ i ∈ T.erase (B.rep x), (f i-i) :=
        sum_congr rfl fun i hi => by simp [g,(mem_erase.mp hi).1]
      rw [same,show g (B.rep x) = x by simp [g]]
      unfold z
      abel
    have equal := single (value g) (mem_image_of_mem value hg) _ (mem_image_of_mem (· - s) hm)
      (by rw [← et,← add_sub_assoc,← add_assoc,diff,add_assoc,add_sub_assoc])
    rw [equal] at diff
    exact (add_left_cancel diff).symm
  have back (u) (hu : u ∈ W) : (u.map B.rep).map f = u := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (g := id) (restore u hu)).trans (Multiset.map_id _)
  refine ⟨W.image (Multiset.map B.rep),?_,?_⟩
  · rwa [card_image_of_injOn (fun a ha b hb he =>
      (back a ha).symm.trans ((congrArg (Multiset.map f) he).trans (back b hb)))]
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨cv,sub,tot⟩ := good _ hv
  refine ⟨by simpa using cv,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    exact B.mem y (sub _ hy)
  apply c.trans hst
  simpa [tot] using walk B 0 v (h := h) (by simpa using cv) (by simp) sub

private lemma component_rich_of_chart (B : Parts A) (q : Uniform A h k)
    (hl : 4 * (h • A).card ≤ L) (chart : Chart B.E L)
    (s : G) (hs : s ∈ h • A) :
    ∃ W : Finset (Multiset G), k ≤ W.card ∧ ∀ u ∈ W, u.card = h ∧
      (∀ z ∈ u, z ∈ B.R) ∧ (component (h • A) B.E).r s u.sum := by
  classical
  let V := h • A
  let c := component V B.E
  let U := V.filter (fun z => c.r s z)
  have hU : U.Nonempty := ⟨s,mem_filter.mpr ⟨hs,c.refl _⟩⟩
  obtain ⟨t,ht,hmax⟩ := U.exists_max_image (fun z => chart.w (z-s)) hU
  obtain ⟨htV,hst⟩ := mem_filter.mp ht
  have near (z) (hz : z ∈ U) : z-s ∈ ball L B.E :=
    ball_mono hl (diameter hs (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  obtain ⟨W,cw,good⟩ := q t htV
  let best (x : G) := ∀ z ∈ A, B.rep x = B.rep z →
    chart.w (z - B.rep z) ≤ chart.w (x - B.rep x)
  have top (u) (hu : u ∈ W) (x : G) (hx : x ∈ u) : best x := by
    intro z hz e
    obtain ⟨v,rfl⟩ := Multiset.exists_cons_of_mem hx
    obtain ⟨cv,sub,et⟩ := good _ hu
    have xa := sub x (by simp)
    rw [Multiset.sum_cons] at et
    have nv : z+v.sum ∈ V := by
      have tot := sum_mem_letters (s := z ::ₘ v) (by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl|hy
        · assumption
        exact sub y (by simp [hy]))
      rw [Multiset.card_cons] at cv
      rwa [Multiset.sum_cons,Multiset.card_cons,cv] at tot
    have hd : z+v.sum-t ∈ ball 4 B.E := by
      rw [← et,add_sub_add_right_eq_sub]
      have h := ball_sub (ball_one (B.off z hz)) (ball_one (B.off x xa))
      rw [e,sub_sub_sub_cancel_right] at h
      exact ball_mono (by decide) h
    have hm : z+v.sum ∈ U := mem_filter.mpr ⟨nv,c.trans hst (adjacent htV nv hd)⟩
    have h1 := chart.add _ (near _ hm) _ (B.off x xa)
    have h2 := chart.add _ (near _ ht) _ (B.off z hz)
    have h3 : z+v.sum-s+(x-B.rep x) = t-s+(z-B.rep z) := by rw [← et,e]; abel
    rw [h3,h2] at h1
    have h4 : chart.w (z+v.sum-s) ≤ chart.w (t-s) := hmax _ hm
    linarith
  let S := {x | x ∈ A ∧ best x}
  have inj : Set.InjOn B.rep S := by
    intro x hx y hy e
    have hw := le_antisymm (hy.2 x hx.1 e.symm) (hx.2 y hy.1 e)
    have hd := chart.inj (B.off x hx.1) (B.off y hy.1) hw
    rw [e] at hd
    exact sub_left_injective hd
  have restore : ∃ f : G → G, ∀ x ∈ S, f (B.rep x) = x := by
    let f (a : G) := if hf : ∃ x ∈ S, B.rep x = a then hf.choose else a
    refine ⟨f,fun x hx => ?_⟩
    have h : ∃ y ∈ S, B.rep y = B.rep x := ⟨x,hx,rfl⟩
    rw [show f (B.rep x) = h.choose by simp [f,h]]
    exact inj h.choose_spec.1 hx h.choose_spec.2
  obtain ⟨f,hf⟩ := restore
  have back (u) (hu : u ∈ W) : (u.map B.rep).map f = u := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (g := id) (fun x hx =>
      hf x ⟨(good u hu).2.1 x hx,top u hu x hx⟩)).trans (Multiset.map_id _)
  refine ⟨W.image (Multiset.map B.rep),?_,?_⟩
  · rwa [card_image_of_injOn (fun a ha b hb he =>
      (back a ha).symm.trans ((congrArg (Multiset.map f) he).trans (back b hb)))]
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  obtain ⟨cv,sub,tot⟩ := good _ hv
  refine ⟨by simpa using cv,?_,?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    exact B.mem y (sub _ hy)
  apply c.trans hst
  simpa [tot] using walk B 0 v (h := h) (by simpa using cv) (by simp) sub

private theorem make_rows_of_component [Finite G] [NeZero k] (B : Parts A)
    (hl : 4 * (h • A).card ≤ L)
    (rich : ∀ s ∈ h • A, ∃ W : Finset (Multiset G), k ≤ W.card ∧ ∀ u ∈ W,
      u.card = h ∧ (∀ z ∈ u, z ∈ B.R) ∧ (component (h • A) B.E).r s u.sum) :
    Nonempty (Rows h k B.R B.E L) := by
  classical
  let U := Set.range (bag (h := h) (R := B.R))
  let c := component (h • A) B.E
  let f (u : U) : Quotient c := Quotient.mk c u.val.sum
  have mem (u : U) : u.val.sum ∈ h • A := by
    obtain ⟨v,ev⟩ := u.prop
    rw [← ev]
    have ht := sum_mem_letters (s := bag v) (fun x hx => B.sub (bag_mem v _ hx))
    simpa [bag] using ht
  have ht (u : U) : ∃ g : Fin k → U, Function.Injective g ∧ ∀ j, f (g j) = f u := by
    obtain ⟨W,hW,good⟩ := rich _ (mem u)
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
    let v (i : Fin k) := e (Fin.castLE hW i)
    let g (i : Fin k) : U := ⟨(v i).val,bag_range _ (good _ (v i).prop).1 (good _ (v i).prop).2.1⟩
    refine ⟨g,?_,fun j => Quotient.sound (c.symm (good _ (v j).prop).2.2)⟩
    intro a b he
    have ev : v a = v b := Subtype.ext (congrArg (fun z : U => z.val) he)
    exact Fin.ext (congrArg (fun z : Fin W.card => z.val) (e.injective ev))
  obtain ⟨σ,_,dis,eq⟩ := successors f ht
  let pack (v : Fin h → B.R) : U := ⟨bag v,v,rfl⟩
  have exists_out (u : U) : ∃ v : Fin h → B.R, bag v = u.val := u.prop
  choose out hout using exists_out
  let row j v := out (σ j (pack v))
  have key (j v) : bag (row j v) = (σ j (pack v)).val := hout _
  refine ⟨⟨row,?_,?_,?_⟩⟩
  · intro j v
    rw [← bag_sum,← bag_sum,key]
    exact ball_mono hl (diameter (mem (σ j (pack v))) (mem (pack v))
      (show c.r _ _ from Quotient.exact (eq j (pack v))))
  · intro u a b he
    apply dis (pack u)
    exact Subtype.ext ((key a u).symm.trans (he.trans (key b u)))
  intro j u v he
  have t := (σ j).injective (show σ j (pack u) = σ j (pack v) from
    Subtype.ext ((key j u).symm.trans ((congrArg bag he).trans (key j v))))
  exact congrArg Subtype.val t

theorem make_rows_of_no_ravel [Finite G] [NeZero k] (B : Parts A) (q : Uniform A h k)
    (hl : 4 * (h • A).card ≤ L) (hn : A.card ≤ L)
    (free : ∀ X ⊆ ball L B.E, ∀ Y ⊆ ball L B.E, ¬ Ravel X Y) :
    Nonempty (Rows h k B.R B.E L) :=
  make_rows_of_component B hl (component_rich B q hl hn free)

theorem make_rows [Finite G] [NeZero k] (B : Parts A) (q : Uniform A h k)
    (hl : 4 * (h • A).card ≤ L) (chart : Chart B.E L) :
    Nonempty (Rows h k B.R B.E L) :=
  make_rows_of_component B hl (component_rich_of_chart B q hl chart)

end
end Green27.M4.Trail.ManyFold
