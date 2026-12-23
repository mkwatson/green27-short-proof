import Staircase.TrailProduct
import Staircase.ManyTables

/-! Finite products of records. Regularization preserves every projection
rank on the old coordinates, including the projections mixing copies. -/
open Finset Filter
namespace Green27.M4.Trail.ManyFold
noncomputable section

variable {V I : Type} [DecidableEq V] [DecidableEq I] (r : Rank V)

lemma subadd (A B : Finset V) : r.H (A ∪ B) ≤ r.H A + r.H B := by
  linarith only [r.submod A B, r.nonneg (A ∩ B)]

lemma rank_card (A : Finset V) : r.H A ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [r.empty]
  | @insert x A hx ih =>
    rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,← singleton_union]
    linarith only [subadd r {x} A,r.single x,ih]

lemma replace {A B : Finset V} (h : A ⊆ B) (e : r.H A = r.H B) (C : Finset V) :
    r.H (A ∪ C) = r.H (B ∪ C) := by
  have hc := r.cond_anti C h
  unfold Rank.cond at hc
  rw [union_comm C A,union_comm C B,e] at hc
  exact le_antisymm (r.mono (union_subset_union h (Subset.refl _))) (by linarith only [hc])

lemma all_full [Fintype I] (p : I → V) (Z : Finset V)
    (h : r.H (Z ∪ univ.image p) = (Z.card:ℝ) + Fintype.card I) (J : Finset I) :
    r.H (Z ∪ J.image p) = (Z.card:ℝ) + J.card := by
  have lim (U : Finset I) : r.H (U.image p) ≤ U.card :=
    (rank_card r _).trans (Nat.cast_le.mpr card_image_le)
  have le := subadd r (Z ∪ J.image p) (Jᶜ.image p)
  rw [union_assoc,← image_union,union_compl,h] at le
  have card : (J.card:ℝ) + Jᶜ.card = Fintype.card I := by
    exact_mod_cast card_add_card_compl J
  exact le_antisymm ((subadd r _ _).trans (add_le_add (rank_card r Z) (lim J)))
    (by linarith only [card,le,lim Jᶜ])

lemma full_of_total [Fintype I] (p : I → V) (h : r.H (univ.image p) = Fintype.card I)
    (J : Finset I) : r.H (J.image p) = J.card := by
  simpa using all_full r p ∅ (by simpa using h) J

variable {s : Scale} {h : ℕ}

lemma has_prod {f : Fin h → ℕ → ℕ} {d : Fin h → ℝ} (hf : ∀ t, s.Has (f t) (d t))
    (J : Finset (Fin h)) : s.Has (fun i => ∏ t ∈ J, f t i) (∑ t ∈ J, d t) := by
  induction J using Finset.induction_on with
  | empty => simpa using s.const (c:=1) (by decide)
  | @insert t J ht ih => simpa only [prod_insert ht,sum_insert ht] using (hf t).mul ih

lemma image_bound {W Y : Type} [DecidableEq Y] {S : Finset W}
    {U : Finset (Fin h → W)} (hu : U ⊆ Fintype.piFinset (fun _ => S))
    (f : Fin h → W → Y) :
    (U.image (fun w t => f t (w t))).card ≤ ∏ t, (S.image (f t)).card := by
  classical
  rw [← Fintype.card_piFinset (fun t => S.image (f t))]
  apply card_le_card
  intro v hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  exact Fintype.mem_piFinset.mpr fun t => mem_image_of_mem _ (Fintype.mem_piFinset.mp (hu hw) t)

lemma mult_bound {W Y : Type} [DecidableEq Y] {S : Finset W}
    {U : Finset (Fin h → W)} (hu : U ⊆ Fintype.piFinset (fun _ => S))
    (f : Fin h → W → Y) :
    multiplicity U (fun w t => f t (w t)) ≤ ∏ t, multiplicity S (f t) := by
  classical
  apply multiplicity_of_bound
  intro w _
  let C (t) := S.filter fun z => f t z = f t (w t)
  have le : (Fintype.piFinset C).card ≤ ∏ t, multiplicity S (f t) := by
    rw [Fintype.card_piFinset]
    exact prod_le_prod fun _ _ => fibre_le_mult ..
  apply le_trans _ le
  apply card_le_card
  intro z hz
  obtain ⟨hz,e⟩ := mem_filter.mp hz
  exact Fintype.mem_piFinset.mpr fun t =>
    mem_filter.mpr ⟨Fintype.mem_piFinset.mp (hu hz) t,congrFun e t⟩

variable {T : ℕ → GroupTable 0} {k : ℕ} (E : Expansion s T)
abbrev Choices (T : ℕ → GroupTable 0) (h k : ℕ) :=
  ∀ i, Rows h k (T i).R (T i).E ((T i).n^(h+1))
abbrev Vars (h k : ℕ) := (Fin h × E.F.V) ⊕ (Fin k × Fin h)
abbrev Sample (h i : ℕ) := Fin h → E.F.W i
def copies (h i : ℕ) : Finset (Sample E h i) := Fintype.piFinset (fun _ => E.F.S i)
def a (t : Fin h) (v : E.F.V) : Vars E h k := .inl (t,v)
def x (j : Fin k) (t : Fin h) : Vars E h k := .inr (j,t)
def roots (i : ℕ) (w : Sample E h i) (t : Fin h) := E.F.L i (w t) E.z
def M (h k : ℕ) : Finset (Vars E h k) :=
  univ.image (fun t => a E t E.z) ∪ univ.image Sum.inr

lemma root_mem (t : Fin h) : a E t E.z ∈ M E h k :=
  mem_union_left _ (mem_image_of_mem (fun t => a E t E.z) (mem_univ t))
lemma out_mem (j : Fin k) (t : Fin h) : x E j t ∈ M E h k :=
  mem_union_right _ (mem_image_of_mem Sum.inr (mem_univ (j,t)))

variable (D : Choices T h k)
def read (i : ℕ) (w : Sample E h i) : Vars E h k → (T i).R
  | .inl (t,v) => E.F.L i (w t) v
  | .inr (j,t) => (D i).row j (roots E i w) t

def spread (J : Fin h → Finset E.F.V) : Finset (Vars E h k) :=
  univ.biUnion fun t => (J t).image (a E t)

variable {U : ∀ i, Finset (Sample E h i)} {R : Rank (Vars E h k)}

theorem product_rank (hu : ∀ i, U i ⊆ copies E h i)
    (hr : Reg s U (read E D) (h * E.F.d) R) (J : Fin h → Finset E.F.V) :
    R.H (spread E J) = ∑ t, E.F.r.H (J t) := by
  let f t i := proj (E.F.L i) (J t)
  have test := hr.projection (spread E J) (fun i w t => f t i (w t)) (by
    refine Eventually.of_forall fun i w _ z _ => ?_
    constructor
    · intro e v hv
      obtain ⟨t,_,hv⟩ := mem_biUnion.mp hv
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
      exact proj_eq.mp (congrFun e t) u hu
    · intro e
      funext t
      exact proj_eq.mpr fun u hu =>
        e _ (mem_biUnion.mpr ⟨t,mem_univ _,mem_image_of_mem _ hu⟩))
  have him := has_prod (fun t => (E.F.reg.2 (J t)).1) univ
  have hmu := has_prod (fun t => (E.F.reg.2 (J t)).2) univ
  apply le_antisymm
  · exact test.1.mono him (Eventually.of_forall fun i =>
      image_bound (hu i) (fun t => f t i))
  have low := test.2.mono hmu (Eventually.of_forall fun i =>
    mult_bound (hu i) (fun t => f t i))
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at low
  linarith only [low]

theorem row_rank (hh : 0 < h) (hr : Reg s U (read E D) (h * E.F.d) R)
    (pr : ∀ J, R.H (spread E J) = ∑ t, E.F.r.H (J t)) :
    R.H (M E h k) = h ∧ ∀ j : Fin k, R.H (univ.image (x E j)) = h := by
  let Z : Finset (Vars E h k) := univ.image (fun t => a E t E.z)
  have ze : spread E (k:=k) (h:=h) (fun _ => {E.z}) = Z := by
    ext v
    simp [spread,Z,eq_comm]
  have rz := pr (fun _ => {E.z})
  rw [ze] at rz
  have rz' : R.H Z = h := by simpa [E.minus.root E.F] using rz
  have zsub : Z ⊆ M E h k := subset_union_left
  have hm := hr.projection (M E h k) (roots E) (by
    refine Eventually.of_forall fun i w _ z _ => ?_
    constructor
    · intro e v hv
      rcases mem_union.mp hv with hv|hv
      · obtain ⟨t,_,rfl⟩ := mem_image.mp hv
        exact congrFun e t
      obtain ⟨⟨j,t⟩,_,rfl⟩ := mem_image.mp hv
      simp only [read,e]
    · intro e
      exact funext fun t => e _ (root_mem E t))
  have rm : R.H (M E h k) = h := by
    have le := hm.1.mono (hr.2 Z).1 (by
      refine Eventually.of_forall fun i => card_image_of_refines ?_
      intro w _ z _ e
      exact funext fun t => proj_eq.mp e _ (mem_image_of_mem (fun t => a E t E.z) (mem_univ t)))
    exact le_antisymm (le.trans_eq rz') (rz'.ge.trans (R.mono zsub))
  refine ⟨rm,fun j => ?_⟩
  let Y := univ.image (x E (h:=h) j)
  have ys : Y ⊆ M E h k := image_subset_iff.mpr fun t _ => out_mem E j t
  have hy := hr.projection Y (fun i w => (D i).row j (roots E i w)) (by
    refine Eventually.of_forall fun i w _ z _ => ?_
    constructor
    · intro e v hv
      obtain ⟨t,_,rfl⟩ := mem_image.mp hv
      exact congrFun e t
    · intro e
      exact funext fun t => e _ (mem_image_of_mem _ (mem_univ t)))
  have le := hm.1.mono (hy.1.mul (s.const (c:=h^h) (by positivity))) (by
    refine Eventually.of_forall fun i => ?_
    let S := (U i).image (roots E i)
    have c := (card_le_image_mul_multiplicity S ((D i).row j)).trans
      (Nat.mul_le_mul_left _ ((D i).fibres j S))
    simpa only [S,image_image,Function.comp_def] using c)
  change R.H Y = h
  rw [add_zero,rm] at le
  exact le_antisymm ((R.mono ys).trans_eq rm) le

end
end Green27.M4.Trail.ManyFold
