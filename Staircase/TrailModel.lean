import Staircase.TrailProjection
import Staircase.TrailNormalize
import Staircase.TrailRank

/-! A regular system of records induces a submodular rank on its
coordinate positions. The index of a record can retain multiplicity. -/
open Finset Filter
namespace Green27.M4.Trail
noncomputable section
variable {I : Type} [DecidableEq I] [Fintype I]
  {W A : ℕ → Type} [∀ i, DecidableEq (A i)] {s : Scale} {d : ℝ}
  {S T : ∀ i, Finset (W i)} {L : ∀ i, W i → I → A i} {R : Rank I}

def Reg (s : Scale) (S : ∀ i, Finset (W i)) (L : ∀ i, W i → I → A i)
    (d : ℝ) (R : Rank I) :=
  s.Has (fun i => (S i).card) d ∧ ∀ J : Finset I,
    s.Has (fun i => ((S i).image (proj (L i) J)).card) (R.H J) ∧
    s.Has (fun i => multiplicity (S i) (proj (L i) J)) (d - R.H J)

theorem reg_of_counts [∀ i, Fintype (A i)]
    (hA : ∀ i, Fintype.card (A i) = s.m i)
    (hs : s.Has (fun i => (S i).card) d)
    (h : ∀ J : Finset I, ∃ a : ℝ,
      s.Has (fun i => ((S i).image (proj (L i) J)).card) a ∧
      s.Has (fun i => multiplicity (S i) (proj (L i) J)) (d-a)) :
    ∃ R : Rank I, Reg s S L d R := by
  choose H him hmul using h
  have hempty : H ∅ = 0 := by
    apply le_antisymm
    · apply (him ∅).mono (s.const (c := 1) (by decide))
      refine Eventually.of_forall fun i => card_le_one.mpr ?_
      intro x hx y hy
      obtain ⟨w,_,rfl⟩ := mem_image.mp hx
      obtain ⟨z,_,rfl⟩ := mem_image.mp hy
      exact proj_eq.mpr (by simp)
    · exact (s.const (c := 1) (by decide)).mono (him ∅) (him ∅).1
  have hmono (U V : Finset I) (hu : U ⊆ V) : H U ≤ H V := by
    exact (him U).mono (him V) (Eventually.of_forall fun _ =>
      card_image_of_refines (fun _ _ _ _ he => proj_mono hu he))
  have hsub (U V : Finset I) : H (U ∪ V) + H (U ∩ V) ≤ H U + H V := by
    have t := (hs.pow 2).mono (((him U).mul (him V)).mul ((hmul (U ∩ V)).mul (hmul (U ∪ V))))
      (Eventually.of_forall fun i => projection_bound (S i) (L i) U V)
    norm_num at t
    linarith
  have hone (x : I) : H {x} ≤ 1 := by
    apply (him {x}).mono s.self
    refine Eventually.of_forall fun i => ?_
    rw [← hA i]
    apply le_trans _ (card_le_univ ((S i).image fun w => L i w x))
    apply card_image_of_refines
    intro w _ z _ he
    exact proj_eq.mpr (by simpa using he)
  exact ⟨⟨H,hempty,hmono _ _,hsub,hone⟩,hs,fun J => ⟨him J,hmul J⟩⟩

theorem regular [∀ i, Fintype (A i)]
    (hA : ∀ i, Fintype.card (A i) = s.m i)
    (S : ∀ i, Finset (W i)) (L : ∀ i, W i → I → A i)
    (hs : s.Has (fun i => (S i).card) d) :
    ∃ (T : ∀ i, Finset (W i)) (R : Rank I), (∀ i, T i ⊆ S i) ∧ Reg s T L d R := by
  obtain ⟨T,hT,ht,hr⟩ := normalize_projections s S (fun i J => proj (L i) J) hs
  obtain ⟨R,hreg⟩ := reg_of_counts (L := L) hA ht hr
  exact ⟨T,R,hT,hreg⟩

theorem Reg.projection {B : ℕ → Type} [∀ i, DecidableEq (B i)] (h : Reg s S L d R)
    (J : Finset I) (f : ∀ i, W i → B i)
    (he : ∀ᶠ i in (s.U : Filter ℕ), ∀ x ∈ S i, ∀ y ∈ S i,
      f i x = f i y ↔ ∀ t ∈ J, L i x t = L i y t) :
    s.Has (fun i => ((S i).image (f i)).card) (R.H J) ∧
    s.Has (fun i => multiplicity (S i) (f i)) (d - R.H J) := by
  have eq : ∀ᶠ i in (s.U : Filter ℕ),
      ((S i).image (f i)).card = ((S i).image (proj (L i) J)).card ∧
      multiplicity (S i) (f i) = multiplicity (S i) (proj (L i) J) := by
    filter_upwards [he] with i hi
    constructor
    · exact le_antisymm
        (card_image_of_refines fun x hx y hy e => (hi x hx y hy).mpr (proj_eq.mp e))
        (card_image_of_refines fun x hx y hy e => proj_eq.mpr ((hi x hx y hy).mp e))
    · apply Finset.sup_congr rfl
      intro x hx
      exact congrArg Finset.card (filter_congr fun y hy => (hi y hy x hx).trans proj_eq.symm)
  obtain ⟨⟨p,u⟩,⟨q,v⟩⟩ := h.2 J
  refine ⟨⟨?_,u.congr' ?_⟩,⟨?_,v.congr' ?_⟩⟩
  · filter_upwards [p,eq] with i hi e using e.1.symm ▸ hi
  · filter_upwards [eq] with i e; rw [e.1]
  · filter_upwards [q,eq] with i hi e using e.2.symm ▸ hi
  · filter_upwards [eq] with i e; rw [e.2]

end
end Green27.M4.Trail
