import Staircase.TrailDouble
import Mathlib.Algebra.BigOperators.Option

open Finset Filter
namespace Green27.M4.Trail
noncomputable section

variable {W A B : Type} [DecidableEq A] [DecidableEq B]

lemma multiplicity_product {S : Finset W} {T : Finset (W × W)} (h : T ⊆ S ×ˢ S)
    (f : W → A) (g : W → B) :
    multiplicity T (fun z => (f z.1,g z.2)) ≤ multiplicity S f * multiplicity S g := by
  refine multiplicity_of_bound _ _ fun w _ => ?_
  let U := S.filter fun x => f x = f w.1
  let V := S.filter fun y => g y = g w.2
  have ht : U.card * V.card ≤ multiplicity S f * multiplicity S g :=
    Nat.mul_le_mul (fibre_le_mult ..) (fibre_le_mult ..)
  rw [← card_product] at ht
  apply le_trans _ ht
  apply card_le_card
  intro z hz
  obtain ⟨hz,e⟩ := mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp (h hz)
  exact mem_product.mpr ⟨mem_filter.mpr ⟨h₁,congrArg Prod.fst e⟩,mem_filter.mpr ⟨h₂,congrArg Prod.snd e⟩⟩

lemma image_product_le {S : Finset W} {T : Finset (W × W)} (h : T ⊆ S ×ˢ S)
    (f : W → A) (g : W → B) :
    (T.image fun z => (f z.1,g z.2)).card ≤ (S.image f).card * (S.image g).card := by
  rw [← card_product]
  apply card_le_card
  refine image_subset_iff.mpr ?_
  intro z hz
  obtain ⟨h₁,h₂⟩ := mem_product.mp (h hz)
  exact mem_product.mpr ⟨mem_image_of_mem f h₁,mem_image_of_mem g h₂⟩

variable {k : ℕ} {s : Scale} {T : ℕ → GroupTable k}

theorem initial_expansion (hc : ∀ i, (T i).R.card = s.m i) :
    Nonempty (Expansion s T) := by
  let W (i : ℕ) := ↥(T i).R
  let S (i : ℕ) : Finset (W i) := univ
  let L (i : ℕ) (x : W i) (_ : Unit) : (T i).R := x
  have card (i) : Fintype.card (T i).R = s.m i := by simpa using hc i
  have hs : s.Has (fun i => (S i).card) 1 := by
    have he : (fun i => (S i).card) = s.m := by funext i; simp [S,W,hc]
    rw [he]; exact s.self
  obtain ⟨U,r,_,reg⟩ := regular card S L hs
  let F : Frame s T := ⟨Unit, W, U, L, 1, r, reg⟩
  have h1 : r.H {()} = 1 := by
    have le := reg.1.mono (reg.2 {()}).1 (Eventually.of_forall fun i =>
      (card_image_of_injective (f := proj (L i) {()}) (U i)
        (fun a b he => proj_eq.mp he () (by simp))).ge)
    exact le_antisymm (r.single _) le
  refine ⟨⟨F,Unit,Empty,(),id,Empty.elim,by simp,?_,?_,?_⟩⟩
  · intro J
    by_cases h : () ∈ J
    · have e : J = {()} := by ext i; cases i; simp [h]
      change r.H (J.image id) = _
      simp [e,h1]
    · have e : J = ∅ := by ext i; cases i; simp [h]
      change r.H (J.image id) = _
      simp [e,r.empty]
  · intro J
    have e : J = ∅ := by ext i; exact i.elim
    change r.H ({()} ∪ J.image Empty.elim) = _
    simp [e,h1]
  · refine ⟨0,Eventually.of_forall fun i w _ => ?_⟩
    simpa [F,L] using (zero_ball 1 (T i).E)

namespace Product
variable (E : Expansion s T)
abbrev V := (Bool × E.F.V) ⊕ (Fin k × Bool)
abbrev Rec (i : ℕ) := E.F.W i × E.F.W i

def a (b : Bool) (z : E.F.V) : V E := .inl (b,z)
def x (j : Fin k) (u : Bool) : V E := .inr (j,u)

def input (i : ℕ) (w : Rec E i) : (T i).R × (T i).R :=
  (E.F.L i w.1 E.z,E.F.L i w.2 E.z)

def M : Finset (V E) := {a E false E.z, a E true E.z} ∪
  (univ : Finset (Fin k × Bool)).image Sum.inr

lemma roots (t) : a E t E.z ∈ M E := by
  cases t <;> simp [M]
lemma slots (j t) : x E j t ∈ M E := by
  apply mem_union_right
  exact mem_image_of_mem Sum.inr (mem_univ (j,t))

variable [NeZero k]
abbrev Choice (T : ℕ → GroupTable k) := ∀ i, Tables k (T i).R (T i).E ((T i).n^4)
variable (C : Choice T)
def read (i : ℕ) (w : Rec E i) : V E → (T i).R
  | .inl (false,z) => E.F.L i w.1 z
  | .inl (true,z) => E.F.L i w.2 z
  | .inr (j,false) => ((C i).row j (input E i w)).1
  | .inr (j,true) => ((C i).row j (input E i w)).2

theorem paired {U : ∀ i, Finset (Rec E i)} {r : Rank (V E)}
    (hU : ∀ i, U i ⊆ E.F.S i ×ˢ E.F.S i)
    (hr : Reg s U (read E C) (E.F.d + E.F.d) r) (A B : Finset E.F.V) :
    r.H (A.image (a E false) ∪ B.image (a E true)) = E.F.r.H A + E.F.r.H B := by
  let f i := proj (E.F.L i) A
  let g i := proj (E.F.L i) B
  have h := hr.projection (A.image (a E false) ∪ B.image (a E true))
    (fun i w => (f i w.1,g i w.2)) (by
      refine Eventually.of_forall fun i w _ z _ => ?_
      simp only [Prod.mk.injEq, f,g,proj_eq]
      constructor
      · rintro ⟨h₁,h₂⟩ t ht
        rcases mem_union.mp ht with H|H
        · obtain ⟨q,hq,rfl⟩ := mem_image.mp H
          exact h₁ q hq
        · obtain ⟨q,hq,rfl⟩ := mem_image.mp H
          exact h₂ q hq
      · intro he
        exact ⟨fun t ht => he _ (mem_union_left _ (mem_image_of_mem _ ht)),
          fun t ht => he _ (mem_union_right _ (mem_image_of_mem _ ht))⟩)
  obtain ⟨a1,a2⟩ := E.F.reg.2 A
  obtain ⟨b1,b2⟩ := E.F.reg.2 B
  apply le_antisymm
  · exact h.1.mono (a1.mul b1) (Eventually.of_forall fun i => image_product_le (hU i) _ _)
  · have ht := h.2.mono (a2.mul b2) (Eventually.of_forall fun i =>
      multiplicity_product (hU i) _ _)
    linarith

theorem rows {U : ∀ i, Finset (Rec E i)} {r : Rank (V E)}
    (hr : Reg s U (read E C) (E.F.d + E.F.d) r)
    (hp : ∀ A B, r.H (A.image (a E false) ∪ B.image (a E true)) = E.F.r.H A + E.F.r.H B) :
    r.H (M E) = 2 ∧ ∀ j, r.H ({x E j false} ∪ {x E j true}) = 2 := by
  let B := ({a E false E.z} ∪ {a E true E.z} : Finset (V E))
  have hB : r.H B = 2 := by
    have ht := hp {E.z} {E.z}
    norm_num [B,E.minus.root E.F] at ht ⊢
    exact ht
  have hsub : B ⊆ M E := union_subset (singleton_subset_iff.mpr (roots E false))
    (singleton_subset_iff.mpr (roots E true))
  have hM := hr.projection (M E) (input E) (by
    refine Eventually.of_forall fun i w _ z _ => ?_
    constructor
    · intro e t ht
      rcases mem_union.mp ht with h|h
      · rcases mem_insert.mp h with h|h
        · subst t; exact congrArg Prod.fst e
        · rw [mem_singleton.mp h]; exact congrArg Prod.snd e
      · obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp h
        cases b <;> simp only [read,e]
    · intro e
      exact Prod.ext (e _ (roots E false)) (e _ (roots E true)))
  have eq : r.H (M E) = 2 := by
    have ht := (hr.2 (M E)).1.mono (hr.2 B).1 (by
      refine Eventually.of_forall fun i => card_image_of_refines ?_
      intro w _ z _ he
      have e : input E i w = input E i z := Prod.ext
        (proj_eq.mp he _ (mem_union_left _ (mem_singleton_self _)))
        (proj_eq.mp he _ (mem_union_right _ (mem_singleton_self _)))
      apply proj_eq.mpr
      intro t ht
      rcases mem_union.mp ht with h|h
      · rcases mem_insert.mp h with h|h
        · subst t; exact congrArg Prod.fst e
        · rw [mem_singleton.mp h]; exact congrArg Prod.snd e
      · obtain ⟨⟨j,b⟩,_,rfl⟩ := mem_image.mp h
        cases b <;> simp only [read,e])
    exact le_antisymm (ht.trans_eq hB) (hB.ge.trans (r.mono hsub))
  refine ⟨eq,fun j => ?_⟩
  let J := ({x E j false} ∪ {x E j true} : Finset (V E))
  have hsub' : J ⊆ M E := union_subset (singleton_subset_iff.mpr (slots E j false))
    (singleton_subset_iff.mpr (slots E j true))
  have hy := hr.projection J (fun i w => (C i).row j (input E i w)) (by
    refine Eventually.of_forall fun i w _ z _ => ?_
    constructor
    · intro e t ht
      rcases mem_union.mp ht with h|h
      · rw [mem_singleton.mp h]; exact congrArg Prod.fst e
      · rw [mem_singleton.mp h]; exact congrArg Prod.snd e
    · intro e
      exact Prod.ext (e _ (mem_union_left _ (mem_singleton_self _)))
        (e _ (mem_union_right _ (mem_singleton_self _))))
  have ht := hM.1.mono (hy.1.mul (s.const (c:=2) (by decide))) (by
    refine Eventually.of_forall fun i => ?_
    let Z := (U i).image (input E i)
    have hle : multiplicity Z ((C i).row j) ≤ 2 := by
      apply multiplicity_of_bound
      intro w _
      exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans ((C i).pair_fiber _ _)
    have hu := (card_le_image_mul_multiplicity Z ((C i).row j)).trans (Nat.mul_le_mul_left _ hle)
    simp only [Z,image_image,Function.comp_def] at hu
    exact hu)
  change r.H J = 2
  linarith [r.mono hsub']

end Product
end
end Green27.M4.Trail
