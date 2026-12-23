import Staircase.TrailMultiplicity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A finite counting proof of submodularity after simultaneous
regularization. It uses maximum fibres only, without a lower cutoff. -/
open Finset
namespace Green27.M4.Trail
variable {W I A B C D : Type} [DecidableEq I] [Fintype I] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] [DecidableEq D]

def proj (L : W → I → A) (U : Finset I) (w : W) (i : I) :=
  if i ∈ U then some (L w i) else none

lemma proj_eq {L : W → I → A} {U : Finset I} {w z : W} :
    proj L U w = proj L U z ↔ ∀ i ∈ U, L w i = L z i := by
  constructor
  · intro h i hi
    simpa [proj,hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ U <;> simp [proj,hi,h]

lemma proj_mono {L : W → I → A} {U V : Finset I} {w z : W}
    (hs : U ⊆ V) (e : proj L V w = proj L V z) :
    proj L U w = proj L U z :=
  proj_eq.mpr fun i hi => proj_eq.mp e i (hs hi)

lemma proj_union {L : W → I → A} {U V : Finset I} {w z : W}
    (hu : proj L U w = proj L U z) (hv : proj L V w = proj L V z) :
    proj L (U ∪ V) w = proj L (U ∪ V) z :=
  proj_eq.mpr fun i hi => (mem_union.mp hi).elim (proj_eq.mp hu i) (proj_eq.mp hv i)

lemma card_image_of_refines {S : Finset W} {f : W → A} {g : W → B}
    (h : ∀ x ∈ S, ∀ y ∈ S, g x = g y → f x = f y) :
    (S.image f).card ≤ (S.image g).card := by
  classical
  have he : ∀ t : ↥(S.image f), ∃ x ∈ S, f x = t.val :=
    fun t => mem_image.mp t.prop
  choose u hu hv using he
  let p (t : ↥(S.image f)) : ↥(S.image g) := ⟨_,mem_image_of_mem g (hu t)⟩
  have hp : Function.Injective p := by
    intro t z e
    exact Subtype.ext ((hv t).symm.trans ((h _ (hu t) _ (hu z) (congrArg Subtype.val e)).trans (hv z)))
  simpa using Fintype.card_le_of_injective p hp

lemma fibre_le_mult (S : Finset W) (f : W → A) (a : A) :
    (S.filter (fun w => f w = a)).card ≤ multiplicity S f := by
  rcases (S.filter fun w => f w = a).eq_empty_or_nonempty with he|⟨w,hw⟩
  · rw [he,card_empty]; exact Nat.zero_le _
  obtain ⟨h1,rfl⟩ := mem_filter.mp hw
  exact le_sup (f := fun x => (S.filter fun y => f y = f x).card) h1

lemma multiplicity_of_bound (S : Finset W) (f : W → A) {n : ℕ}
    (h : ∀ w ∈ S, (S.filter (fun z => f z = f w)).card ≤ n) :
    multiplicity S f ≤ n := Finset.sup_le h

lemma card_via_map {S : Finset W} {T : Finset B} (f : W → A) (g : W → B)
    (hg : ∀ w ∈ S, g w ∈ T)
    (he : ∀ x ∈ S, ∀ y ∈ S, g x = g y → f x = f y) :
    S.card ≤ T.card * multiplicity S f :=
  (card_le_image_mul_multiplicity S f).trans
    (Nat.mul_le_mul_right _ ((card_image_of_refines he).trans
      (card_le_card (image_subset_iff.mpr hg))))

lemma multiplicity_sub {S T : Finset W} (h : T ⊆ S) (f : W → A) :
    multiplicity T f ≤ multiplicity S f :=
  multiplicity_of_bound _ _ fun _ _ => (card_le_card (filter_subset_filter _ h)).trans
    (fibre_le_mult S f _)

lemma mult_image_sum {S : Finset W} (f : W → A) (g : W → B)
    (h : ∀ x ∈ S, ∀ y ∈ S, g x = g y → f x = f y) :
    (∑ a ∈ S.image f, ((S.filter (fun w => f w = a)).image g).card) ≤ (S.image g).card := by
  classical
  let Z (a : A) := (S.filter fun w => f w = a).image g
  have hd : (S.image f : Set A).PairwiseDisjoint Z := by
    intro a _ b _ hn
    apply disjoint_left.mpr
    intro z ha hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he⟩ := mem_image.mp hb
    obtain ⟨hxS,rfl⟩ := mem_filter.mp hx
    obtain ⟨hyS,rfl⟩ := mem_filter.mp hy
    exact hn (h _ hxS _ hyS he.symm)
  rw [← card_biUnion hd]
  apply card_le_card
  exact biUnion_subset.mpr fun _ _ => image_subset_image (filter_subset _ _)

theorem projection_bound (S : Finset W) (L : W → I → A) (U V : Finset I) :
    S.card^2 ≤ ((S.image (proj L U)).card * (S.image (proj L V)).card) *
        (multiplicity S (proj L (U ∩ V)) * multiplicity S (proj L (U ∪ V))) := by
  classical
  let f := proj L (U ∩ V)
  let p := proj L U
  let q := proj L V
  let g := proj L (U ∪ V)
  let T (a : I → Option A) := S.filter fun w => f w = a
  let M := multiplicity S f * multiplicity S g
  have hh (a : I → Option A) (_ : a ∈ S.image f) :
      (T a).card^2 ≤ ((T a).image p).card * (((T a).image q).card * M) := by
    have h1 : (T a).card ≤ multiplicity S f := fibre_le_mult _ _ _
    have h2 : (T a).card ≤ (((T a).image p) ×ˢ ((T a).image q)).card * multiplicity S g := by
      apply (card_via_map (S := T a) (T := ((T a).image p) ×ˢ ((T a).image q)) g (fun w => (p w,q w)) (fun w hw =>
        mem_product.mpr ⟨mem_image_of_mem p hw,mem_image_of_mem q hw⟩) ?_).trans
      · exact Nat.mul_le_mul_left _ (multiplicity_sub (filter_subset _ _) _)
      · intro x _ y _ he
        exact proj_union (congrArg Prod.fst he) (congrArg Prod.snd he)
    rw [card_product] at h2
    rw [sq]
    exact (Nat.mul_le_mul h1 h2).trans_eq (by dsimp only [M]; ring)
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (S.image f)
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _) hh
  have he : (∑ a ∈ S.image f, (T a).card) = S.card :=
    (card_eq_sum_card_fiberwise (f := f) fun _ h => mem_image_of_mem _ h).symm
  rw [he,← sum_mul,← mul_assoc] at h
  have h1 := mult_image_sum (S := S) f p (fun _ _ _ _ hu => proj_mono inter_subset_left hu)
  have h2 := mult_image_sum (S := S) f q (fun _ _ _ _ hv => proj_mono inter_subset_right hv)
  exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul h1 h2))

end Green27.M4.Trail
