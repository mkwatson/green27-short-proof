import Staircase.TrailFrame
import Staircase.TrailTripleBounds
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.BigOperators

/-! Cancel the common positions of two copies. The test on a word
splits into tests on the two copies from which its letters came. -/
open Finset Filter
namespace Green27.M4.Trail.Cancel
noncomputable section

variable {A B W W' P N : Type} [DecidableEq A] [DecidableEq B]
  [Fintype P] [DecidableEq P] [Fintype N] [DecidableEq N]

abbrev Slot (S : Finset P) (N : Type) := ↥(Sᶜ) ⊕ N

def keep {S : Finset P} (J : Finset (Slot S N)) : Finset P :=
  J.toLeft.image Subtype.val

lemma keep_disjoint {S : Finset P} (J : Finset (Slot S N)) : Disjoint (keep J) S := by
  refine disjoint_left.mpr ?_
  intro j hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hj
  exact mem_compl.mp x.prop

lemma keep_card {S : Finset P} (J : Finset (Slot S N)) :
    (keep J).card + J.toRight.card = J.card := by
  unfold keep
  rw [card_image_of_injective _ Subtype.val_injective,card_toLeft_add_card_toRight]

def word (S : Finset P) (p : W → P → A) (n : W → N → A) (u v : W' → W) (t : W') :
    Slot S N → A := Sum.elim (fun j => p (u t) j.val) (n (v t))

lemma refine_mult (U : Finset W) (f : W → A) (g : W → B)
    (h : ∀ t z, f t = f z → g t = g z) : multiplicity U f ≤ multiplicity U g := by
  refine multiplicity_of_bound _ _ fun t _ => le_trans ?_ (fibre_le_mult U g (g t))
  exact card_le_card (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,h z t (mem_filter.mp hz).2⟩)

lemma test (U : Finset W') (M : W' → B) (S : Finset P)
    (p : W → P → A) (n : W → N → A) (u v : W' → W) (J : Finset (Slot S N)) :
    multiplicity U (fun t => (M t,proj (word S p n u v) J t)) ≤
      multiplicity U (fun t => (M t,proj p (keep J) (u t),proj n J.toRight (v t))) := by
  apply refine_mult
  intro t z e
  have h := proj_eq.mp (congrArg Prod.snd e)
  have hM : M t = M z := congrArg Prod.fst e
  refine Prod.ext hM (Prod.ext (proj_eq.mpr ?_) (proj_eq.mpr ?_))
  · intro j hj
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hj
    exact h _ (mem_toLeft.mp ha)
  · exact fun j hj => h _ (mem_toRight.mp hj)

lemma mult_triples {C : Type} [DecidableEq C]
    (S : Finset W) (f : W → A) (g : W → B) (x : W → C) :
    multiplicity (triples S f g) (fun t => x t.1) ≤
      multiplicity S x * (multiplicity S f * multiplicity S g) := by
  classical
  apply multiplicity_of_bound
  intro t _
  let Z := S.filter fun w => x w = x t.1
  have h : (triples S f g).filter (fun z => x z.1 = x t.1) ⊆ triples S f g := filter_subset _ _
  have hi : ((triples S f g).filter (fun z => x z.1 = x t.1)).image Prod.fst ⊆ Z := by
    intro a ha
    obtain ⟨⟨a,u,v⟩,hz,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨(mem_triples.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
  apply (card_le_image_mul_multiplicity _ Prod.fst).trans
  exact Nat.mul_le_mul ((card_le_card hi).trans (fibre_le_mult _ _ _))
    ((multiplicity_sub h _).trans (triples_first_multiplicity_le S f g))

lemma first_image {C : Type} [DecidableEq C]
    (S : Finset W) (f : W → A) (g : W → B) (x : W → C) :
    (triples S f g).image (fun t => x t.1) = S.image x := by
  ext c
  constructor
  · intro e
    obtain ⟨⟨w,u,v⟩,hw,hx⟩ := mem_image.mp e
    exact mem_image.mpr ⟨w,(mem_triples.mp hw).1,hx⟩
  · intro e
    obtain ⟨w,hw,rfl⟩ := mem_image.mp e
    exact mem_image.mpr ⟨(w,w,w),mem_triples.mpr ⟨hw,hw,hw,rfl,rfl⟩,rfl⟩

lemma sum_word {G : Type} [AddCommGroup G] {R : Finset G}
    (S : Finset P) (p : W → P → R) (n : W → N → R) (u v : W' → W) (t : W') :
    (∑ j, (word (A:=↥R) S p n u v t j).val) =
      (∑ j ∈ Sᶜ, (p (u t) j : G)) + ∑ j, (n (v t) j : G) := by
  rw [Fintype.sum_sum_type]
  exact congrArg (fun z => z + ∑ j, (n (v t) j : G))
    (sum_attach Sᶜ (fun j => (p (u t) j : G)))

lemma cancel_words {G : Type} [AddCommGroup G] [DecidableEq G] {R E : Finset G}
    {m c d : ℕ} (hm : 2 ≤ m) (S : Finset P) (p : W → P → R) (n n' : W → N → R)
    (x y : W → R) {w u v : W}
    (hu : (x w,proj p S w) = (x u,proj p S u))
    (hv : (y w,proj p S w) = (y v,proj p S v))
    (hx : (x u : G) - ((∑ j, (p u j : G)) - ∑ j, (n u j : G)) ∈ ball (m^c) E)
    (hy : (y v : G) - ((∑ j, (p v j : G)) - ∑ j, (n' v j : G)) ∈ ball (m^d) E) :
    (x w : G) - (y w : G) -
      ((∑ j, (word (A:=↥R) S p n' (fun t : W × W × W => t.2.1) (fun t => t.2.2) (w,u,v) j).val) -
       ∑ j, (word (A:=↥R) S p n (fun t : W × W × W => t.2.2) (fun t => t.2.1) (w,u,v) j).val) ∈
      ball (m^(c+d+1)) E := by
  have hrad : m^c + m^d ≤ m^(c+d+1) := by
    rw [pow_succ]
    calc
      _ ≤ m^(c+d) + m^(c+d) := Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega))
      _ = m^(c+d)*2 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hm
  have he : (∑ j ∈ S, (p u j : G)) = ∑ j ∈ S, (p v j : G) := by
    have h : proj p S u = proj p S v := (congrArg Prod.snd hu).symm.trans (congrArg Prod.snd hv)
    exact sum_congr rfl fun j hj => congrArg Subtype.val (proj_eq.mp h j hj)
  rw [sum_word,sum_word,show x w = x u from congrArg Prod.fst hu,show y w = y v from congrArg Prod.fst hv]
  rw [← sum_add_sum_compl S (fun j => (p u j : G)),he] at hx
  rw [← sum_add_sum_compl S (fun j => (p v j : G))] at hy
  apply ball_mono hrad
  convert ball_sub hx hy using 1
  abel

end
end Green27.M4.Trail.Cancel
