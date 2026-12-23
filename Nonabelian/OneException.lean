module

public import Nonabelian.Swap

@[expose] public section

/-! Quantitative version of the two-unique-products argument. -/
open Finset
open scoped Classical Pointwise
namespace Green27.Product
variable {G : Type*} [Group G] {A B : Finset G}

private lemma unique_of_no_change {x y : G}
    (bad : ¬∃ u ∈ A, ∃ v ∈ B, x*y = u*v ∧ x ≠ u) :
    UniqueMul A B x y := by
  intro u v hu hv e
  have eq : x = u := by_contra fun ne => bad ⟨u,hu,v,hv,e.symm,ne⟩
  subst u
  exact ⟨rfl,mul_left_cancel e⟩

/-- If only the identity can be unique, a rectangle with at most
|A||B| letters on each side has no unique products. -/
theorem one_exception (size : 1 < A.card * B.card)
    (only : ∀ a ∈ A, ∀ b ∈ B, UniqueMul A B a b → a*b = 1) :
    ∃ E F : Finset G, E.Nonempty ∧ F.Nonempty ∧ Repeats E F ∧
      E.card ≤ A.card*B.card ∧ F.card ≤ A.card*B.card := by
  have big := Nat.one_lt_mul_iff.mp size
  have na := card_pos.mp big.1
  have nb := card_pos.mp big.2.1
  by_cases h : Repeats A B
  · exact ⟨A,B,na,nb,h,Nat.le_mul_of_pos_right _ big.2.1,Nat.le_mul_of_pos_left _ big.1⟩
  unfold Repeats at h
  push Not at h
  obtain ⟨a,ha,b,hb,hu⟩ := h
  have u : UniqueMul A B a b := by
    intro x y hx hy e
    have eq := hu x hx y hy e.symm
    subst x
    exact ⟨rfl,mul_left_cancel e⟩
  have ab := only a ha b hb u
  have eb : b = a⁻¹ := mul_left_cancel (ab.trans (mul_inv_cancel a).symm)
  have ba : b*a = 1 := by rw [eb,inv_mul_cancel]
  let L (x y : G) := y⁻¹*b*x
  let R (x y : G) := y*a*x⁻¹
  let E := (A ×ˢ B).image fun p => L p.1 p.2
  let F := (A ×ˢ B).image fun p => R p.1 p.2
  have left {x y} (hx : x ∈ A) (hy : y ∈ B) : L x y ∈ E :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have right {x y} (hx : x ∈ A) (hy : y ∈ B) : R x y ∈ F :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have central (y x : G) : L a y * R x b = (x*y)⁻¹ := by
    simp only [L,R,mul_assoc y⁻¹,ba,mul_one,one_mul,mul_inv_rev]
  refine ⟨E,F,⟨_,left ha hb⟩,⟨_,right ha hb⟩,?_,
    card_image_le.trans (card_product _ _).le,card_image_le.trans (card_product _ _).le⟩
  intro e he f hf
  by_contra bad
  have one := unique_of_no_change bad
  obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp he
  obtain ⟨⟨z,w⟩,hzw,rfl⟩ := mem_image.mp hf
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  obtain ⟨hz,hw⟩ := mem_product.mp hzw
  dsimp only at hx hy hz hw one
  have mid : UniqueMul A B x w := by
    intro i j hi hj eq
    have p : L i y * R z j = L x y * R z w := by
      unfold L R
      simp only [mul_assoc]
      rw [← mul_assoc i,eq,mul_assoc]
    have k : L i y = L x y := (one (left hi hy) (right hz hj) p).1
    have ei : i = x := mul_left_cancel k
    subst i
    exact ⟨rfl,mul_left_cancel eq⟩
  obtain ⟨ex,ew⟩ := u hx hw ((only _ hx _ hw mid).trans ab.symm)
  subst x w
  have outer : UniqueMul A B z y := by
    intro i j hi hj eq
    have p : L a j * R i b = L a y * R z b := by rw [central,central,eq]
    have k : L a j = L a y := (one (left ha hj) (right hi hb) p).1
    have ej : j = y := inv_injective (mul_right_cancel (mul_right_cancel k))
    subst j
    exact ⟨mul_right_cancel eq,rfl⟩
  obtain ⟨ez,ey⟩ := u hz hy ((only _ hz _ hy outer).trans ab.symm)
  subst z y
  rcases big.2.2 with hA|hB
  · obtain ⟨c,hc,d⟩ := exists_mem_ne hA a
    have p : L c b * R c b = L a b * R a b := by simp [L,R,ba,ab]
    exact d (mul_left_cancel (show L c b = L a b from (one (left hc hb) (right hc hb) p).1))
  obtain ⟨c,hc,d⟩ := exists_mem_ne hB b
  have p : L a c * R a c = L a b * R a b := by
    unfold L R; rw [eb]; group
  exact d (mul_right_cancel (mul_right_cancel
    (show R a c = R a b from (one (left ha hc) (right ha hc) p).2)))

end Green27.Product
