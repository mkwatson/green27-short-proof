import Nonabelian.Cross
import Nonabelian.Swap
import Mathlib.GroupTheory.Abelianization.Defs

/-! Finite solvable groups admit ordered unique products on all small rectangles. -/
open Finset Subgroup
open scoped Classical Pointwise
namespace Green27.Product
noncomputable section

variable {G : Type} [Group G] {A B : Finset G}

private abbrev F (H : Subgroup G) := Additive (Abelianization H)

private def coord (H : Subgroup G) (x : G) : F H :=
  if h : x ∈ H then Additive.ofMul (Abelianization.of (⟨x,h⟩ : H)) else 0

private lemma coord_iff (H : Subgroup G) {x y : G} (hx : x ∈ H) (hy : y ∈ H)
    (e : coord H x = coord H y) : x⁻¹*y ∈ ⁅H,H⁆ ∧ x*y⁻¹ ∈ ⁅H,H⁆ := by
  let u : H := ⟨x,hx⟩
  let v : H := ⟨y,hy⟩
  rw [coord,coord,dite_eq_left hx,dite_eq_left hy] at e
  have eq : Abelianization.of u = Abelianization.of v := Additive.ofMul.injective e
  rw [← H.map_subtype_commutator,← Abelianization.ker_of]
  exact ⟨⟨u⁻¹*v,by rw [SetLike.mem_coe,MonoidHom.mem_ker,map_mul,map_inv,eq,inv_mul_cancel],rfl⟩,
    ⟨u*v⁻¹,by rw [SetLike.mem_coe,MonoidHom.mem_ker,map_mul,map_inv,eq,mul_inv_cancel],rfl⟩⟩

private lemma coord_pair (H : Subgroup G) {x y u v : G} (hx : x ∈ H) (hy : y ∈ H)
    (hu : u ∈ H) (hv : v ∈ H) (e : x*y = u*v) :
    coord H x + coord H y = coord H u + coord H v := by
  simp only [coord,dite_eq_left hx,dite_eq_left hy,dite_eq_left hu,dite_eq_left hv]
  apply Additive.toMul.injective
  change Abelianization.of (⟨x,hx⟩ : H) * Abelianization.of (⟨y,hy⟩ : H) =
    Abelianization.of (⟨u,hu⟩ : H) * Abelianization.of (⟨v,hv⟩ : H)
  rw [← map_mul,← map_mul]
  exact congrArg _ (Subtype.ext e)

variable [Finite G] [Group.IsSolvable G]

private theorem descend (H : Subgroup G) (na : A.Nonempty) (nb : B.Nonempty)
    (ha : ∀ x ∈ A, ∀ y ∈ A, x⁻¹*y ∈ H) (hb : ∀ x ∈ B, ∀ y ∈ B, x*y⁻¹ ∈ H)
    (hp : 8^(A.card+B.card+3) < (Nat.card G).minFac) :
    ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b := by
  induction H using WellFoundedLT.induction generalizing A B with
  | ind H ih =>
    obtain ⟨a,ha'⟩ := na
    obtain ⟨b,hb'⟩ := nb
    by_cases trivial : H = ⊥
    · subst H
      exact ⟨a,ha',b,hb',fun _ _ hx hy _ =>
        ⟨inv_mul_eq_one.mp (ha _ hx _ ha'),mul_inv_eq_one.mp (hb _ hy _ hb')⟩⟩
    let f (x : G) := coord H (a⁻¹*x)
    let g (y : G) := coord H (y*b⁻¹)
    let S := insert 0 (A.image f ∪ B.image g)
    have size : S.card+2 ≤ A.card+B.card+3 := by
      have := card_insert_le (0 : F H) (A.image f ∪ B.image g)
      have := card_union_le (A.image f) (B.image g)
      have := card_image_le (f := f) (s := A)
      have := card_image_le (f := g) (s := B)
      unfold S
      omega
    have dv : Nat.card (F H) ∣ Nat.card G :=
      (card_quotient_dvd_card (_root_.commutator H)).trans (card_subgroup_dvd_card _)
    have : Finite (F H) := (inferInstance : Finite (H ⧸ _root_.commutator H))
    obtain ⟨w,inj,pres⟩ := chart3 S (mem_insert_self ..) dv
      ((Nat.pow_le_pow_right (by decide : 0 < 8) size).trans_lt hp)
    have hf (x) (hx : x ∈ A) : f x ∈ S :=
      mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx))
    have hg (y) (hy : y ∈ B) : g y ∈ S :=
      mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hy))
    obtain ⟨x,hx,mx⟩ := A.exists_max_image (fun x => w (f x)) ⟨a,ha'⟩
    obtain ⟨y,hy,my⟩ := B.exists_max_image (fun y => w (g y)) ⟨b,hb'⟩
    let U := A.filter fun u => w (f u) = w (f x)
    let V := B.filter fun v => w (g v) = w (g y)
    have hu : ∀ i ∈ U, ∀ j ∈ U, i⁻¹*j ∈ ⁅H,H⁆ := by
      intro i hi j hj
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      obtain ⟨hj,ej⟩ := mem_filter.mp hj
      have r := (coord_iff H (ha _ ha' _ hi) (ha _ ha' _ hj)
        (inj (hf _ hi) (hf _ hj) (ei.trans ej.symm))).1
      rwa [show (a⁻¹*i)⁻¹*(a⁻¹*j) = i⁻¹*j by group] at r
    have hv : ∀ i ∈ V, ∀ j ∈ V, i*j⁻¹ ∈ ⁅H,H⁆ := by
      intro i hi j hj
      obtain ⟨hi,ei⟩ := mem_filter.mp hi
      obtain ⟨hj,ej⟩ := mem_filter.mp hj
      have r := (coord_iff H (hb _ hi _ hb') (hb _ hj _ hb')
        (inj (hg _ hi) (hg _ hj) (ei.trans ej.symm))).2
      rwa [show i*b⁻¹*(j*b⁻¹)⁻¹ = i*j⁻¹ by group] at r
    have sz : U.card+V.card+3 ≤ A.card+B.card+3 :=
      Nat.add_le_add (Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)) le_rfl
    obtain ⟨r,hr,s,hs,uniq⟩ := ih (A := U) (B := V) _ (Group.IsSolvable.commutator_lt_of_ne_bot trivial)
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩ hu hv
      ((Nat.pow_le_pow_right (by decide : 0 < 8) sz).trans_lt hp)
    obtain ⟨hr',er⟩ := mem_filter.mp hr
    obtain ⟨hs',es⟩ := mem_filter.mp hs
    refine ⟨r,hr',s,hs',?_⟩
    intro u v um vm e
    have sum := coord_pair H (ha _ ha' _ um) (hb _ vm _ hb') (ha _ ha' _ hr')
      (hb _ hs' _ hb') (by rw [mul_assoc,← mul_assoc u v,e]; simp only [mul_assoc])
    have hz : 0 ∈ S := mem_insert_self ..
    have eq := pres _ (hf _ um) _ (hg _ vm) _ hz _ (hf _ hr') _ (hg _ hs') _ hz
      (congrArg (· + 0) sum)
    have := mx _ um
    have := my _ vm
    exact uniq (mem_filter.mpr ⟨um,by omega⟩) (mem_filter.mpr ⟨vm,by omega⟩) e

theorem solvable_unique (na : A.Nonempty) (nb : B.Nonempty)
    (hp : 8^(A.card+B.card+3) < (Nat.card G).minFac) :
    ∃ a ∈ A, ∃ b ∈ B, UniqueMul A B a b :=
  descend ⊤ na nb (by simp) (by simp) hp

theorem solvable_ordered (na : A.Nonempty) (nb : B.Nonempty) (h : Repeats A B) :
    (Nat.card G).minFac ≤ 8^(A.card+B.card+3) := by
  by_contra! bad
  obtain ⟨a,ha,b,hb,u⟩ := solvable_unique na nb bad
  obtain ⟨c,hc,d,hd,e,ne⟩ := h _ ha _ hb
  exact ne (u hc hd e.symm).1.symm

end
end Green27.Product
