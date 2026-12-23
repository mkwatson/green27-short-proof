module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

/-! At one step of the upper central series, record differences in a central
section. A change of multiplication order contributes just one offset. -/

open Finset Subgroup
open scoped IsMulCommutative Classical
namespace Green27.Product
noncomputable section
variable {G L : Type} [Group G] [Group L] {A B : Finset G} {a b x y : G} {n : ℕ}

def Near (A : Finset G) (n : ℕ) :=
  ∀ x ∈ A, ∀ y ∈ A, x⁻¹*y ∈ upperCentralSeries G n

lemma Near.zero (h : Near A 0) (ha : a ∈ A) (hx : x ∈ A) : a = x :=
  inv_mul_eq_one.mp (show a⁻¹*x = 1 from h a ha x hx)

lemma near_top [Group.IsNilpotent G] (A : Finset G) : Near A (Group.nilpotencyClass G) := by
  intro _ _ _ _
  rw [Subgroup.upperCentralSeries_nilpotencyClass]
  trivial

abbrev Z (L : Type) [Group L] := Additive (center L)
abbrev Section (G : Type) [Group G] (n : ℕ) := Z (G ⧸ upperCentralSeries G n)

lemma section_dvd (G : Type) [Group G] (n : ℕ) :
    Nat.card (Section G n) ∣ Nat.card G :=
  dvd_trans (card_subgroup_dvd_card (center (G ⧸ upperCentralSeries G n)))
    (card_quotient_dvd_card _)

def emb (x : Z L) : L := x.toMul.val

lemma emb_inj : Function.Injective (emb (L := L)) := by
  intro x y h
  exact Additive.toMul.injective (Subtype.ext h)

lemma emb_add (x y : Z L) : emb (x+y) = emb x * emb y := rfl

def part (g : L) : Z L := if h : g ∈ center L then Additive.ofMul ⟨g,h⟩ else 0

lemma part_emb (z : Z L) : part (emb z) = z := by
  rw [part,dite_eq_left (show emb z ∈ center L from z.toMul.property)]
  rfl

abbrev π (G : Type) [Group G] (n : ℕ) := QuotientGroup.mk' (upperCentralSeries G n)

def label (n : ℕ) (a x : G) : Section G n := part (π G n (a⁻¹*x))

lemma Near.split (h : Near A (n+1)) (ha : a ∈ A) (hx : x ∈ A) :
    π G n x = π G n a * emb (label n a x) := by
  have hz : π G n (a⁻¹*x) ∈ center (G ⧸ upperCentralSeries G n) := by
    change a⁻¹*x ∈ comap (π G n) (center (G ⧸ upperCentralSeries G n))
    rw [π, ← upperCentralSeriesStep_eq_comap_center]
    exact h a ha x hx
  rw [label,part,dite_eq_left hz]
  change _ = π G n a * π G n (a⁻¹*x)
  rw [map_mul,map_inv,mul_inv_cancel_left]

lemma label_self (n : ℕ) (a : G) : label n a a = 0 := by
  rw [label, inv_mul_cancel, map_one]
  exact part_emb 0

lemma Near.down (h : Near A (n+1)) (ha : a ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (e : label n a x = label n a y) : x⁻¹*y ∈ upperCentralSeries G n := by
  apply (QuotientGroup.eq_one_iff _).mp
  change π G n (x⁻¹*y) = 1
  rw [map_mul,map_inv,h.split ha hx,h.split ha hy,e,inv_mul_cancel]

lemma block {u v : L} {p q : Z L} :
    (u*emb p)*(v*emb q) = u*v*emb (p+q) := by
  have e : v*emb p = emb p*v := mem_center_iff.mp p.toMul.property _
  rw [emb_add, mul_assoc, ← mul_assoc (emb p), ← e]
  simp only [mul_assoc]

lemma Near.product (h : Near A (n+1)) (ha : a ∈ A) (hx : x ∈ A) (hy : y ∈ A) :
    π G n (x*y) = π G n a * π G n a * emb (label n a x + label n a y) := by
  rw [map_mul,h.split ha hx,h.split ha hy,block]

lemma Near.preserve (h : Near A (n+1)) (ha : a ∈ A)
    {u v : G} (hx : x ∈ A) (hy : y ∈ A) (hu : u ∈ A) (hv : v ∈ A) (e : x*y = u*v) :
    label n a x + label n a y = label n a u + label n a v := by
  have f := congrArg (π G n) e
  rw [h.product ha hx hy,h.product ha hu hv] at f
  exact emb_inj (mul_left_cancel f)

def oriented (i : Bool) (x y : G) := if i then y*x else x*y

private lemma order_shift (u v : L) :
    ∃ d : Bool → Z L, ∀ (i j : Bool) (p q : Z L),
      oriented i u v * emb p = oriented j u v * emb q → p + d i = q + d j := by
  let z := part ((u*v)⁻¹*(v*u))
  have step (p q : Z L) (e : u*v * emb p = v*u * emb q) : p = q+z := by
    have e' : (u*v)⁻¹*(v*u) = emb (p-q) := by
      rw [sub_eq_add_neg, emb_add]
      change _ = emb p * (emb q)⁻¹
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, e, mul_inv_cancel_right]
    have dz : z = p-q := by unfold z; rw [e', part_emb]
    rw [dz]; abel
  refine ⟨fun i => if i then z else 0,?_⟩
  intro i j p q e
  cases i <;> cases j <;> simp only [oriented, Bool.false_eq_true, ite_false, ite_true,
    add_zero] at e ⊢
  · exact emb_inj (mul_left_cancel e)
  · exact step p q e
  · exact (step q p e.symm).symm
  · rw [emb_inj (mul_left_cancel e)]

lemma two_orders (h : Near A (n+1)) (k : Near B (n+1)) (ha : a ∈ A) (hb : b ∈ B) :
    ∃ d : Bool → Section G n, ∀ i j, ∀ x ∈ A, ∀ y ∈ B, ∀ u ∈ A, ∀ v ∈ B,
      oriented i x y = oriented j u v →
      label n a x + label n b y + d i = label n a u + label n b v + d j := by
  obtain ⟨d,hd⟩ := order_shift (π G n a) (π G n b)
  have eq (i) (x) (hx : x ∈ A) (y) (hy : y ∈ B) :
      π G n (oriented i x y) = oriented i (π G n a) (π G n b) *
        emb (label n a x + label n b y) := by
    cases i <;> simp only [oriented, Bool.false_eq_true, ite_false, ite_true, map_mul,
      h.split ha hx,k.split hb hy,block]
    rw [add_comm]
  refine ⟨d,fun i j x hx y hy u hu v hv e => hd i j _ _ ?_⟩
  rw [← eq i _ hx _ hy,← eq j _ hu _ hv,e]

end
end Green27.Product
