module
public import SpotProgram.Counterexample
@[expose] public section

/-! The integer lift also excludes evaluation-visible torsion.
The definitions and elementary span lemmas here are the project interfaces
from Spot/Lemma, SpotProgram/Basic, Green27/Filling and Green27/Separation.
Only Mathlib and the chain construction are imported. -/
namespace Spot
open Finset
variable {p : ℕ} {S : Finset (ZMod p)}

/-- Indicator `[x = y]`. -/
def ind (x y : ZMod p) : ℤ := if x = y then 1 else 0

/-- The vector `e_a + e_b - e_c - e_d` on `S`. -/
def collVec (S : Finset (ZMod p)) (a b c d : ZMod p) : S → ℤ :=
  fun s => ind (s : ZMod p) a + ind (s : ZMod p) b - ind (s : ZMod p) c - ind (s : ZMod p) d

/-- `v` is a collision vector of `S`: `v = e_a + e_b - e_c - e_d` with `a + b = c + d` in `S`. -/
def IsCollisionVec (S : Finset (ZMod p)) (v : S → ℤ) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a + b = c + d ∧ v = collVec S a b c d

/-- The collision lattice `Λ_S`. -/
def lattice (S : Finset (ZMod p)) : AddSubgroup (S → ℤ) :=
  AddSubgroup.closure {v | IsCollisionVec S v}

/-- Coordinatewise cast `ℤ^S → ℚ^S`. -/
def toQ (S : Finset (ZMod p)) : (S → ℤ) →+ (S → ℚ) := (Int.castAddHom ℚ).compLeft S

/-- The rank of `Λ_S`: the dimension of its `ℚ`-span in `ℚ^S`. -/
noncomputable def rank (S : Finset (ZMod p)) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (toQ S '' (lattice S : Set (S → ℤ))))

/-- A spot: at least two elements, and `rank Λ_S = |S| - 1`. -/
def IsSpot (S : Finset (ZMod p)) : Prop := 2 ≤ S.card ∧ rank S = S.card - 1

lemma cast_ind {R : Type*} [Ring R] (x y : ZMod p) :
    ((ind x y : ℤ) : R) = if x = y then 1 else 0 := by
  unfold ind; split_ifs <;> simp

lemma sum_ind_mul {R : Type*} [CommRing R] (S : Finset (ZMod p)) {x : ZMod p} (hx : x ∈ S)
    (f : ZMod p → R) : ∑ s : S, ((ind (s : ZMod p) x : ℤ) : R) * f s = f x := by
  rw [Finset.sum_coe_sort S (fun s => ((ind s x : ℤ) : R) * f s)]
  simp [cast_ind, hx]

/-- The one identity used throughout. -/
theorem sum_collVec_mul {R : Type*} [CommRing R] (S : Finset (ZMod p)) {a b c d : ZMod p}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (f : ZMod p → R) :
    ∑ s : S, ((collVec S a b c d s : ℤ) : R) * f s = f a + f b - f c - f d := by
  simp only [collVec, Int.cast_sub, Int.cast_add, sub_mul, add_mul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [sum_ind_mul S ha, sum_ind_mul S hb, sum_ind_mul S hc, sum_ind_mul S hd]

lemma sum_collVec {R : Type*} [CommRing R] (S : Finset (ZMod p)) {a b c d : ZMod p}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    ∑ s : S, ((collVec S a b c d s : ℤ) : R) = 0 := by
  have := sum_collVec_mul (R := R) S ha hb hc hd (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; ring

lemma span_lattice (S : Finset (ZMod p)) :
    Submodule.span ℚ (toQ S '' (lattice S : Set (S → ℤ))) =
      Submodule.span ℚ (toQ S '' {v | IsCollisionVec S v}) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using AddSubgroup.closure_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
  · exact Submodule.span_mono (Set.image_mono AddSubgroup.subset_closure)

/-- The coordinate-sum functional on `ℚ^S`. -/
def sumFun (S : Finset (ZMod p)) : (S → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ s, v s
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum]

/-- The `ℚ`-span of the collision vectors of `S`. -/
noncomputable def collSpan (S : Finset (ZMod p)) : Submodule ℚ (S → ℚ) :=
  Submodule.span ℚ (toQ S '' {v | IsCollisionVec S v})

lemma rank_eq_finrank_collSpan (S : Finset (ZMod p)) :
    rank S = Module.finrank ℚ (collSpan S) := by
  unfold rank collSpan; rw [span_lattice]

lemma toQ_apply (S : Finset (ZMod p)) (v : S → ℤ) (s : S) : toQ S v s = ((v s : ℤ) : ℚ) := rfl

lemma collSpan_le_ker (S : Finset (ZMod p)) : collSpan S ≤ LinearMap.ker (sumFun S) := by
  rw [collSpan, Submodule.span_le]
  rintro _ ⟨w, ⟨a, ha, b, hb, c, hc, d, hd, -, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker]
  have := sum_collVec (R := ℚ) S ha hb hc hd
  simpa [sumFun, toQ_apply] using this

lemma finrank_ker_sumFun (S : Finset (ZMod p)) (hS : S.Nonempty) :
    Module.finrank ℚ (LinearMap.ker (sumFun S)) = S.card - 1 := by
  classical
  have h := LinearMap.finrank_range_add_finrank_ker (sumFun S)
  have hr : LinearMap.range (sumFun S) = ⊤ := by
    obtain ⟨s₀, hs₀⟩ := hS
    rw [LinearMap.range_eq_top]
    intro q
    refine ⟨fun s => if s = ⟨s₀, hs₀⟩ then q else 0, ?_⟩
    simp [sumFun]
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h
  omega

/-- For a spot, the collision span is the sum-zero hyperplane. -/
lemma collSpan_eq_ker {S : Finset (ZMod p)} (hS : IsSpot S) :
    collSpan S = LinearMap.ker (sumFun S) := by
  have hne : S.Nonempty := card_pos.mp (by have := hS.1; omega)
  apply Submodule.eq_of_le_of_finrank_eq (collSpan_le_ker S)
  rw [← rank_eq_finrank_collSpan, hS.2, finrank_ker_sumFun S hne]

def evaluation (S : Finset (ZMod p)) : (S → ℤ) →+ ZMod p where
  toFun u := ∑ i : S, (u i : ZMod p) * i.val
  map_zero' := by simp
  map_add' := by intros; simp [add_mul, sum_add_distrib]

/-- A nonzero evaluated class in the saturation of the collision lattice. -/
def Visible (S : Finset (ZMod p)) : Prop :=
  ∃ u, toQ S u ∈ collSpan S ∧ evaluation S u ≠ 0

lemma spot_visible (h : IsSpot S) : Visible S := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < S.card from h.1)
  refine ⟨collVec S x x x y,?_,?_⟩
  · rw [collSpan_eq_ker h,LinearMap.mem_ker]
    simpa [sumFun,toQ_apply] using sum_collVec (R:=ℚ) S hx hx hx hy
  change (∑ i : S, (collVec S x x x y i : ZMod p) * id i.val) ≠ 0
  rw [sum_collVec_mul S hx hx hx hy id]
  simpa [sub_ne_zero] using ne

theorem Liftable.not_visible (h : Liftable S) : ¬ Visible S := by
  obtain ⟨f,red,hf⟩ := h
  let l : (S → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun v => ∑ i, v i * (f i : ℚ)
      map_add' := by intros; simp [add_mul,sum_add_distrib]
      map_smul' := by intros; simp [mul_sum,mul_assoc] }
  have kill : collSpan S ≤ LinearMap.ker l := by
    rw [collSpan,Submodule.span_le]
    rintro _ ⟨_,⟨a,ha,b,hb,c,hc,d,hd,he,rfl⟩,rfl⟩
    change (∑ i : S, (collVec S a b c d i : ℚ) * (f i : ℚ)) = 0
    rw [sum_collVec_mul S ha hb hc hd (fun x => (f x : ℚ))]
    have eq := hf _ ha _ hb _ hc _ hd he
    exact_mod_cast (show f a + f b - f c - f d = 0 by omega)
  rintro ⟨v,hv,ne⟩
  have h₀ : (∑ i : S, (v i : ℚ) * (f i : ℚ)) = 0 := LinearMap.mem_ker.mp (kill hv)
  have h₁ : (∑ i : S, v i * f i) = 0 := by exact_mod_cast h₀
  have h₂ (i : S) : (f i : ZMod p) = i.val := red i.val i.property
  apply ne
  change (∑ i : S, (v i : ZMod p) * i.val) = 0
  simpa only [Int.cast_sum,Int.cast_mul,h₂,Int.cast_zero] using
    congrArg (Int.cast : ℤ → ZMod p) h₁

namespace Blueprint

def RANK : Prop :=
  ∃ C : ℝ, ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ A : Finset (ZMod p), 2 ≤ A.card →
    Green27.NoUniqueSums A → ∃ S ⊆ A, IsSpot S ∧ (S.card : ℝ) ≤ C * √(A.card : ℝ)

def RANKβ : Prop :=
  ∃ C : ℝ, ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ A : Finset (ZMod p), 2 ≤ A.card →
    Green27.NoUniqueSums A → ∃ S ⊆ A, Visible S ∧ (S.card : ℝ) ≤ C * √(A.card : ℝ)

theorem not_rankβ : ¬ RANKβ := by
  rintro ⟨C,hC⟩
  obtain ⟨b,hb⟩ := exists_nat_gt C
  obtain ⟨r,p,_,hp,s,_,h⟩ := Chain.parameters (4*b^2)
  have h3 : 3 ≤ p := by have := s.many; have := s.large; omega
  obtain ⟨S,hs,vis,sz⟩ := hC p hp h3 _ s.two s.nus
  have ht := (sz.trans (mul_le_mul_of_nonneg_right hb.le (Real.sqrt_nonneg _))).trans_lt
    (Chain.ratio (Chain.card_alphabet p (2^r) (140*r)) h)
  exact (s.liftable hs (by exact_mod_cast ht)).not_visible vis

theorem not_rank : ¬ RANK := by
  rintro ⟨C,hC⟩
  apply not_rankβ
  refine ⟨C,fun p hp h3 A h2 hu => ?_⟩
  obtain ⟨S,hs,spot,sz⟩ := hC p hp h3 A h2 hu
  exact ⟨S,hs,spot_visible spot,sz⟩

end Blueprint
end Spot
