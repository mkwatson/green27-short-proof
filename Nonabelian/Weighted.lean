import Nonabelian.Cross
import Nonabelian.Swap
import SpotProgram.Weighted.ColorProfile
import SpotProgram.Weighted.Slices

/-! An abelian set with weighted exits and repeated ordered sums. -/
open Finset Real
open scoped Pointwise IsMulCommutative Classical
namespace Green27.Product
open Green27.Weighted.Color
noncomputable section

variable {G H : Type} [Group G] [AddCommGroup H] [DecidableEq H]
  {A : Finset G} {n k L : ℕ}

private theorem larger_start {B : Finset H} (h0 : 0 ∈ B)
    (lo : B.card ≤ n) (hi : n ≤ B.card^2) (D : ℕ) : Green27.Weighted.Net.Start B D n := by
  obtain ⟨_,_,S,⟨p⟩⟩ := Green27.Weighted.Net.start_full h0 D
  refine ⟨hi,lo.trans (Nat.le_self_pow (by decide) _),S,⟨⟨p.P,p.r,p.r_pos,p.sub,
    p.fits.trans lo,p.zero,p.marked,p.span,?_,?_⟩⟩⟩
  · have hfac := log_natCast_nonneg (Green27.Weighted.Net.factor B.card)
    have logle := log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨0,h0⟩)) (Nat.cast_le.mpr lo)
    exact p.depth.trans (by gcongr)
  · exact p.budget.trans (by gcongr)

/-- A single scale for both the mass and the number of labels. -/
theorem weighted_order [Finite H] {B : Finset H} (hz : 0 ∈ B) (hn : B.card ≤ n)
    (h : Green27.Weighted.MassExits B (Green27.Weighted.K n) (Green27.Weighted.K n))
    (rep : ∀ a ∈ B, ∀ b ∈ B, ∃ c ∈ B, ∃ d ∈ B, a+b = c+d ∧ a ≠ c)
    (hl : 8 ≤ L) (hl' : exp (2*boundedProfileConstant) ≤ L) :
    (Nat.card H).minFac ≤ (L^(Green27.Weighted.K n))^(L+1) := by
  have hb : B.Nonempty := ⟨_,hz⟩
  have hk := Green27.Weighted.K_pos ((card_pos.mpr hb).trans_le hn)
  have fit := hn.trans ((Green27.Weighted.card_le_K_sq n).trans_eq (sq _))
  have size : (Green27.Weighted.K n • (B ∪ B)).card ≤ L ^ Green27.Weighted.K n := by
    by_cases small : B.card ≤ Green27.Weighted.K n
    · exact (Green27.Weighted.small_sumsets small small).trans (Nat.pow_le_pow_left hl _)
    have hi : n ≤ B.card^2 := (Green27.Weighted.card_le_K_sq n).trans (Nat.pow_le_pow_left (by omega) _)
    have hkR : 0 < (Green27.Weighted.K n:ℝ) := Nat.cast_pos.mpr hk
    have he := mass_cover_profile hz (larger_start hz hn hi _) hk h fit _ hk le_rfl
    rw [div_self hkR.ne',Real.log_one,add_zero] at he
    rw [union_self]
    have hcard := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr (Nonempty.nsmul (n := Green27.Weighted.K n) hb))
    have e : ((Green27.Weighted.K n • B).card:ℝ) ≤ (L:ℝ) ^ Green27.Weighted.K n := by
      calc
        _ = exp (Green27.Weighted.E B (Green27.Weighted.K n)) := (exp_log hcard).symm
        _ ≤ exp (2 * boundedProfileConstant * Green27.Weighted.K n) := exp_le_exp.mpr (he.trans_eq (by ring))
        _ = (exp (2 * boundedProfileConstant)) ^ Green27.Weighted.K n := by rw [mul_comm (2*_), exp_nat_mul]
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le hl' _
    exact_mod_cast e
  exact (Green27.Weighted.pascal_order hb hb rep hk size).trans (Nat.pow_le_pow_left size _)

def above (A : Finset G) (f : G → H) (U : Finset H) := A.filter fun x => f x ∈ U

/-- One can use arbitrary labelled products as long as the labels preserve
collisions and every small rectangle has a corner in the two orders. -/
def mass_of_corner (f : G → H) (h : NUS A) (fit : A.card ≤ k*k)
    (keep : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, x*y = u*v → f x+f y = f u+f v)
    (corner : ∀ U V : Finset G, U.Nonempty → V.Nonempty → U.card < k → V.card < k →
      Corner U V univ) : Green27.Weighted.MassExits (A.image f) k k where
  mass := fun U => (above A f U).card
  mono := by
    intro U V sub
    exact card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩
  pack := by
    intro I S Q hd _
    have di : (S : Set I).PairwiseDisjoint (fun i => above A f (Q i)) := by
      intro i hi j hj ne
      exact disjoint_left.mpr fun _ hx hy =>
        disjoint_left.mp (hd hi hj ne) (mem_filter.mp hx).2 (mem_filter.mp hy).2
    rw [← card_biUnion di]
    exact (card_le_card (biUnion_subset.mpr fun _ _ => filter_subset _ _)).trans fit
  partners := by
    intro P sub ne small I S Q _ hs
    have lift (U : Finset H) (su : U ⊆ A.image f) (nu : U.Nonempty) :
        (above A f U).Nonempty := by
      obtain ⟨x,hx⟩ := nu
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (su hx)
      exact ⟨a,mem_filter.mpr ⟨ha,hx⟩⟩
    refine ⟨∅,by simp,?_⟩
    intro j hj _
    obtain ⟨sq,nq,tq⟩ := hs j hj
    obtain ⟨i,_,x,hx,y,hy,unique⟩ := corner _ _ (lift P sub ne) (lift _ sq nq) small tq
    obtain ⟨xa,xp⟩ := mem_filter.mp hx
    obtain ⟨ya,yq⟩ := mem_filter.mp hy
    have alt : ∃ u ∈ A, ∃ v ∈ A, oriented i x y = u*v ∧
        f x+f y = f u+f v ∧ ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u)) := by
      cases i
      · obtain ⟨u,hu,v,hv,e,d⟩ := h x xa y ya
        exact ⟨_,hu,_,hv,e,keep _ xa _ ya _ hu _ hv e,d⟩
      obtain ⟨u,hu,v,hv,e,d⟩ := h y ya x xa
      exact ⟨_,hu,_,hv,e,(add_comm _ _).trans (keep _ ya _ xa _ hu _ hv e),
        fun z => d (z.elim (fun a => .inr a.symm) fun a => .inl a.symm)⟩
    obtain ⟨u,hu,v,hv,e,eq,d⟩ := alt
    refine ⟨_,xp,_,yq,_,mem_image_of_mem f hu,_,mem_image_of_mem f hv,eq,?_⟩
    rintro (⟨a,b⟩|⟨a,b⟩)
    · exact d (.inl (unique false (mem_univ _) u (mem_filter.mpr ⟨hu,a⟩)
        v (mem_filter.mpr ⟨hv,b⟩) e))
    exact d (.inr (unique true (mem_univ _) v (mem_filter.mpr ⟨hv,a⟩)
      u (mem_filter.mpr ⟨hu,b⟩) e))

lemma diagonal_or_fibre (A : Finset G) (f : G → H) (h : NUS A)
    (keep : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, x*y = u*v → f x+f y = f u+f v) :
    (∀ a ∈ A.image f, ∀ b ∈ A.image f, ∃ c ∈ A.image f, ∃ d ∈ A.image f, a+b = c+d ∧ a ≠ c) ∨
    ∃ D ⊆ A, D.Nonempty ∧ NUS D ∧ ∀ x ∈ D, ∀ y ∈ D, f x = f y := by
  by_cases all : ∀ a ∈ A.image f, ∃ c ∈ A.image f, ∃ d ∈ A.image f, a+a = c+d ∧ a ≠ c
  · left
    intro a ha b hb
    by_cases e : a=b
    · subst b; exact all _ ha
    exact ⟨b,hb,a,ha,add_comm _ _,e⟩
  right
  push Not at all
  obtain ⟨a,ha,one⟩ := all
  obtain ⟨x,hx,ex⟩ := mem_image.mp ha
  let D := A.filter fun u => f u = a
  refine ⟨D,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,ex⟩⟩,?_,
    fun _ hu _ hv => (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
  intro u hu v hv
  obtain ⟨ua,eu⟩ := mem_filter.mp hu
  obtain ⟨va,ev⟩ := mem_filter.mp hv
  obtain ⟨p,hp,q,hq,e,d⟩ := h _ ua _ va
  have ef := keep _ ua _ va _ hp _ hq e
  rw [eu,ev] at ef
  have ep := one _ (mem_image_of_mem f hp) _ (mem_image_of_mem f hq) ef
  rw [← ep] at ef
  have eq : a = f q := add_left_cancel ef
  exact ⟨p,mem_filter.mpr ⟨hp,ep.symm⟩,q,mem_filter.mpr ⟨hq,eq.symm⟩,e,d⟩

end
end Green27.Product
