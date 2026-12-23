module

public import SpotProgram.PairWeights.Support
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! The loss of cardinality when an additive projection identifies two
letters. The estimate for one saturated sumset implies the same estimate
for all finite sets, under a possibly different projection. -/
namespace Green27.PairWeights.Dual
open Finset
open scoped Pointwise

universe u v
variable {G : Type u} [AddCommGroup G] {H : Type v} [AddCommGroup H]
  {A : Finset G} {M : ℕ}

/-- At least one pair of original letters coalesces. -/
def Collapses (A : Finset G) (f : G →+ H) :=
  ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ f a = f b

/-- Cardinality after applying an additive homomorphism. -/
noncomputable def size (f : G →+ H) (S : Finset G) : ℕ := by
  classical
  exact (S.image f).card

theorem size_eq [DecidableEq H] (S : Finset G) (f : G →+ H) :
    size f S = (S.image f).card := by
  unfold size
  congr 2
  exact Subsingleton.elim _ _

theorem sum_fibres [DecidableEq H] (S : Finset G) (f : G →+ H) :
    ∑ y ∈ S.image f, (S.filter fun x => f x = y).card = S.card := by
  rw [sum_card_fiberwise_eq_card_filter, filter_true_of_mem (fun _ hi => mem_image_of_mem _ hi)]

private theorem multiples {d : G} {q : ℕ} (pos : 0 < q) (kill : q • d = 0)
    {x : G} (hx : x ∈ AddSubgroup.zmultiples d) :
    ∃ j ∈ range q, j • d = x := by
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  have hq : (0:ℤ) < q := by omega
  have lo := Int.emod_nonneg k hq.ne'
  have hi := Int.emod_lt_of_pos k hq
  refine ⟨(k % q).toNat, mem_range.mpr (by omega), ?_⟩
  have hk : (q:ℤ) • d = 0 := by simpa using kill
  rw [← natCast_zsmul d (k % q).toNat, Int.toNat_of_nonneg lo, Int.emod_def,
      sub_smul,mul_comm (q:ℤ),mul_smul,hk,smul_zero,sub_zero]

/-- A short period supplies a single projection with bounded loss on
every finite set, even outside the span of the original labels. -/
theorem compress (hp : Period A M) :
    ∃ (H : Type u) (_ : AddCommGroup H) (f : G →+ H), Collapses A f ∧
      ∀ S : Finset G, S.card ≤ M * size f S := by
  classical
  obtain ⟨a,ha,b,hb,ne,q,pos,le,kill⟩ := hp
  let D := AddSubgroup.zmultiples (a-b)
  let f := QuotientAddGroup.mk' D
  have ker (x : G) : f x = 0 ↔ x ∈ D := QuotientAddGroup.eq_zero_iff x
  refine ⟨G ⧸ D,inferInstance,f,⟨a,ha,b,hb,ne,sub_eq_zero.mp ?_⟩,?_⟩
  · rw [← map_sub,ker]
    exact AddSubgroup.mem_zmultiples _
  intro S
  have fibre (y) (hy : y ∈ S.image f) : (S.filter fun x => f x = y).card ≤ M := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp hy
    have sub : (S.filter fun x => f x = f z) ⊆ (range q).image (fun j => j • (a-b)+z) := by
      intro x hx
      have hh := (ker (x-z)).mp (by rw [map_sub,(mem_filter.mp hx).2,sub_self])
      obtain ⟨j,hj,eq⟩ := multiples pos kill hh
      exact mem_image.mpr ⟨j,hj,by simp only [eq,sub_add_cancel]⟩
    exact (card_le_card sub).trans (card_image_le.trans ((card_range _).le.trans le))
  rw [← sum_fibres S f]
  apply (sum_le_sum fibre).trans_eq
  rw [sum_const,smul_eq_mul,mul_comm,size_eq]

/-- A collapsed pair has a short period as soon as the loss is bounded
on one sumset of length at least |A|. -/
theorem recover [DecidableEq G] (hm : Minimal A) {m : ℕ} (hm' : A.card ≤ m)
    {f : G →+ H} (hc : Collapses A f) (hl : (m • A).card ≤ M * size f (m • A)) :
    Period A M := by
  classical
  obtain ⟨a,ha,b,hb,ne,he⟩ := hc
  let S := m • A
  have non : (S.image f).Nonempty := (Nonempty.nsmul hm.1).image _
  have small : ∃ y ∈ S.image f, (S.filter fun x => f x = y).card ≤ M := by
    by_contra! hh
    have lt : M * (S.image f).card < S.card := by
      rw [← sum_fibres S f]
      simpa [mul_comm] using (sum_lt_sum_of_nonempty non hh)
    exact lt.not_ge hl
  obtain ⟨y,hy,le⟩ := small
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  have orbit (j : ℕ) : z+j • (a-b) ∈ S.filter fun x => f x = f z := by
    exact mem_filter.mpr ⟨stable hm hm' ha hb hz j,by simp [map_nsmul,he]⟩
  obtain ⟨q,hq,bound,zero⟩ := of_orbit orbit
  exact ⟨a,ha,b,hb,ne,q,hq,bound.trans le,zero⟩

/-- An exact threshold, in an arbitrary abelian group. -/
theorem minimal_iff_loss [DecidableEq G] (hm : Minimal A) {m : ℕ} (h : A.card ≤ m) :
    Period A M ↔ ∃ (H : Type u) (_ : AddCommGroup H) (f : G →+ H),
      Collapses A f ∧ (m • A).card ≤ M * size f (m • A) := by
  constructor
  · intro hp
    obtain ⟨H,inst,f,hf,bound⟩ := compress hp
    exact ⟨H,inst,f,hf,bound _⟩
  · rintro ⟨H,inst,f,hf,bound⟩
    exact recover hm h hf bound

end Green27.PairWeights.Dual
