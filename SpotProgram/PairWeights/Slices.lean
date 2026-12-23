module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-!
# The rectangle slice inequality

One recurrence applies both to a small closed rectangle and to the
whole square. The left and right summands keep their roles throughout.
-/
open Finset
open scoped Pointwise
namespace Green27.PairWeights

section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {U V : Finset G} {m n : ℕ} {x a b : G}

private def closedPairs (U V : Finset G) : Prop :=
  ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c

private def slice (U V : Finset G) (x : G) (m n : ℕ) : Finset G :=
  (m • U).filter fun z => x - z ∈ n • V

private lemma left_add (hx : x ∈ m • U + n • V) (ha : a ∈ U) :
    x + a ∈ (m + 1) • U + n • V := by
  rw [succ_nsmul, add_right_comm]
  exact add_mem_add hx ha

private lemma right_add (hx : x ∈ m • U + n • V) (hb : b ∈ V) :
    x + b ∈ m • U + (n + 1) • V := by
  rw [succ_nsmul, ← add_assoc]
  exact add_mem_add hx hb

private lemma slice_pos (hx : x ∈ m • U + n • V) : 1 ≤ (slice U V x m n).card := by
  obtain ⟨z, hz, w, hw, rfl⟩ := mem_add.mp hx
  exact card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, by simpa using hw⟩⟩

/-- If the two letters cannot occur together, the splits using a on
the left and those using b on the right are disjoint. -/
private lemma splice (ha : a ∈ U) (hb : b ∈ V) (h : x-a-b ∉ m • U + n • V) :
    (slice U V (x-a) m (n+1)).card + (slice U V (x-b) (m+1) n).card ≤
      (slice U V x (m+1) (n+1)).card := by
  let L := (slice U V (x-a) m (n+1)).image (· + a)
  let R := slice U V (x-b) (m+1) n
  have hdis : Disjoint L R := by
    apply disjoint_left.mpr
    intro z hl hr
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hl
    exact h (mem_add.mpr ⟨y, (mem_filter.mp hy).1, _, (mem_filter.mp hr).2, by abel⟩)
  rw [← card_image_of_injective (slice U V (x-a) m (n+1)) (add_left_injective a),
    ← card_union_of_disjoint hdis]
  apply card_le_card
  apply union_subset
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    obtain ⟨hy, hw⟩ := mem_filter.mp hy
    apply mem_filter.mpr
    rw [succ_nsmul U, show x-(y+a) = x-a-y by abel]
    exact ⟨add_mem_add hy ha, hw⟩
  · intro z hz
    obtain ⟨hz, hw⟩ := mem_filter.mp hz
    apply mem_filter.mpr
    rw [succ_nsmul V, show x-z = x-b-z+b by abel]
    exact ⟨hz, add_mem_add hw hb⟩

/-- A missing left predecessor forces Pascal growth in the number of splits. -/
private theorem slice_lower {u : G} (hu : u ∈ U) (hc : closedPairs U V)
    (hmin : ∀ X ⊂ U, X.Nonempty → ∀ Y ⊆ V, Y.Nonempty → ¬closedPairs X Y)
    (hx : x ∈ m • U + n • V)
    (hmiss : ∀ l, m = l+1 → x-u ∉ l • U + n • V) :
    (m+n).choose m ≤ (slice U V x m n).card := by
  induction m generalizing n x with
  | zero => simpa using slice_pos hx
  | succ m hm =>
    induction n generalizing x with
    | zero => simpa using slice_pos hx
    | succ n hn =>
      let X := U.filter fun a => x-a ∈ m • U + (n+1) • V
      let Y := V.filter fun b => x-b ∈ (m+1) • U + n • V
      have hX : X.Nonempty := by
        rw [succ_nsmul U, add_right_comm] at hx
        obtain ⟨z,hz,a,ha,rfl⟩ := mem_add.mp hx
        exact ⟨a,mem_filter.mpr ⟨ha,by simpa using hz⟩⟩
      have hY : Y.Nonempty := by
        rw [succ_nsmul V, ← add_assoc] at hx
        obtain ⟨z,hz,b,hb,rfl⟩ := mem_add.mp hx
        exact ⟨b,mem_filter.mpr ⟨hb,by simpa using hz⟩⟩
      have hproper : X ⊂ U :=
        ⟨filter_subset _ _,fun h => hmiss m rfl (mem_filter.mp (h hu)).2⟩
      have bad := hmin X hproper hX Y (filter_subset _ _) hY
      unfold closedPairs at bad
      obtain ⟨a,ha⟩ := not_forall.mp bad
      obtain ⟨ha,fail⟩ := not_imp.mp ha
      obtain ⟨b,hb⟩ := not_forall.mp fail
      obtain ⟨hb,fail⟩ := not_imp.mp hb
      obtain ⟨haU,hxa⟩ := mem_filter.mp ha
      obtain ⟨hbV,hxb⟩ := mem_filter.mp hb
      have incompatible : x-a-b ∉ m • U + n • V := by
        intro both
        obtain ⟨c,hc',d,hd,he,hn'⟩ := hc a haU b hbV
        rw [sub_sub,he] at both
        apply fail
        exact ⟨c,mem_filter.mpr ⟨hc',by simpa [sub_add_eq_sub_sub] using right_add both hd⟩,
          d,mem_filter.mpr ⟨hd,by rw [add_comm c d] at both
                                  simpa [sub_add_eq_sub_sub] using left_add both hc'⟩,he,hn'⟩
      have hl := hm hxa (by
        rintro l rfl h
        exact hmiss _ rfl (by simpa [sub_right_comm x a u] using left_add h haU))
      have hr := hn hxb (by
        rintro l he h
        exact hmiss _ he (by simpa [sub_right_comm x b u] using right_add h hbV))
      rw [show m+1+(n+1) = (m+n+1)+1 by omega, Nat.choose_succ_succ]
      rw [show m+(n+1) = m+n+1 by omega] at hl
      rw [show m+1+n = m+n+1 by omega] at hr
      exact (Nat.add_le_add hl hr).trans (splice haU hbV incompatible)

end

private theorem scaled_binomial {q : ℕ} (hq : 0 < q) (k : ℕ) :
    q ^ k ≤ (q*k).choose k := by
  induction k with
  | zero => exact le_of_eq (by simp)
  | succ k step =>
    have hb : q*k ≤ q*(k+1)-1 := by rw [Nat.mul_succ]; omega
    rw [Nat.choose_mul_right (Nat.succ_ne_zero k), Nat.succ_sub_one, pow_succ']
    exact Nat.mul_le_mul_left _ (step.trans (Nat.choose_le_choose _ hb))

/-- In an arbitrary ambient group, the slice argument finds two
different left letters with a short positive period. -/
public theorem pascal_period {G : Type*} [AddCommGroup G] [DecidableEq G]
    {U V : Finset G} (hU : U.Nonempty) (hV : V.Nonempty)
    (h : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c)
    {k L : ℕ} (hk : 0 < k) (hg : (k • (U ∪ V)).card ≤ L ^ k) :
    ∃ a ∈ U, ∃ u ∈ U, a ≠ u ∧ ∃ q : ℕ, 0 < q ∧
      q ≤ ((k • (U ∪ V)).card) ^ (L + 1) ∧ q • (a-u) = 0 := by
  classical
  let family : Set (Finset G) :=
    {B | B ⊆ U ∧ B.Nonempty ∧ ∃ C ⊆ V, C.Nonempty ∧ closedPairs B C}
  obtain ⟨B,⟨hBU,hB,C,hCV,hC,hBC⟩,hmin⟩ :=
    Finset.isWellFounded_ssubset.has_min family ⟨U,Subset.rfl,hU,V,Subset.rfl,hV,h⟩
  obtain ⟨u,hu⟩ := hB
  obtain ⟨v,hv⟩ := hC
  obtain ⟨a,ha,_,_,_,hua⟩ := hBC u hu v hv
  have hleft : B ⊆ U ∪ V := hBU.trans subset_union_left
  have hright : C ⊆ U ∪ V := hCV.trans subset_union_right
  let S := k • B + (L*k) • C
  have backward (x : G) (hx : x ∈ S) : x-u ∈ (k-1) • B + (L*k) • C := by
    by_contra hm
    have lower := slice_lower (m:=k) (n:=L*k) hu hBC
      (fun X hX hx Y hY hy hxy => hmin X ⟨hX.1.trans hBU,hx,Y,hY.trans hCV,hy,hxy⟩ hX)
      hx (by rintro l eq; simpa only [eq, Nat.add_sub_cancel] using hm)
    have hsub : slice B C x k (L*k) ⊆ k • (U ∪ V) :=
      (filter_subset _ _).trans (nsmul_subset_nsmul_left hleft)
    have hbig : L ^ k < (k + L*k).choose k := by
      rw [show k + L*k = (L+1)*k by rw [Nat.succ_mul,add_comm]]
      exact (Nat.pow_lt_pow_left (by omega) hk.ne').trans_le (scaled_binomial (Nat.succ_pos L) k)
    exact hbig.not_ge (lower.trans ((card_le_card hsub).trans hg))
  have step (x : G) (hx : x ∈ S) : x + (a-u) ∈ S := by
    have hy := left_add (backward x hx) ha
    rw [Nat.sub_add_cancel hk,show x-u+a = x+(a-u) by abel] at hy
    exact hy
  let z := k • u + (L*k) • v
  have hz : z ∈ S := add_mem_add (nsmul_mem_nsmul hu) (nsmul_mem_nsmul hv)
  have orbit (l : ℕ) : z + l • (a-u) ∈ S := by
    induction l with
    | zero => simpa using hz
    | succ l ih => rw [succ_nsmul, ← add_assoc]; exact step _ ih
  have hsub : S ⊆ (L+1) • (k • (U ∪ V)) := by
    rw [← mul_nsmul, Nat.mul_comm k, Nat.succ_mul, add_comm (L*k), add_nsmul]
    exact add_subset_add (nsmul_subset_nsmul_left hleft) (nsmul_subset_nsmul_left hright)
  let f (i : Fin (S.card+1)) : S := ⟨z+i.val • (a-u), orbit _⟩
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have ordered (i j : Fin (S.card+1)) (lt : i < j) (e : f i = f j) :
      ∃ q : ℕ, 0 < q ∧ q ≤ S.card ∧ q • (a-u) = 0 := by
    have hi : i.val < j.val := lt
    refine ⟨j.val-i.val, by omega, by omega, ?_⟩
    have he : i.val • (a-u) = j.val • (a-u) :=
      add_left_cancel (congrArg Subtype.val e)
    apply add_right_cancel (b := i.val • (a-u))
    rw [← add_nsmul, Nat.sub_add_cancel hi.le, he, zero_add]
  obtain ⟨q,hq,hqs,hzq⟩ := (lt_or_gt_of_ne ne).elim
    (fun hlt => ordered i j hlt eq) (fun hlt => ordered j i hlt eq.symm)
  exact ⟨a,hBU ha,u,hBU hu,hua.symm,q,hq,
    hqs.trans ((card_le_card hsub).trans card_nsmul_le),hzq⟩

/-- A closed rectangle forces a small sumset to contain a full translate
of the cyclic subgroup generated by a nonzero difference. -/
public theorem pascal_order {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {U V : Finset G} (hU : U.Nonempty) (hV : V.Nonempty)
    (h : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c)
    {k L : ℕ} (hk : 0 < k) (hg : (k • (U ∪ V)).card ≤ L ^ k) :
    (Nat.card G).minFac ≤ ((k • (U ∪ V)).card) ^ (L + 1) := by
  obtain ⟨a,_,u,_,ne,q,hq,hsmall,hzero⟩ := pascal_period hU hV h hk hg
  have hm : addOrderOf (a-u) ≠ 1 := fun e =>
    sub_ne_zero.mpr ne (AddMonoid.addOrderOf_eq_one_iff.mp e)
  have hpos := addOrderOf_pos (a-u)
  exact (Nat.minFac_le_of_dvd (by omega) (addOrderOf_dvd_natCard (a-u))).trans
    ((Nat.le_of_dvd hq (addOrderOf_dvd_of_nsmul_eq_zero hzero)).trans hsmall)

/-- The same bound applies to the whole square and to any closed subrectangle. -/
public theorem pascal_bound {p : ℕ} [Fact p.Prime] {U V : Finset (ZMod p)}
    (hU : U.Nonempty) (hV : V.Nonempty)
    (h : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c)
    {k L : ℕ} (hk : 0 < k) (hg : (k • (U ∪ V)).card ≤ L ^ k) :
    p ≤ ((k • (U ∪ V)).card) ^ (L + 1) := by
  have hp := (Fact.out : p.Prime)
  simpa only [Nat.card_zmod, hp.minFac_eq] using pascal_order hU hV h hk hg

end Green27.PairWeights
