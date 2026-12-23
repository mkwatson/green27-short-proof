module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Choose.Basic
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
namespace Green27.Constant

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

/-- A closed rectangle forces a small sumset to contain a full translate
of the cyclic subgroup generated by a nonzero difference. -/
public theorem pascal_domination {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {U V : Finset G} (hU : U.Nonempty) (hV : V.Nonempty)
    (h : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c)
    {k L : ℕ} (hk : 0 < k) (hg : (k • (U ∪ V)).card < ((L+1)*k).choose k) :
    (Nat.card G).minFac ≤ (((L+1)*k) • (U ∪ V)).card := by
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
    rw [show k + L*k = (L+1)*k by rw [Nat.succ_mul,add_comm]] at lower
    exact hg.not_ge (lower.trans (card_le_card hsub))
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
  let m := addOrderOf (a-u)
  have hm : m ≠ 1 := by
    intro e
    exact (sub_ne_zero.mpr hua.symm) (AddMonoid.addOrderOf_eq_one_iff.mp e)
  let f (i : Fin m) : S := ⟨z+i.val • (a-u), orbit _⟩
  have ordered {i j : Fin m} (le : i.val ≤ j.val)
      (eq : i.val • (a-u) = j.val • (a-u)) : i = j := by
    have hzero : (j.val-i.val) • (a-u) = 0 := by
      apply add_right_cancel (b := i.val • (a-u))
      rw [← add_nsmul, Nat.sub_add_cancel le, eq, zero_add]
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero hzero
    have hz := Nat.eq_zero_of_dvd_of_lt hdvd ((Nat.sub_le _ _).trans_lt j.isLt)
    exact Fin.ext (by omega)
  have hf : Function.Injective f := by
    intro i j e
    have eq := add_left_cancel (congrArg Subtype.val e)
    rcases le_total i.val j.val with le | ge
    · exact ordered le eq
    · exact (ordered ge eq.symm).symm
  have hcnt : m ≤ S.card := by
    simpa using Fintype.card_le_of_injective f hf
  have hminFac : (Nat.card G).minFac ≤ m :=
    Nat.minFac_le_of_dvd (by have hpos : 0 < m := addOrderOf_pos _; omega) (addOrderOf_dvd_natCard (a-u))
  have hsub : S ⊆ ((L+1)*k) • (U ∪ V) := by
    rw [Nat.succ_mul, add_comm (L*k), add_nsmul]
    exact add_subset_add (nsmul_subset_nsmul_left hleft) (nsmul_subset_nsmul_left hright)
  exact hminFac.trans (hcnt.trans (card_le_card hsub))

public theorem pascal_order {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {U V : Finset G} (hU : U.Nonempty) (hV : V.Nonempty)
    (h : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c)
    {k L : ℕ} (hk : 0 < k) (hg : (k • (U ∪ V)).card ≤ L ^ k) :
    (Nat.card G).minFac ≤ ((k • (U ∪ V)).card) ^ (L + 1) := by
  have hg' := hg.trans_lt ((Nat.pow_lt_pow_left (Nat.lt_succ_self L) hk.ne').trans_le
    (scaled_binomial (Nat.succ_pos L) k))
  have hsize := pascal_domination hU hV h hk hg'
  rw [Nat.mul_comm, mul_nsmul] at hsize
  exact hsize.trans card_nsmul_le

/-- Count both halves in the same long sumset. -/
public theorem pascal_half {G : Type*} [AddCommGroup G] [DecidableEq G] [Finite G]
    {A : Finset G} (ha : A.Nonempty)
    (h : ∀ a ∈ A, ∀ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧ a ≠ c)
    {k : ℕ} (hk : 0 < k) (hg : ((2*k) • A).card < 2 ^ k) :
    (Nat.card G).minFac ≤ ((2*k) • A).card := by
  obtain ⟨u,hu⟩ := ha
  have hsub : (k • A).card ≤ ((2*k) • A).card := by
    rw [two_mul, add_nsmul]
    exact card_le_card_of_injOn (· + k • u) (fun _ hx => add_mem_add hx (nsmul_mem_nsmul hu))
      (add_left_injective _).injOn
  have he : (k • (A ∪ A)).card < ((1+1)*k).choose k := by
    rw [union_self]
    exact (hsub.trans_lt hg).trans_le (scaled_binomial (by decide) k)
  simpa only [union_self] using pascal_domination (L:=1) ⟨u,hu⟩ ⟨u,hu⟩ h hk he

/-- The same bound applies to the whole square and to any closed subrectangle. -/
public theorem pascal_bound {p : ℕ} [Fact p.Prime] {U V : Finset (ZMod p)}
    (hU : U.Nonempty) (hV : V.Nonempty)
    (h : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c)
    {k L : ℕ} (hk : 0 < k) (hg : (k • (U ∪ V)).card ≤ L ^ k) :
    p ≤ ((k • (U ∪ V)).card) ^ (L + 1) := by
  have hp := (Fact.out : p.Prime)
  simpa only [Nat.card_zmod, hp.minFac_eq] using pascal_order hU hV h hk hg

end Green27.Constant
