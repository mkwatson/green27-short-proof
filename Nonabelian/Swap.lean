module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.Group.UniqueProds.Basic

@[expose] public section

/-! Passing from two ordered factors to a single set with no unique
product even when one ignores swaps. -/

open Finset
open scoped Pointwise
namespace Green27.Product
variable {G : Type*} [Group G] {A B D : Finset G} {x y : G}

/-- Ordinary failure of unique products on a rectangle. -/
def Repeats (A B : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ∃ c ∈ A, ∃ d ∈ B, a*b = c*d ∧ a ≠ c

def Alternative (D : Finset G) (x y : G) : Prop :=
  ∃ u ∈ D, ∃ v ∈ D, x*y = u*v ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))

/-- Multiplicative NUS. In particular a swap only counts as the same pair. -/
def NUS (D : Finset G) : Prop := ∀ x ∈ D, ∀ y ∈ D, Alternative D x y

theorem NUS.repeats (h : NUS D) : Repeats D D := by
  intro x hx y hy
  obtain ⟨u,hu,v,hv,e,ne⟩ := h x hx y hy
  exact ⟨u,hu,v,hv,e,fun eq => ne (.inl ⟨eq,mul_left_cancel (eq ▸ e : u*y = u*v)⟩)⟩

theorem not_uniqueProds_iff :
    ¬UniqueProds G ↔ ∃ A B : Finset G, A.Nonempty ∧ B.Nonempty ∧ Repeats A B := by
  constructor
  · intro h
    by_contra! hn
    apply h
    constructor
    intro A B na nb
    by_contra! bad
    apply hn A B na nb
    intro a ha b hb
    have fail := bad a ha b hb
    unfold UniqueMul at fail
    push Not at fail
    obtain ⟨c,d,hc,hd,e,ne⟩ := fail
    refine ⟨c,hc,d,hd,e.symm,?_⟩
    intro eq
    subst c
    exact ne rfl (mul_left_cancel e)
  · rintro ⟨A,B,na,nb,h⟩ up
    obtain ⟨a,ha,b,hb,one⟩ := up.uniqueMul_of_nonempty na nb
    obtain ⟨c,hc,d,hd,e,ne⟩ := h _ ha _ hb
    exact ne (one hc hd e.symm).1.symm

private lemma force_swap (bad : ¬ Alternative D x y)
    {u v : G} (hu : u ∈ D) (hv : v ∈ D) (eq : x*y = u*v) (ne : x ≠ u) :
    y = u ∧ x = v := by
  by_contra h
  exact bad ⟨u,hu,v,hv,eq,fun h' => h'.elim (fun e => ne e.1) (fun e => h e.symm)⟩

variable [DecidableEq G]

/-- If only a swap is available, the two outside letters are fixed
while a rewrite at the cut exchanges the products. -/
private lemma cut (h : Repeats A B) {b a d c : G}
    (hb : b ∈ B) (ha : a ∈ A) (hd : d ∈ B) (hc : c ∈ A)
    (bad : ¬ Alternative (B*A) (b*a) (d*c)) :
    ∃ u ∈ A, ∃ v ∈ B, a*d = u*v ∧ a ≠ u ∧ d*c = b*u ∧ b*a = v*c := by
  obtain ⟨u,hu,v,hv,e,ne⟩ := h a ha d hd
  have eq : b*a * (d*c) = b*u * (v*c) := by
    rw [mul_assoc,← mul_assoc a,e,mul_assoc u,← mul_assoc]
  exact ⟨u,hu,v,hv,e,ne,force_swap bad (mul_mem_mul hb hu) (mul_mem_mul hv hc) eq
    (fun f => ne (mul_left_cancel f))⟩

/-- The only possible obstruction in the reversed product set is an
involution among ratios of letters of A. -/
theorem reversed_nus (h : Repeats A B)
    (free : ∀ a ∈ A, ∀ c ∈ A, (a⁻¹*c)^2 = 1 → a = c) : NUS (B*A) := by
  intro x hx y hy
  obtain ⟨b,hb,a,ha,rfl⟩ := mem_mul.mp hx
  obtain ⟨t,ht,r,hr,rfl⟩ := mem_mul.mp hy
  by_contra bad
  obtain ⟨c,hc,_,_,_,ne,ey,_⟩ := cut h hb ha ht hr bad
  rw [ey] at bad
  obtain ⟨u,_,d,hd,e,_,eu,ex⟩ := cut h hb ha hb hc bad
  have ec : c = u := mul_left_cancel eu
  subst u
  have bad' : ¬ Alternative (B*A) (d*c) (b*c) := ex ▸ bad
  obtain ⟨f,hf,_,_,_,_,ef,_⟩ := cut h hd hc hb hc bad'
  -- x = ba = dc, y = bc = df, and ab = cd. Hence (da)(bf) = xy.
  have alt : b*a * (b*c) = d*a * (b*f) := by
    calc
      _ = d*c * (d*f) := congrArg₂ (· * ·) ex ef
      _ = _ := by rw [mul_assoc,← mul_assoc c,← e,mul_assoc a,← mul_assoc]
  have ea : b*c = d*a := (force_swap bad (mul_mem_mul hd ha) (mul_mem_mul hb hf)
    alt (fun p => ne (mul_left_cancel (p.symm.trans ex)))).1
  apply ne
  apply free a ha c hc
  calc
    _ = (b*a)⁻¹ * (b*c) * ((d*c)⁻¹ * (d*a))⁻¹ := by rw [pow_two]; group
    _ = 1 := by rw [ex,ea,mul_inv_cancel]

theorem symmetrize [IsMulTorsionFree G] (na : A.Nonempty) (nb : B.Nonempty)
    (h : Repeats A B) :
    ∃ D : Finset G, D.Nonempty ∧ NUS D ∧ D.card ≤ B.card * A.card :=
  ⟨B*A,nb.mul na,reversed_nus h (fun _ _ _ _ e => inv_mul_eq_one.mp (sq_eq_one.mp e)),
    card_mul_le⟩

omit [DecidableEq G] in
/-- Torsion-free failure of UPP can always be witnessed even modulo swaps. -/
theorem swap_iff [IsMulTorsionFree G] :
    ¬UniqueProds G ↔ ∃ D : Finset G, D.Nonempty ∧ NUS D := by
  classical
  rw [not_uniqueProds_iff]
  constructor
  · rintro ⟨A,B,na,nb,h⟩
    obtain ⟨D,n,u,_⟩ := symmetrize na nb h
    exact ⟨D,n,u⟩
  rintro ⟨D,n,u⟩
  exact ⟨D,D,n,n,u.repeats⟩

end Green27.Product
