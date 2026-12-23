module

public import SpotProgram.PairWeights.WeightBound
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-! An integer certificate for a table of pair replacements. The checker,
soundness and the exact duality statement use no sumset estimates. -/
namespace Green27.PairWeights.Balance
open Finset

universe u
variable {I : Type u} {G : Type*} [AddCommGroup G]

abbrev Table (I : Type u) := I × I → I × I

def Alternate (T : Table I) : Prop :=
  ∀ e, T e ≠ e ∧ T e ≠ e.swap

def Respects (T : Table I) (f : I → G) : Prop :=
  ∀ e, f e.1 + f e.2 = f (T e).1 + f (T e).2

structure Certificate (I : Type u) where
  x : I
  y : I
  q : ℕ
  w : I × I → ℤ

variable [DecidableEq I] [Fintype I]

def unitVec (x : I) (i : I) : ℤ := if i = x then 1 else 0

def column (T : Table I) (e : I × I) : I → ℤ :=
  (unitVec e.1 + unitVec e.2) - (unitVec (T e).1 + unitVec (T e).2)

def Fits (q : ℕ) (w : I × I → ℤ) : Prop :=
  ∀ e, (w e).natAbs < (q+1) * (4 * Fintype.card I ^ 2 + 3) ^ Fintype.card I

/-- The check consists of two labels, the integer bounds and one
signed incidence equality per label. The cap can be supplied separately. -/
def Accepts (T : Table I) (cap : ℕ) (c : Certificate I) : Prop :=
  c.x ≠ c.y ∧ 0 < c.q ∧ c.q ≤ cap ∧ Fits c.q c.w ∧
    combine (column T) c.w = c.q • (unitVec c.x - unitVec c.y)

instance (T : Table I) (cap : ℕ) (c : Certificate I) : Decidable (Accepts T cap c) := by
  unfold Accepts Fits
  infer_instance

def check (T : Table I) (cap : ℕ) (c : Certificate I) : Bool :=
  decide (Accepts T cap c)

theorem check_iff (T : Table I) (cap : ℕ) (c : Certificate I) :
    check T cap c = true ↔ Accepts T cap c := by simp [check]

/-- Full local check, including the pair sums and distinctness of residues.
The modulus is an input. Its primality is a hypothesis of the theorem. -/
def verify {p : ℕ} (T : Table I) (cap : ℕ) (c : Certificate I) (f : I → ZMod p) : Bool :=
  check T cap c && decide (∀ e : I × I, f e.1 + f e.2 = f (T e).1 + f (T e).2) &&
    decide (∀ i j, f i = f j → i = j)

theorem verify_iff {p : ℕ} (T : Table I) (cap : ℕ) (c : Certificate I) (f : I → ZMod p) :
    verify T cap c f = true ↔ Accepts T cap c ∧ Respects T f ∧ Function.Injective f := by
  simp only [verify, Bool.and_eq_true, check_iff, decide_eq_true_eq, and_assoc]
  exact ⟨fun ⟨h,r,i⟩ => ⟨h,r,fun {_ _} e => i _ _ e⟩,
    fun ⟨h,r,i⟩ => ⟨h,r,fun _ _ e => i e⟩⟩

private lemma combine_unit (f : I → G) (x : I) : combine f (unitVec x) = f x := by
  change ∑ i, unitVec x i • f i = _
  rw [sum_eq_single x]
  · simp [unitVec]
  · intro i _ hi
    simp [unitVec,hi]
  · simp

/-- Evaluation against the labels annihilates every certified column. -/
theorem evaluate {T : Table I} {w : I × I → ℤ} {q : ℕ} {x y : I}
    (balance : combine (column T) w = q • (unitVec x - unitVec y))
    {f : I → G} (hf : Respects T f) : q • (f x - f y) = 0 := by
  have h := congrArg (combine f) balance
  rw [map_nsmul, map_sub, combine_unit, combine_unit] at h
  rw [← h]
  change combine f (∑ e, w e • column T e) = 0
  rw [map_sum]
  apply sum_eq_zero
  intro e _
  rw [map_zsmul,column,map_sub,map_add,map_add,combine_unit,combine_unit,
    combine_unit,combine_unit,hf e,sub_self,smul_zero]

/-- No nontriviality assumption on the table, no growth bound and no
lower-bound theorem are needed to verify a given certificate. -/
theorem Accepts.prime_dvd {T : Table I} {cap : ℕ} {c : Certificate I}
    (h : Accepts T cap c) {p : ℕ} (hp : p.Prime)
    {f : I → ZMod p} (hf : Respects T f) (inj : Function.Injective f) : p ∣ c.q := by
  have : Fact p.Prime := ⟨hp⟩
  have z := evaluate h.2.2.2.2 hf
  rw [nsmul_eq_mul] at z
  exact (ZMod.natCast_eq_zero_iff _ _).mp
    ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr (inj.ne h.1)))

theorem Accepts.prime_le {T : Table I} {cap : ℕ} {c : Certificate I}
    (h : Accepts T cap c) {p : ℕ} (hp : p.Prime)
    {f : I → ZMod p} (hf : Respects T f) (inj : Function.Injective f) : p ≤ cap :=
  (Nat.le_of_dvd h.2.1 (h.prime_dvd hp hf inj)).trans h.2.2.1

theorem verify_sound {p : ℕ} (hp : p.Prime) {T : Table I} {cap : ℕ}
    {c : Certificate I} {f : I → ZMod p} (ok : verify T cap c f = true) :
    p ∣ c.q ∧ 0 < c.q ∧ c.q ≤ cap := by
  obtain ⟨h,r,i⟩ := (verify_iff _ _ _ _).mp ok
  exact ⟨h.prime_dvd hp r i,h.2.1,h.2.2.1⟩

/-- The group depends only on the chosen table, even if it has no
injective realization. -/
abbrev Presented (T : Table I) := (I → ℤ) ⧸ (combine (column T)).range

def label (T : Table I) (x : I) : Presented T :=
  QuotientAddGroup.mk' (combine (column T)).range (unitVec x)

theorem respects_label (T : Table I) : Respects T (label T) := by
  intro e
  apply sub_eq_zero.mp
  unfold label
  rw [← map_add,← map_add,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff (column T e)).mpr
    (AddMonoidHom.mem_range.mpr ⟨unitVec e,combine_unit _ _⟩)

omit [Fintype I] in
lemma unit_bounds (x i : I) : 0 ≤ unitVec x i ∧ unitVec x i ≤ 1 := by
  unfold unitVec
  split <;> decide

/-- A relation in the presented group lifts to a short integer table. -/
theorem lift_period {T : Table I} {x y : I} {q : ℕ}
    (hz : q • (label T x - label T y) = 0) :
    ∃ w, Fits q w ∧ combine (column T) w = q • (unitVec x - unitVec y) := by
  unfold label at hz
  rw [← map_sub, ← map_nsmul] at hz
  have mem : q • (unitVec x - unitVec y) ∈ (combine (column T)).range :=
    (QuotientAddGroup.eq_zero_iff _).mp hz
  have hr (e : I × I) (i : I) : |column T e i| ≤ 2 := by
    simp only [column,Pi.sub_apply,Pi.add_apply,abs_le]
    have := unit_bounds e.1 i
    have := unit_bounds e.2 i
    have := unit_bounds (T e).1 i
    have := unit_bounds (T e).2 i
    omega
  have hd (i : I) : |(unitVec x - unitVec y) i| ≤ 1 := by
    rw [Pi.sub_apply,abs_le]
    have := unit_bounds x i
    have := unit_bounds y i
    omega
  obtain ⟨w,hw,hs⟩ := small_lift hr hd (AddMonoidHom.mem_range.mp mem)
  refine ⟨w,?_,hw⟩
  simpa only [Fits, Fintype.card_prod, sq] using hs

/-- For a prescribed difference and period the certificate test is exact.
A single set of weights works in all abelian realizations at once. -/
theorem weights_iff (T : Table I) (x y : I) (q : ℕ) :
    (∃ w, Fits q w ∧ combine (column T) w = q • (unitVec x - unitVec y)) ↔
    ∀ (H : Type u) [AddCommGroup H] (f : I → H), Respects T f → q • (f x - f y) = 0 := by
  constructor
  · rintro ⟨w,_,hw⟩ _ _ _ hf
    exact evaluate hw hf
  · intro h
    exact lift_period (h (Presented T) (label T) (respects_label T))

end Green27.PairWeights.Balance
