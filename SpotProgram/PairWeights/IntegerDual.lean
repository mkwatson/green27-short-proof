module

public import SpotProgram.PairWeights.Support
public import SpotProgram.PairWeights.PairBalance
public import SpotProgram.PairWeights.ScaleWindow
public import Mathlib.Tactic.Choose

@[expose] public section

open Green27 (NoUniqueSums m)

namespace Green27.PairWeights.Balance
open Finset Real
variable {I : Type*} [Fintype I] [DecidableEq I] {T : Table I}

/-- Number of magnitude bits per weight. -/
def width (B n : ℕ) : ℕ :=
  (Nat.log 2 B + 1 + (3 + 2 * (Nat.log 2 n + 1))) * n

/-- Exact bit bounds and an elementary polynomial majorant.
The table has n² entries. Each signed weight takes one extra sign bit. -/
theorem Accepts.bit_size {B : ℕ} {c : Certificate I}
    (h : Accepts T (B ^ K (Fintype.card I)) c) :
    let n := Fintype.card I
    c.q < 2 ^ width B n ∧
      (∀ e, (c.w e).natAbs < 2 ^ width B n) ∧
      width B n ≤ (Nat.log 2 B + 4 + 2*n)*n := by
  let n := Fintype.card I
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨c.x⟩
  let b := Nat.log 2 B + 1
  let k := Nat.log 2 n + 1
  have hq : c.q < 2 ^ (b*n) := by
    rw [pow_mul]
    exact (h.2.2.1.trans_lt
      (Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) B) (K_pos hn).ne')).trans_le
        (Nat.pow_le_pow_right (by positivity) (K_le_self n))
  have hbox : 4*n^2+3 ≤ 2 ^ (3+2*k) := by
    have hnk : n < 2 ^ k := Nat.lt_pow_succ_log_self (by decide) n
    rw [pow_add, mul_comm 2 k, pow_mul]
    have hle : n^2 ≤ (2^k)^2 := Nat.pow_le_pow_left hnk.le _
    have hpos : 0 < n^2 := by positivity
    omega
  refine ⟨hq.trans_le (Nat.pow_le_pow_right (by decide) ?_),?_,?_⟩
  · unfold width
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · intro e
    change (c.w e).natAbs < 2 ^ ((b + (3+2*k))*n)
    rw [add_mul,pow_add,pow_mul 2 (3+2*k)]
    exact (h.2.2.2.1 e).trans_le (Nat.mul_le_mul hq (Nat.pow_le_pow_left hbox _))
  · have hl : Nat.log 2 (Fintype.card I) < Fintype.card I :=
      Nat.log_lt_of_lt_pow hn.ne' Nat.lt_two_pow_self
    unfold width
    apply Nat.mul_le_mul_right
    omega

/-- Choose one replacement per ordered pair. No compatibility between
choices, or between the two orientations, is required. -/
theorem table_of_nus {G : Type*} [AddCommGroup G] {A : Finset G} (h : NoUniqueSums A) :
    ∃ T : Table A, Alternate T ∧ Respects T (fun x : A => x.val) := by
  have choosePair (e : ↥A × ↥A) :
      ∃ z : ↥A × ↥A, z ≠ e ∧ z ≠ e.swap ∧ e.1.val + e.2.val = z.1.val + z.2.val := by
    obtain ⟨u,hu,v,hv,eq,ne⟩ := h _ e.1.property _ e.2.property
    refine ⟨(⟨u,hu⟩,⟨v,hv⟩),?_,?_,eq⟩
    · intro he
      exact ne (.inl ⟨congrArg (fun z => z.1.val) he.symm,congrArg (fun z => z.2.val) he.symm⟩)
    · intro he
      exact ne (.inr ⟨congrArg (fun z => z.2.val) he.symm,congrArg (fun z => z.1.val) he.symm⟩)
  choose T h₁ h₂ hs using choosePair
  exact ⟨T,fun e => ⟨h₁ e,h₂ e⟩,hs⟩

noncomputable def coefficient (B : ℕ) : ℝ := ((2 * Real.log B)^2)⁻¹

theorem coefficient_pos {B : ℕ} (hB : 1 < B) : 0 < coefficient B := by
  have hl := Real.log_pos (show (1:ℝ) < B by exact_mod_cast hB)
  unfold coefficient
  positivity

/-- Soundness for any chosen base, without any assumption of no unique sums. -/
theorem Accepts.lower {B : ℕ} {c : Certificate I} (h : Accepts T (B ^ K (Fintype.card I)) c)
    (hB : 1 < B) {p : ℕ} (hp : p.Prime) {f : I → ZMod p}
    (hf : Respects T f) (inj : Function.Injective f) :
    coefficient B * (Real.log p)^2 ≤ Fintype.card I := by
  have hn : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨c.x⟩
  have hb := Real.log_pos (show (1:ℝ) < B by exact_mod_cast hB)
  have cmp := Real.log_le_log (Nat.cast_pos.mpr hp.pos : (0:ℝ) < p)
    (Nat.cast_le.mpr (h.prime_le hp hf inj))
  rw [Nat.cast_pow, Real.log_pow] at cmp
  have hl : Real.log p ≤ (2 * Real.log B) * √(Fintype.card I : ℝ) :=
    cmp.trans ((mul_le_mul_of_nonneg_right (K_le hn) hb.le).trans_eq (by ring))
  have sq := pow_le_pow_left₀ (Real.log_natCast_nonneg p) hl 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at sq
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2 * Real.log B)^2)).mpr sq

end Green27.PairWeights.Balance

namespace Green27.PairWeights.Dual
open Balance Finset
universe u
variable {I : Type u} [DecidableEq I] [Fintype I] {T : Table I}
  {G : Type u} [AddCommGroup G] {A : Finset G} {M : ℕ}

/-- Infeasibility is witnessed by a single realization separating every
pair simultaneously under each of the prescribed dilations. -/
def Separates (M : ℕ) (f : I → G) :=
  ∀ q : ℕ, 0 < q → q ≤ M → Function.Injective (fun x => q • f x)

omit [Fintype I] [DecidableEq I] in
theorem Separates.inj {f : I → G} (hs : Separates M f) (pos : 1 ≤ M) :
    Function.Injective f := by simpa using hs 1 (by decide) pos

theorem separates_iff (T : Table I) (M : ℕ) :
    Separates M (label T) ↔ ¬ ∃ c, Accepts T M c := by
  constructor
  · rintro hs ⟨c,ne,pos,le,fit,bal⟩
    have hz := evaluate bal (respects_label T)
    rw [nsmul_sub] at hz
    exact ne (hs _ pos le (sub_eq_zero.mp hz))
  · intro no q hq hle x y eq
    by_contra ne
    have kill : q • (label T x - label T y) = 0 := by
      rw [nsmul_sub]
      exact sub_eq_zero.mpr eq
    obtain ⟨w,fit,bal⟩ := lift_period kill
    exact no ⟨⟨x,y,q,w⟩,ne,hq,hle,fit,bal⟩

theorem countermodel_iff (T : Table I) (M : ℕ) :
    (∃ (H : Type u) (_ : AddCommGroup H) (f : I → H), Respects T f ∧ Separates M f) ↔
      ¬ ∃ c, Accepts T M c := by
  constructor
  · rintro ⟨_,_,_,hf,hs⟩ ⟨_,ne,pos,le,_,bal⟩
    have hz := evaluate bal hf
    rw [nsmul_sub] at hz
    exact ne (hs _ pos le (sub_eq_zero.mp hz))
  · exact fun h => ⟨Presented T,inferInstance,label T,respects_label T,(separates_iff T M).mpr h⟩

omit [DecidableEq I] in
theorem realized [DecidableEq G] (alt : Alternate T) {f : I → G}
    (hr : Respects T f) (hi : Function.Injective f) :
    NoUniqueSums (univ.image f) := by
  intro x hx y hy
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  refine ⟨_,mem_image_of_mem _ (mem_univ (T (a,b)).1),
    _,mem_image_of_mem _ (mem_univ (T (a,b)).2),hr (a,b),?_⟩
  rintro (⟨e,f⟩|⟨e,f⟩)
  · exact (alt (a,b)).1 (Prod.ext (hi e.symm) (hi f.symm))
  · exact (alt (a,b)).2 (Prod.ext (hi f.symm) (hi e.symm))

/-- A size-dependent cap, uniform over all choices of the replacement table. -/
def Complete (F : ℕ → ℕ) : Prop :=
  ∀ (I : Type u) [DecidableEq I] [Fintype I] [Nonempty I] (T : Table I),
    Alternate T → ∃ c, Accepts T (F (Fintype.card I)) c

def Uniform (F : ℕ → ℕ) : Prop :=
  ∀ (G : Type u) [AddCommGroup G] (A : Finset G), A.Nonempty → NoUniqueSums A →
    Period A (F A.card)

variable {F : ℕ → ℕ}

theorem to_uniform (h : Complete.{u} F) : Uniform.{u} F := by
  classical
  intro G _ A hn ha
  obtain ⟨T,alt,hr⟩ := table_of_nus ha
  let : Nonempty ↥A := hn.to_subtype
  obtain ⟨c,ne,pos,le,_,bal⟩ := h A T alt
  exact ⟨c.x,c.x.property,c.y,c.y.property,Subtype.val_injective.ne ne,
    c.q,pos,by simpa using le,evaluate bal hr⟩

theorem of_uniform (pos : ∀ n, 1 ≤ F n) (h : Uniform.{u} F) : Complete.{u} F := by
  classical
  intro I _ _ _ T alt
  by_contra fail
  have hs := (separates_iff T _).mpr fail
  have inj := hs.inj (pos _)
  let S := univ.image (label T)
  have hn : S.Nonempty := univ_nonempty.image _
  have he : S.card = Fintype.card I := (card_image_of_injective _ inj).trans card_univ
  obtain ⟨x,hx,y,hy,ne,q,hq,le,hz⟩ := h _ S hn (realized alt (respects_label T) inj)
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  rw [he] at le
  rw [nsmul_sub] at hz
  exact ne (congrArg _ (hs q hq le (sub_eq_zero.mp hz)))

theorem of_minimal (mono : Monotone F)
    (h : ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      Minimal A → Period A (F A.card)) : Uniform.{u} F := by
  classical
  intro G _ A hn ha
  obtain ⟨X,hx,hm⟩ := extract hn ha
  exact (h G X hm).mono hx (mono (card_le_card hx))

/-- Trail-free but at a larger cap. -/
theorem elementary_complete : Complete.{u} (fun n => 4^n) :=
  of_uniform (fun _ => one_le_pow₀ (by decide))
    (of_minimal (fun _ _ le => Nat.pow_le_pow_right (by decide) le) (fun _ _ _ _ => elementary))

/-- A common pair is forced for all additive real-valued solutions of
the letter equations, irrespective of the requested integer cap. -/
theorem real_forced [Nonempty I] (alt : Alternate T) :
    ∃ x y : I, x ≠ y ∧ ∀ f : I → ℝ, Respects T f → f x = f y := by
  obtain ⟨c,ne,pos,_,_,bal⟩ := elementary_complete I T alt
  refine ⟨c.x,c.y,ne,fun f hf => ?_⟩
  have eq := evaluate bal hf
  rw [nsmul_eq_mul] at eq
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by positivity))

noncomputable def cap (B n : ℕ) : ℕ := B ^ K n

lemma cap_pos {B : ℕ} (hb : 1 ≤ B) (n : ℕ) : 1 ≤ cap B n := one_le_pow₀ hb

lemma cap_mono {B : ℕ} (hb : 1 ≤ B) : Monotone (cap B) := by
  intro m n le
  exact Nat.pow_le_pow_right hb (Nat.ceil_mono (Real.sqrt_le_sqrt (Nat.cast_le.mpr le)))

theorem with_bits {B : ℕ} (h : Complete.{u} (cap B)) [Nonempty I] (alt : Alternate T) :
    let n := Fintype.card I
    ∃ c, Accepts T (B ^ K n) c ∧ c.q < 2 ^ width B n ∧
      (∀ e, (c.w e).natAbs < 2 ^ width B n) ∧
      width B n ≤ (Nat.log 2 B + 4 + 2*n)*n := by
  obtain ⟨c,hc⟩ := h I T alt
  exact ⟨c,hc,hc.bit_size⟩

end Green27.PairWeights.Dual
