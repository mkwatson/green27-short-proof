module

public import SpotProgram.PairWeights.IntegerDual
public import SpotProgram.PairWeights.Slices
public import SpotProgram.PairWeights.Exit
public import SpotProgram.PairWeights.Projection

@[expose] public section

open Green27 (NoUniqueSums m)

/-! Quantified growth formulations of the certificate problem. -/
namespace Green27.PairWeights.Dual
open Finset Balance
open scoped Pointwise

universe u
variable {G : Type u} [AddCommGroup G] {A : Finset G} {B L M : ℕ}

/-- Logarithmic growth lost when two letters are identified. No
restriction on the orders of the differences or on small rectangles. -/
def Relative (F : ℕ → ℕ) : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (A : Finset G),
    A.Nonempty → NoUniqueSums A →
    ∃ (H : Type u) (_ : AddCommGroup H) (f : G →+ H), Collapses A f ∧
      ∀ s : ℕ, (s • A).card ≤ F A.card * size f (s • A)

/-- The same threshold works in both directions. -/
theorem complete_iff_relative {F : ℕ → ℕ} (pos : ∀ n, 1 ≤ F n) (mono : Monotone F) :
    Complete.{u} F ↔ Relative.{u} F := by
  constructor
  · intro h G _ _ A hn ha
    obtain ⟨H,inst,f,hf,bound⟩ := compress (to_uniform h G A hn ha)
    exact ⟨H,inst,f,hf,fun _ => bound _⟩
  · intro h
    apply of_uniform pos
    apply of_minimal mono
    intro G _ _ A hm
    obtain ⟨H,inst,f,hf,bound⟩ := h G A hm.1 hm.2.1
    exact recover hm le_rfl hf (bound A.card)

/-- Only test lengths for which positive dilates below the current
sumset size are injective on the original letters. -/
def Regular (A : Finset G) (m : ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → q < m → ∀ x ∈ A, ∀ y ∈ A, q • x = q • y → x = y

theorem regular_le (hp : Period A M) {m : ℕ} (hr : Regular A m) : m ≤ M := by
  obtain ⟨x,hx,y,hy,ne,q,pos,le,kill⟩ := hp
  by_contra! lt
  rw [nsmul_sub] at kill
  exact ne (hr _ pos (le.trans_lt lt) _ hx _ hy (sub_eq_zero.mp kill))

theorem regular_of_no {m : ℕ} (no : ¬ Period A M) (le : m ≤ M) : Regular A m := by
  intro q hq hlt x hx y hy he
  by_contra ne
  exact no ⟨x,hx,y,hy,ne,q,hq,hlt.le.trans le,by rw [nsmul_sub,he,sub_self]⟩

/-- The short-sum estimate needed in the hard branch. The exponent
is K throughout. The sharper small-s estimates are not assumed. -/
def Growth (L : ℕ) : Prop :=
  ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] (A : Finset G), A.Nonempty →
    NoUniqueSums A → Escapes A (K A.card) →
    ∀ s : ℕ, s ≤ K A.card → Regular A (s • A).card → (s • A).card ≤ cap L A.card

theorem to_growth (h : Complete.{u} (cap B)) : Growth.{u} B :=
  fun G _ _ A hn ha _ _ _ hr => regular_le (to_uniform h G A hn ha) hr

theorem card_le_exp (n : ℕ) : n ≤ 4 ^ K n := by
  calc
    n ≤ K n ^ 2 := card_le_K_sq n
    _ ≤ (2 ^ K n)^2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self.le) _
    _ = 4 ^ K n := by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl

theorem jump (hl : 8 ≤ L) (n : ℕ) : cap L n * n ≤ cap (L^(L+1)) n := by
  have hb : 1 ≤ L := by omega
  calc
    cap L n * n ≤ L ^ K n * 4 ^ K n := Nat.mul_le_mul_left _ (card_le_exp n)
    _ = (L * 4) ^ K n := (mul_pow _ _ _).symm
    _ ≤ (L^(L+1)) ^ K n := by
      apply Nat.pow_le_pow_left
      rw [pow_succ']
      exact Nat.mul_le_mul_left L ((show 4 ≤ L by omega).trans (Nat.le_self_pow (by omega) L))

variable [DecidableEq G]

/-- One-step induction. A counterexample to the certificate cannot jump
from the current bound to a sumset outside the range of the growth test. -/
theorem no_jump (hl : 8 ≤ L) (g : Growth.{u} L) (hn : A.Nonempty)
    (ha : NoUniqueSums A) (he : Escapes A (K A.card))
    (no : ¬ Period A (cap (L^(L+1)) A.card)) (s : ℕ) (hs : s ≤ K A.card) :
    (s • A).card ≤ cap L A.card := by
  induction s with
  | zero => simpa using cap_pos (show 1 ≤ L by omega) A.card
  | succ s ih =>
    apply g G A hn ha he _ hs
    apply regular_of_no no
    rw [succ_nsmul]
    exact card_add_le.trans ((Nat.mul_le_mul_right _ (ih (by omega))).trans (jump hl _))

/-- Pascal's step applies both to a small rectangle and to the whole set.
All uses of a growth input are isolated in the caller. -/
theorem from_rectangle (L : ℕ) (hn : A.Nonempty) (ha : NoUniqueSums A)
    {U V : Finset G} (hUA : U ⊆ A) (hVA : V ⊆ A) (hU : U.Nonempty) (hV : V.Nonempty)
    (hclosed : ¬ HasExit A U V) (hsize : (K A.card • (U ∪ V)).card ≤ cap L A.card) :
    Period A (cap (L^(L+1)) A.card) := by
  have hordered : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c := by
    intro a haU b hbV
    obtain ⟨u, hu, v, hv, heq, hdiff⟩ := ha a (hUA haU) b (hVA hbV)
    have hin : (u ∈ U ∧ v ∈ V) ∨ (v ∈ U ∧ u ∈ V) := by
      by_contra h
      exact hclosed ⟨a, haU, b, hbV, u, hu, v, hv, heq, h⟩
    rcases hin with ⟨huU, hvV⟩ | ⟨hvU, huV⟩
    · refine ⟨u, huU, v, hvV, heq, ?_⟩
      intro h
      exact hdiff (.inl ⟨h, add_left_cancel (by simpa only [h] using heq)⟩)
    · have heq' : a + b = v + u := by simpa only [add_comm u v] using heq
      refine ⟨v, hvU, u, huV, heq', ?_⟩
      intro h
      exact hdiff (.inr ⟨h, add_left_cancel (by simpa only [h] using heq')⟩)
  obtain ⟨x,hx,y,hy,ne,q,pos,le,hz⟩ :=
    pascal_period (L:=L) hU hV hordered (K_pos (card_pos.mpr hn)) hsize
  refine ⟨x,hUA hx,y,hUA hy,ne,q,pos,le.trans ?_,hz⟩
  unfold cap
  rw [← pow_mul L (L+1), Nat.mul_comm (L+1), pow_mul]
  exact Nat.pow_le_pow_left hsize _

/-- Both the absolute and restricted estimates use this same split. -/
theorem split (hl : 8 ≤ L) (hn : A.Nonempty) (ha : NoUniqueSums A)
    (pay : Escapes A (K A.card) → ¬ Period A (cap (L^(L+1)) A.card) →
      (K A.card • A).card ≤ cap L A.card) : Period A (cap (L^(L+1)) A.card) := by
  by_cases he : Escapes A (K A.card)
  · by_contra no
    have full : ¬ HasExit A A A := by
      rintro ⟨a,_,b,_,c,hc,d,hd,_,exit⟩
      exact exit (.inl ⟨hc,hd⟩)
    apply no
    apply from_rectangle L hn ha Subset.rfl Subset.rfl hn hn full
    rw [union_self]
    exact pay he no
  · change ¬ (∀ U ⊆ A, ∀ V ⊆ A, U.Nonempty → V.Nonempty →
        U.card < K A.card → V.card < K A.card → HasExit A U V) at he
    push Not at he
    obtain ⟨U,hu,V,hv,hU,hV,su,sv,closed⟩ := he
    exact from_rectangle L hn ha hu hv hU hV closed
      ((small_sumsets su.le sv.le).trans (Nat.pow_le_pow_left hl _))

theorem short_of_growth (hl : 8 ≤ L) (g : Growth.{u} L) (hn : A.Nonempty)
    (ha : NoUniqueSums A) : Period A (cap (L^(L+1)) A.card) := by
  exact split hl hn ha (fun he no => no_jump hl g hn ha he no _ le_rfl)

theorem of_growth (hl : 8 ≤ L) (g : Growth.{u} L) :
    Complete.{u} (cap (L^(L+1))) := by
  apply of_uniform (cap_pos (one_le_pow₀ (show 1 ≤ L by omega)))
  intro H _ S hn ha
  classical
  exact short_of_growth hl g hn ha

/-- The comparison of absolute bases is explicit in both directions. -/
theorem complete_iff_growth :
    (∃ B : ℕ, 8 ≤ B ∧ Complete.{u} (cap B)) ↔ (∃ L : ℕ, 8 ≤ L ∧ Growth.{u} L) := by
  constructor
  · rintro ⟨B,hB,h⟩
    exact ⟨B,hB,to_growth h⟩
  · rintro ⟨L,hL,h⟩
    exact ⟨L^(L+1),hL.trans (Nat.le_self_pow (by omega) _),of_growth hL h⟩

end Green27.PairWeights.Dual
