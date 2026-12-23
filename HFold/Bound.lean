import HFold.General
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The split ternary construction and the h-fold upper bound

Li's ternary progression is split as
`C = K ∪ R_0 ∪ … ∪ R_N`, where the core `K` is the short `lowerDigit`'s, the jump `lowerDigit`'s and the
end interval (size `≤ k + N/k + 54`), and the `R_i` are dealt into `n = h - 1` classes
by `i mod n`. With `S_g = K ∪ {R_i : i ≡ g}` and `A = ⋃ (S_g + S_g)`, `A` has no unique
h-sums, and `|A| ≤ T²/(2(h-1)) + 2 T^{3/2} + O(h T)` with `T = log₃ p`.
-/

open scoped Pointwise
open Finset

namespace HFold

private def quotient (p i : ℕ) : ℤ := (p / 3 ^ i : ℕ)

private def lowerDigit (p i : ℕ) : ℤ := -quotient p i

private def differenceDigit (p k i : ℕ) : ℤ :=
  quotient p i - quotient p (i + (k - 1))

private lemma digit (p i : ℕ) :
    0 ≤ quotient p i - 3 * quotient p (i+1) ∧
      quotient p i - 3 * quotient p (i+1) ≤ 2 := by
  have h := Nat.mod_lt (p / 3^i) (by decide : 0 < 3)
  have e := Nat.mod_add_div (p / 3^i) 3
  simp only [quotient, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

private lemma consecutive (p k i : ℕ) :
    -2 ≤ 3 * differenceDigit p k (i+1) - differenceDigit p k i ∧
      3 * differenceDigit p k (i+1) - differenceDigit p k i ≤ 2 := by
  have a := digit p i
  have b := digit p (i + (k-1))
  simp only [differenceDigit, show i + 1 + (k-1) = i + (k-1) + 1 by omega]
  omega

private lemma jump (p i : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ 3 * lowerDigit p (i+k) - (lowerDigit p i + differenceDigit p k i) ∧
      3 * lowerDigit p (i+k) - (lowerDigit p i + differenceDigit p k i) ≤ 2 := by
  have h := digit p (i + (k-1))
  simp only [lowerDigit, differenceDigit]
  rw [show i+k = i + (k-1) + 1 by omega]
  omega

private lemma end_bounds {p N k : ℕ} (hn : Nat.log 3 p = N + 2) (hp : 0 < p) (hk : 2 ≤ k) :
    (-26 ≤ lowerDigit p N ∧ lowerDigit p N ≤ -9) ∧
      6 ≤ differenceDigit p k N ∧ differenceDigit p k N ≤ 26 := by
  have low : 9 * 3^N ≤ p := by
    simpa [hn, pow_add, mul_comm] using Nat.pow_log_le_self 3 hp.ne'
  have high : p < 27 * 3^N := by
    rw [mul_comm, show 27 = 3^3 by decide, ← pow_add, ← show (N+2).succ = N+3 by omega, ← hn]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 3) p
  have a : 9 ≤ p / 3^N := (Nat.le_div_iff_mul_le (by positivity)).mpr low
  have b : p / 3^N < 27 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr high
  have c : p / 3^(N+(k-1)) ≤ p / 3^(N+1) :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by positivity)
  have d := (digit p N).1
  have e : 0 ≤ ((p / 3^(N+(k-1)) : ℕ) : ℤ) := Int.natCast_nonneg _
  simp only [lowerDigit, differenceDigit, quotient] at d ⊢
  omega

variable {p N k : ℕ}

/-- The shared core: short `lowerDigit`'s, jump `lowerDigit`'s, and the end interval. -/
def core (p N k : ℕ) : Finset (ZMod p) :=
  ((Finset.range k).image fun j => (lowerDigit p j : ZMod p)) ∪
  ((Finset.range (N/k+1)).image fun j => (lowerDigit p (N%k + j*k) : ZMod p)) ∪
  ((Finset.Icc (lowerDigit p N) (differenceDigit p k N)).image fun z : ℤ => (z : ZMod p))

/-- Class `g`: the `R_i` with `i ≡ g (mod n)`. -/
def cls (p N k n g : ℕ) : Finset (ZMod p) :=
  ((Finset.range (N/n+1)).filter (fun j => g + j*n ≤ N)).image
    fun j => (differenceDigit p k (g + j*n) : ZMod p)

def part (p N k n : ℕ) (g : Fin n) : Finset (ZMod p) := core p N k ∪ cls p N k n g

/-- The h-fold set, for `n = h - 1` classes. -/
def bigA (p N k n : ℕ) : Finset (ZMod p) :=
  Finset.univ.biUnion fun g : Fin n => part p N k n g + part p N k n g

lemma core_Y {j : ℕ} (hj : j < k) : (lowerDigit p j : ZMod p) ∈ core p N k :=
  mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩))

lemma core_jump {a : ℕ} (ha : a ≤ N / k) : (lowerDigit p (N%k + a*k) : ZMod p) ∈ core p N k :=
  mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨a, mem_range.mpr (by omega), rfl⟩))

lemma core_interval {z : ℤ} (hlo : lowerDigit p N ≤ z) (hhi : z ≤ differenceDigit p k N) :
    (z : ZMod p) ∈ core p N k :=
  mem_union_right _ (mem_image.mpr ⟨z, mem_Icc.mpr ⟨hlo, hhi⟩, rfl⟩)

private def seed (p N k : ℕ) : Finset (ZMod p) :=
  core p N k ∪ ((range (N + 1)).image fun i => (differenceDigit p k i : ZMod p))

private lemma mem_R {i : ℕ} (hi : i ≤ N) : (differenceDigit p k i : ZMod p) ∈ seed p N k :=
  mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le hi)))

private lemma mem_Y {j : ℕ} (hj : j < k) : (lowerDigit p j : ZMod p) ∈ seed p N k :=
  mem_union_left _ (core_Y hj)

private lemma mem_interval {z : ℤ} (hl : lowerDigit p N ≤ z) (hu : z ≤ differenceDigit p k N) :
    (z : ZMod p) ∈ seed p N k :=
  mem_union_left _ (core_interval hl hu)

lemma part_sub_seed {n : ℕ} (g : Fin n) : part p N k n g ⊆ seed p N k := by
  apply union_subset subset_union_left
  intro x hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  exact mem_R (mem_filter.mp hj).2

lemma cover {n : ℕ} (hn : 0 < n) : ∀ w ∈ seed p N k, ∃ g : Fin n, w ∈ part p N k n g := by
  intro w hw
  rcases mem_union.mp hw with hc | hr
  · exact ⟨⟨0, hn⟩, mem_union_left _ hc⟩
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
  have hindex : i ≤ N := by simpa using mem_range.mp hi
  refine ⟨⟨i % n, Nat.mod_lt i hn⟩, mem_union_right _ (mem_image.mpr ⟨i / n, ?_, ?_⟩)⟩
  · apply mem_filter.mpr
    exact ⟨mem_range.mpr (Nat.succ_le_succ (Nat.div_le_div_right hindex)), by
      simpa only [Nat.mod_add_div'] using hindex⟩
  · change (differenceDigit p k (i % n + i / n*n) : ZMod p) = differenceDigit p k i
    rw [Nat.mod_add_div']

/-- Integers closer than `p` and distinct stay distinct mod `p`. -/
lemma cast_ne {a b : ℤ} (hne : a ≠ b) (h1 : a - b < p) (h2 : b - a < p) :
    (a : ZMod p) ≠ (b : ZMod p) := by
  rw [Ne, ZMod.intCast_eq_intCast_iff_dvd_sub]
  intro hd
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
  omega

lemma good_interior (hp : 3 ≤ p) (z : ℤ) (hl : lowerDigit p N < z) (hr : z < differenceDigit p k N) :
    Good (core p N k) (seed p N k) (z : ZMod p) := by
  intro f
  have hp' : (3 : ℤ) ≤ p := by exact_mod_cast hp
  have ne1 : ((z+1 : ℤ) : ZMod p) ≠ (z : ZMod p) := cast_ne (by omega) (by omega) (by omega)
  have ne2 : ((z-1 : ℤ) : ZMod p) ≠ (z : ZMod p) := cast_ne (by omega) (by omega) (by omega)
  have ne3 : ((z-1 : ℤ) : ZMod p) ≠ ((z+1 : ℤ) : ZMod p) :=
    cast_ne (by omega) (by omega) (by omega)
  have hsum : (z : ZMod p) + z + z = ((z+1 : ℤ) : ZMod p) + ((z-1 : ℤ) : ZMod p) + (z : ZMod p) := by
    push_cast; ring
  by_cases hf : ((z+1 : ℤ) : ZMod p) = f
  · refine ⟨((z-1 : ℤ) : ZMod p), core_interval (by omega) (by omega),
      ((z+1 : ℤ) : ZMod p), core_interval (by omega) (by omega), z,
      mem_interval hl.le hr.le, by rw [hsum]; abel, ne2, ?_⟩
    rw [← hf]; exact ne3
  · exact ⟨_, core_interval (by omega) (by omega), _, core_interval (by omega) (by omega), z,
      mem_interval hl.le hr.le, hsum, ne1, hf⟩

/-- Digit case: `3x = a + D` with `a ∈ C` and `|D| ≤ 4`. One of `u ∈ {-1, 0, 1}` works. -/
lemma good_digit (hp : 3 ≤ p) (hb : lowerDigit p N ≤ -9 ∧ 6 ≤ differenceDigit p k N) {x a : ZMod p}
    (ha : a ∈ seed p N k) (D : ℤ) (hD1 : -4 ≤ D) (hD2 : D ≤ 4)
    (he : x + x + x = a + (D : ZMod p)) : Good (core p N k) (seed p N k) x := by
  intro f
  have hp' : (3 : ℤ) ≤ p := by exact_mod_cast hp
  have m1 : ((-1 : ℤ) : ZMod p) ≠ ((0 : ℤ) : ZMod p) := cast_ne (by omega) (by omega) (by omega)
  have m2 : ((1 : ℤ) : ZMod p) ≠ ((0 : ℤ) : ZMod p) := cast_ne (by omega) (by omega) (by omega)
  have m3 : ((-1 : ℤ) : ZMod p) ≠ ((1 : ℤ) : ZMod p) := cast_ne (by omega) (by omega) (by omega)
  have key : ∀ e : ℤ, -1 ≤ e → e ≤ 1 → (e : ZMod p) ≠ x → (e : ZMod p) ≠ f →
      ∃ u ∈ core p N k, ∃ v ∈ core p N k, ∃ w ∈ seed p N k,
        x + x + x = u + v + w ∧ u ≠ x ∧ u ≠ f := by
    intro e h1 h2 hx hf
    refine ⟨e, core_interval (by omega) (by omega), ((D - e : ℤ) : ZMod p),
      core_interval (by omega) (by omega), a, ha, ?_, hx, hf⟩
    rw [he]; push_cast; ring
  by_cases c1 : ((-1 : ℤ) : ZMod p) ≠ x ∧ ((-1 : ℤ) : ZMod p) ≠ f
  · exact key (-1) le_rfl (by norm_num) c1.1 c1.2
  by_cases c2 : ((0 : ℤ) : ZMod p) ≠ x ∧ ((0 : ℤ) : ZMod p) ≠ f
  · exact key 0 (by norm_num) (by norm_num) c2.1 c2.2
  refine key 1 (by norm_num) le_rfl ?_ ?_
  · intro h1x
    have e1 : ((-1 : ℤ) : ZMod p) = f := by
      by_contra hne; exact c1 ⟨fun h => m3 (h.trans h1x.symm), hne⟩
    have e2 : ((0 : ℤ) : ZMod p) = f := by
      by_contra hne; exact c2 ⟨fun h => m2 (h1x.trans h.symm), hne⟩
    exact m1 (e1.trans e2.symm)
  · intro h1f
    have e1 : ((-1 : ℤ) : ZMod p) = x := by
      by_contra hne; exact c1 ⟨hne, fun h => m3 (h.trans h1f.symm)⟩
    have e2 : ((0 : ℤ) : ZMod p) = x := by
      by_contra hne; exact c2 ⟨hne, fun h => m2 (h1f.trans h.symm)⟩
    exact m1 (e1.trans e2.symm)

/-- Distinct quotients in range give distinct residues. -/
lemma Y_ne (hn : Nat.log 3 p = N + 2) (hp : 0 < p) {j k : ℕ} (hk : 1 ≤ k) (hjk : j + k ≤ N) :
    (lowerDigit p j : ZMod p) ≠ (lowerDigit p (j+k) : ZMod p) := by
  let Q (i : ℕ) := p / 3^i
  have step (i j : ℕ) (e : i ≤ j) : Q j ≤ Q i :=
    Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) e) (by positivity)
  have upper : Q j ≤ p := Nat.div_le_self _ _
  have pos : 0 < Q (j+k) := by
    have exp_le : 3^(j+k) ≤ 3^(Nat.log 3 p) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.div_pos (exp_le.trans (Nat.pow_log_le_self 3 hp.ne')) (by positivity)
  have descent := step (j+1) (j+k) (by omega)
  have hd := (digit p j).1
  change 0 ≤ (Q j : ℤ) - 3 * (Q (j+1) : ℤ) at hd
  have lt : Q (j+k) < Q j := by omega
  apply cast_ne
  all_goals simp only [lowerDigit, quotient]
  all_goals dsimp [Q] at upper pos lt
  all_goals omega

lemma good_jump (hn : Nat.log 3 p = N + 2) (hp : 3 ≤ p) (hk : 2 ≤ k) {a : ℕ}
    (ha : a + 1 ≤ N / k) :
    Good (core p N k) (seed p N k) (lowerDigit p (N%k + (a+1)*k) : ZMod p) := by
  have hjN : N % k + a * k + k ≤ N := by
    have := Nat.mod_add_div' N k
    have := Nat.mul_le_mul_right k ha
    rw [Nat.succ_mul] at this
    omega
  have he : N % k + (a+1)*k = (N % k + a * k) + k := by rw [Nat.succ_mul]; omega
  rw [he]
  have hb := end_bounds hn (by omega) hk
  have hJ := jump p (N % k + a * k) hk
  have hYmem : (lowerDigit p (N % k + a * k) : ZMod p) ∈ core p N k := core_jump (by omega)
  have hRmem : (differenceDigit p k (N % k + a * k) : ZMod p) ∈ seed p N k := mem_R (by omega)
  have hYx : (lowerDigit p (N % k + a * k) : ZMod p) ≠ lowerDigit p (N % k + a * k + k) :=
    Y_ne hn (by omega) (by omega) hjN
  generalize hjdef : N % k + a * k = j at hJ hYmem hRmem hYx hjN
  set d := 3 * lowerDigit p (j+k) - (lowerDigit p j + differenceDigit p k j) with hd
  have hdmem : (d : ZMod p) ∈ core p N k := core_interval (by omega) (by omega)
  have hsum : (lowerDigit p (j+k) : ZMod p) + lowerDigit p (j+k) + lowerDigit p (j+k) =
      (lowerDigit p j : ZMod p) + (d : ZMod p) + (differenceDigit p k j : ZMod p) := by
    have h3 : (3 * lowerDigit p (j+k) : ℤ) = lowerDigit p j + d + differenceDigit p k j := by rw [hd]; ring
    have h4 := congrArg (Int.cast : ℤ → ZMod p) h3
    push_cast at h4
    linear_combination h4
  intro f
  by_cases c1 : (lowerDigit p j : ZMod p) = f
  · by_cases c2 : (d : ZMod p) = lowerDigit p (j+k)
    · rw [← c2]
      exact good_interior hp d (by omega) (by omega) f
    · by_cases c3 : (d : ZMod p) = f
      · refine good_digit hp ⟨hb.1.2, hb.2.1⟩ hRmem (2*d) (by omega) (by omega) ?_ f
        rw [hsum, c1.trans c3.symm]; push_cast; ring
      · exact ⟨d, hdmem, lowerDigit p j, hYmem, differenceDigit p k j, hRmem, by rw [hsum]; ring, c2, c3⟩
  · exact ⟨lowerDigit p j, hYmem, d, hdmem, differenceDigit p k j, hRmem, hsum, hYx, c1⟩

/-- Every element of Li's ternary seed is good with respect to the core. -/
theorem good_seed (hn : Nat.log 3 p = N + 2) (hp : 3 ≤ p) (hk : 2 ≤ k) :
    ∀ x ∈ seed p N k, Good (core p N k) (seed p N k) x := by
  have hb := end_bounds hn (by omega) hk
  have hb' : lowerDigit p N ≤ -9 ∧ 6 ≤ differenceDigit p k N := ⟨hb.1.2, hb.2.1⟩
  have hY : ∀ j < k, Good (core p N k) (seed p N k) (lowerDigit p j : ZMod p) := by
    rintro (_ | j) hj
    · have e : (lowerDigit p 0 : ZMod p) = ((0 : ℤ) : ZMod p) := by
        simp [lowerDigit, quotient]
      rw [e]
      exact good_interior hp 0 (by omega) (by omega)
    · refine good_digit hp hb' (mem_Y (by omega : j < k)) (3 * lowerDigit p (j+1) - lowerDigit p j)
        (by have := digit p j; unfold lowerDigit; omega) (by have := digit p j; unfold lowerDigit; omega) ?_
      push_cast; ring
  have hR : ∀ i ≤ N, Good (core p N k) (seed p N k) (differenceDigit p k i : ZMod p) := by
    rintro (_ | i) hi
    · have e : (differenceDigit p k 0 : ZMod p) = lowerDigit p (k-1) := by
        simp [differenceDigit, lowerDigit, quotient]
      rw [e]
      exact hY _ (by omega)
    · refine good_digit hp hb' (mem_R (by omega : i ≤ N)) (3 * differenceDigit p k (i+1) - differenceDigit p k i)
        (by have := consecutive p k i; omega) (by have := consecutive p k i; omega) ?_
      push_cast; ring
  have hJ (a : ℕ) (ha : a ≤ N/k) :
      Good (core p N k) (seed p N k) (lowerDigit p (N%k+a*k) : ZMod p) := by
    cases a with
    | zero => simpa using hY (N%k) (Nat.mod_lt N (by omega : 0 < k))
    | succ a => exact good_jump hn hp hk ha
  have in_interval (z : ℤ) (low : lowerDigit p N ≤ z) (high : z ≤ differenceDigit p k N) :
      Good (core p N k) (seed p N k) (z : ZMod p) := by
    by_cases l : z = lowerDigit p N
    · subst z
      have at_end := hJ (N / k) (Nat.le_refl _)
      rwa [Nat.mod_add_div'] at at_end
    by_cases u : z = differenceDigit p k N
    · exact u.symm ▸ hR N le_rfl
    exact good_interior hp z (lt_of_le_of_ne low (Ne.symm l)) (lt_of_le_of_ne high u)
  intro x hx
  rcases mem_union.mp hx with hc | hr
  · simp only [core, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_Icc] at hc
    rcases hc with (⟨j, hj, rfl⟩ | ⟨a, ha, rfl⟩) | ⟨z, ⟨zl, zu⟩, rfl⟩
    · exact hY j hj
    · exact hJ a (by omega)
    · exact in_interval z zl zu
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hr
    exact hR i (by have := mem_range.mp hi; omega)

theorem bigA_noUniqueSumsH {n : ℕ} (hn0 : 0 < n) (hn : Nat.log 3 p = N + 2) (hp : 3 ≤ p)
    (hk : 2 ≤ k) : NoUniqueSumsH (n+1) (bigA p N k n) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  unfold bigA
  refine classes_noUniqueSumsH (by simp) (part p N k n) (core p N k) (seed p N k)
    part_sub_seed ?_ (good_seed hn hp hk)
  intro v hv w hw
  obtain ⟨g, hg⟩ := cover hn0 w hw
  exact ⟨g, add_mem_add (mem_union_left _ hv) hg⟩

lemma core_card (hn : Nat.log 3 p = N + 2) (hp : 0 < p) (hk : 2 ≤ k) :
    (core p N k).card ≤ k + (N/k+1) + 53 := by
  have hb := end_bounds hn hp hk
  have i1 : ((Finset.range k).image fun j => (lowerDigit p j : ZMod p)).card ≤ k :=
    card_image_le.trans (card_range k).le
  have i2 : ((Finset.range (N/k+1)).image fun j => (lowerDigit p (N%k + j*k) : ZMod p)).card ≤ N/k+1 :=
    card_image_le.trans (card_range _).le
  have i3 : ((Finset.Icc (lowerDigit p N) (differenceDigit p k N)).image fun z : ℤ => (z : ZMod p)).card ≤ 53 :=
    card_image_le.trans (by rw [Int.card_Icc]; omega)
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
    (Nat.add_le_add i1 i2)) i3)

lemma cls_card (n g : ℕ) : (cls p N k n g).card ≤ N/n + 1 :=
  card_image_le.trans ((card_filter_le _ _).trans (card_range _).le)

lemma core_card_ge (hn : Nat.log 3 p = N + 2) (hp : 3 ≤ p) (hk : 2 ≤ k) :
    2 ≤ (core p N k).card := by
  have hb := end_bounds hn (by omega) hk
  have hp' : (3 : ℤ) ≤ p := by exact_mod_cast hp
  exact Finset.one_lt_card.mpr ⟨((0 : ℤ) : ZMod p), core_interval (by omega) (by omega),
    ((1 : ℤ) : ZMod p), core_interval (by omega) (by omega),
    cast_ne (by omega) (by omega) (by omega)⟩

private lemma sumset_card {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) :
    2 * (A + A).card ≤ A.card * (A.card + 1) := by
  let total : Sym2 G → G := Sym2.lift ⟨fun u v => u+v, add_comm⟩
  have image : A.sym2.image total = A + A := by
    ext x
    constructor
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
      induction y using Sym2.inductionOn with
      | _ u v =>
        exact add_mem_add (mk_mem_sym2_iff.mp hy).1 (mk_mem_sym2_iff.mp hy).2
    · intro hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
      exact mem_image.mpr ⟨s(u,v), mk_mem_sym2_iff.mpr ⟨hu,hv⟩, rfl⟩
  calc
    2 * (A+A).card ≤ 2 * A.sym2.card := by rw [← image]; gcongr; exact card_image_le
    _ = 2 * (A.card+1).choose 2 := by rw [card_sym2]
    _ ≤ A.card * (A.card+1) := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm (A.card+1)]
      exact Nat.mul_div_le _ _

lemma bigA_card (n : ℕ) (hn : Nat.log 3 p = N + 2) (hp : 0 < p) (hk : 2 ≤ k) :
    2 * (bigA p N k n).card ≤
      n * ((k + (N/k+1) + 53 + (N/n+1)) * (k + (N/k+1) + 53 + (N/n+1) + 1)) := by
  set M := k + (N/k+1) + 53 + (N/n+1)
  have hpart : ∀ g : Fin n, (part p N k n g).card ≤ M := fun g =>
    (card_union_le _ _).trans (Nat.add_le_add (core_card hn hp hk) (cls_card n g))
  calc 2 * (bigA p N k n).card
      ≤ 2 * ∑ g : Fin n, (part p N k n g + part p N k n g).card :=
        Nat.mul_le_mul_left 2 card_biUnion_le
    _ = ∑ g : Fin n, 2 * (part p N k n g + part p N k n g).card := by rw [Finset.mul_sum]
    _ ≤ ∑ _g : Fin n, M * (M + 1) := Finset.sum_le_sum fun g _ =>
        (sumset_card _).trans
          (Nat.mul_le_mul (hpart g) (Nat.add_le_add_right (hpart g) 1))
    _ = n * (M * (M + 1)) := by simp

lemma bigA_card_ge {n : ℕ} (hn0 : 0 < n) (hn : Nat.log 3 p = N + 2) (hp : 3 ≤ p)
    (hk : 2 ≤ k) : 2 ≤ (bigA p N k n).card :=
  (core_card_ge hn hp hk).trans <| (card_le_card subset_union_left).trans <|
    (Finset.card_le_card_add_self).trans <| card_le_card <|
      Finset.subset_biUnion_of_mem (fun g : Fin n => part p N k n g + part p N k n g)
        (Finset.mem_univ ⟨0, hn0⟩)

/-- **Main theorem.** For every `h ≥ 2` and every `p ≥ 81` (no primality needed),
`m_h(p) ≤ T²/(2(h-1)) + 2 T √T + 1000 h T`, with `T = log₃ p`. -/
theorem mh_upper (h : ℕ) (hh : 2 ≤ h) (p : ℕ) (hp : 81 ≤ p) :
    (mh h p : ℝ) ≤ (Real.logb 3 p)^2 / (2 * ((h : ℝ) - 1))
      + 2 * Real.logb 3 p * Real.sqrt (Real.logb 3 p) + 1000 * h * Real.logb 3 p := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  have hn0 : 0 < n := by omega
  have hl : 4 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (show 3 ^ 4 ≤ p by omega)
  set N := Nat.log 3 p - 2 with hNdef
  have hn : Nat.log 3 p = N + 2 := by omega
  have hs0 : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr (by omega)
  set k := Nat.sqrt N + 1 with hkdef
  have hk : 2 ≤ k := by omega
  have hle : mh (n+1) p ≤ (bigA p N k n).card :=
    minimumH_le (bigA_card_ge hn0 hn (by omega) hk) (bigA_noUniqueSumsH hn0 hn (by omega) hk)
  have hcard := bigA_card n hn (by omega) hk
  have hq : N / k ≤ Nat.sqrt N := by
    have := (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr (Nat.lt_succ_sqrt N)
    omega
  set M := k + (N/k+1) + 53 + (N/n+1) with hMdef
  have hM : M ≤ N/n + 2 * Nat.sqrt N + 56 := by omega
  set T := Real.logb 3 p with hTdef
  have hlog : (Nat.log 3 p : ℝ) ≤ T := by
    simpa only [Nat.cast_ofNat] using Real.natLog_le_logb p 3
  have hNT : (N : ℝ) ≤ T := le_trans (by exact_mod_cast (show N ≤ Nat.log 3 p by omega)) hlog
  have hT : 4 ≤ T := le_trans (by exact_mod_cast hl) hlog
  set s := Real.sqrt T with hsdef
  have hss : s * s = T := Real.mul_self_sqrt (by linarith)
  have hs0' : 0 ≤ s := Real.sqrt_nonneg T
  have hs2 : 2 ≤ s := by nlinarith
  have hsT : 2 * s ≤ T := by nlinarith
  have hsq : (Nat.sqrt N : ℝ) ≤ s := by
    apply Real.le_sqrt_of_sq_le
    apply le_trans _ hNT
    exact_mod_cast Nat.sqrt_le' N
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  set a := T / n with hadef
  have hna : (n : ℝ) * a = T := by rw [hadef]; field_simp
  have hdiv : ((N / n : ℕ) : ℝ) ≤ a := Nat.cast_div_le.trans (by rw [hadef]; exact div_le_div_of_nonneg_right hNT hnr.le)
  have hMr : (M : ℝ) ≤ a + 2 * s + 56 := by
    have := (Nat.cast_le (α := ℝ)).mpr hM
    push_cast at this
    linarith
  have hc : 2 * ((bigA p N k n).card : ℝ) ≤ n * ((M : ℝ) * (M + 1)) := by exact_mod_cast hcard
  have hMM : (M : ℝ) * (M + 1) ≤ (a + 2 * s + 56) * (a + 2 * s + 56 + 1) :=
    mul_le_mul hMr (by linarith) (by positivity) (by positivity)
  have hc2 : 2 * ((bigA p N k n).card : ℝ) ≤ n * ((a + 2 * s + 56) * (a + 2 * s + 56 + 1)) :=
    hc.trans (mul_le_mul_of_nonneg_left hMM hnr.le)
  have e1 : (n : ℝ) * ((a + 2 * s + 56) * (a + 2 * s + 56 + 1)) =
      T * a + T * (4 * s + 113) + n * (4 * (s * s) + 226 * s + 3192) := by
    rw [← hna]; ring
  have e2 : (n : ℝ) * (4 * (s * s) + 226 * s + 3192) ≤ n * (915 * T) :=
    mul_le_mul_of_nonneg_left (by rw [hss]; linarith) hnr.le
  have e3 : T ^ 2 / (2 * (((n + 1 : ℕ) : ℝ) - 1)) = T * a / 2 := by
    have hn1 : ((n + 1 : ℕ) : ℝ) - 1 = n := by push_cast; ring
    rw [hn1, hadef]; ring
  have e4 : (1000 : ℝ) * ((n + 1 : ℕ) : ℝ) * T = 1000 * (n * T) + 1000 * T := by push_cast; ring
  have hnT : 0 ≤ (n : ℝ) * T := by positivity
  have hTs : 0 ≤ T * s := by positivity
  rw [e3, e4]
  have : (mh (n+1) p : ℝ) ≤ (bigA p N k n).card := by exact_mod_cast hle
  linarith

/-- The same bound with an explicit `C_h T^{3/2}` error term (`T √T = T^{3/2}`). -/
theorem mh_upper_three_halves (h : ℕ) (hh : 2 ≤ h) (p : ℕ) (hp : 81 ≤ p) :
    (mh h p : ℝ) ≤ (Real.logb 3 p)^2 / (2 * ((h : ℝ) - 1))
      + (500 * h + 2) * (Real.logb 3 p * Real.sqrt (Real.logb 3 p)) := by
  have H := mh_upper h hh p hp
  have hl : 4 ≤ Nat.log 3 p := Nat.le_log_of_pow_le (by decide) (show 3 ^ 4 ≤ p by omega)
  have hlog : (Nat.log 3 p : ℝ) ≤ Real.logb 3 p := by
    simpa only [Nat.cast_ofNat] using Real.natLog_le_logb p 3
  have hT : 4 ≤ Real.logb 3 p := le_trans (by exact_mod_cast hl) hlog
  have hs : 2 ≤ Real.sqrt (Real.logb 3 p) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hh' : (0 : ℝ) ≤ h := by positivity
  have : 1000 * (h : ℝ) * Real.logb 3 p ≤ 500 * h * (Real.logb 3 p * Real.sqrt (Real.logb 3 p)) := by
    have h1 : 2 * Real.logb 3 p ≤ Real.logb 3 p * Real.sqrt (Real.logb 3 p) := by nlinarith
    nlinarith
  linarith

/-- The case h = 3: Li's constant 1/2 for pair sums becomes 1/4 for triple sums. -/
theorem m3_upper (p : ℕ) (hp : 81 ≤ p) :
    (mh 3 p : ℝ) ≤ (Real.logb 3 p)^2 / 4
      + 2 * Real.logb 3 p * Real.sqrt (Real.logb 3 p) + 3000 * Real.logb 3 p := by
  have H := mh_upper 3 (by norm_num) p hp
  norm_num at H
  linarith

/-- The requested form: one function `C` of `h` with an explicit `C_h T^{3/2}` term. -/
theorem exists_mh_upper :
    ∃ C : ℕ → ℝ, ∀ h ≥ 2, ∀ p : ℕ, p.Prime → 81 ≤ p →
      (mh h p : ℝ) ≤ (Real.logb 3 p)^2 / (2 * ((h : ℝ) - 1))
        + C h * (Real.logb 3 p * Real.sqrt (Real.logb 3 p)) :=
  ⟨fun h => 500 * h + 2, fun h hh p _ hp => mh_upper_three_halves h hh p hp⟩

end HFold
