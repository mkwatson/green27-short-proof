module

public import SpotProgram.PairWeights.ColorSplit

@[expose] public section

/-!
# Numerical parameters for the two applications of the saving estimate

Use the same endpoint budget for shifts admitting many edges
and for the residual rows.
-/

namespace Green27.PairWeights.Color
open Finset Tableaux
open scoped Pointwise Classical

def slots (t q : ℕ) := 64*t/q + 1
def demand (m t q : ℕ) := 4*(m/slots t q + 1)
def cap (K t q : ℕ) := q*K^2/t + 1

variable {m K t q j : ℕ}

theorem slots_pos (t q : ℕ) : 0 < slots t q := Nat.succ_pos _
theorem demand_pos (m t q : ℕ) : 0 < demand m t q := Nat.mul_pos (by decide) (Nat.succ_pos _)
theorem cap_pos (K t q : ℕ) : 0 < cap K t q := Nat.succ_pos _

theorem slots_le (hq : 128 ≤ q) (ht : 0 < t) : slots t q ≤ t := by
  have hh := (Nat.mul_le_mul_right (64*t/q) hq).trans (Nat.mul_div_le (64*t) q)
  unfold slots
  omega

theorem slots_ge (ht : q ≤ t) (hq : 0 < q) : 64 ≤ slots t q := by
  have hh : 64 ≤ 64*t/q := (Nat.le_div_iff_mul_le hq).mpr (Nat.mul_le_mul_left _ ht)
  unfold slots
  omega

theorem demand_slots (ht : t ≤ m) (ht' : 0 < t) (hq : 128 ≤ q) :
    4*m ≤ slots t q*demand m t q ∧ slots t q*demand m t q ≤ 8*m := by
  have h1 := Nat.mul_div_le m (slots t q)
  have h2 : m < slots t q*(m/slots t q + 1) := Nat.lt_mul_div_succ m (slots_pos t q)
  have h3 := (slots_le hq ht').trans ht
  have h4 : slots t q*demand m t q = 4*(slots t q*(m/slots t q + 1)) := by
    unfold demand
    ring
  rw [Nat.mul_succ] at h2 h4
  omega

theorem demand_le (ht : t ≤ m) (ht' : 0 < t) (hq : 128 ≤ q) :
    8*(demand m t q*t) ≤ q*m := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 8)
  calc
    _ = (64*t)*demand m t q := by ring
    _ ≤ q*slots t q*demand m t q := Nat.mul_le_mul_right _
      (Nat.lt_mul_div_succ (64*t) (by omega : 0 < q)).le
    _ = q*(slots t q*demand m t q) := by ring
    _ ≤ q*(8*m) := Nat.mul_le_mul_left _ (demand_slots ht ht' hq).2
    _ = _ := by ring

theorem cap_large (ht : 0 < t) : q*K^2 ≤ t*cap K t q := (Nat.lt_mul_div_succ _ ht).le

theorem cap_sq (ht : 0 < t) (hk : t ≤ K) (hq : 128 ≤ q) : K^2 ≤ (cap K t q)^2 := by
  apply Nat.pow_le_pow_left _ 2
  apply Nat.le_of_mul_le_mul_left _ ht
  calc
    t*K ≤ K*K := Nat.mul_le_mul_right _ hk
    _ = K^2 := (sq _).symm
    _ ≤ q*K^2 := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := cap_large ht

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {L : Type*}
  [DecidableEq L] [Fintype L] {x : L → G} {P : Finset G} {I R : Finset L} {T : Table L}

omit [DecidableEq L] in
theorem vertices (hinj : Function.Injective x) (ht : t ≤ I.card)
    (hq : 128 ≤ q) (hqt : q ≤ t) (hM : Fintype.card L ≤ 3*I.card) :
    demand I.card t q ≤ (points x).card ∧
    (points x).card ≤ slots t q*demand I.card t q := by
  have h1 := demand_slots ht (by omega) hq
  have h2 := (Nat.mul_le_mul_right _ (slots_ge hqt (by omega : 0 < q))).trans h1.2
  have h3 := points_card x
  have h4 : I.card ≤ (points x).card := by
    apply card_le_card_of_injOn x (fun i _ => mem_points x i) hinj.injOn
  omega

theorem remainder_supply [Nonempty L] (hinj : Function.Injective x) (h : TableBounds I x T P)
    (he : -P = P) (hz : 0 ∈ P) (ht : t ≤ I.card) (hn : I.card ≤ K^2)
    (hq : 128 ≤ 2^j) (hqt : 2^j ≤ t) (hM : Fintype.card L ≤ 3*I.card)
    (hk : t ≤ K) (hr : R ⊆ I) (hl : ∀ i ∈ R,
    Usable I T i (cap K t (2^j))) :
    Offers (points x) (signed (R.image x)) (2 • P) (demand I.card t (2^j))
      (2*(1024*cap K t (2^j))) := by
  have ht' : 0 < t := by omega
  refine supply_rows h he hz hinj hr hM (by omega) (vertices hinj ht hq hqt hM).1
    (hn.trans (cap_sq ht' hk hq)) hl ?_
  have h1 := (demand_le ht ht' hq).trans ((Nat.mul_le_mul_left _ hn).trans (cap_large ht'))
  apply Nat.le_of_mul_le_mul_right _ ht'
  rw [mul_comm (cap K t (2^j))]
  omega


end Green27.PairWeights.Color
