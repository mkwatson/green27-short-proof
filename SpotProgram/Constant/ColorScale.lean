module

public import SpotProgram.Constant.ColorSplit

@[expose] public section

/-!
# Numerical parameters for the two applications of the path count

Use the same endpoint budget for shifts admitting many edges
and for the residual rows.
-/

namespace Green27.Constant.Color
open Finset Tableaux
open scoped Pointwise Classical

def slots (t q : ℕ) := 28*t/q + 1
def demand (m t q : ℕ) := 2*(m/slots t q + 1)
def cap (K t q : ℕ) := q*K^2/t + 1

variable {m K t q j : ℕ}

theorem slots_pos (t q : ℕ) : 0 < slots t q := Nat.succ_pos _
theorem demand_pos (m t q : ℕ) : 0 < demand m t q := Nat.mul_pos (by decide) (Nat.succ_pos _)
theorem cap_pos (K t q : ℕ) : 0 < cap K t q := Nat.succ_pos _

theorem slots_le (hq : 128 ≤ q) (ht : 0 < t) : slots t q ≤ t := by
  have hh := (Nat.mul_le_mul_right (28*t/q) hq).trans (Nat.mul_div_le (28*t) q)
  unfold slots
  omega

theorem slots_ge (ht : q ≤ t) (hq : 0 < q) : 8 ≤ slots t q := by
  have hh : 28 ≤ 28*t/q := (Nat.le_div_iff_mul_le hq).mpr (Nat.mul_le_mul_left _ ht)
  unfold slots
  omega

theorem demand_slots (ht : t ≤ m) (ht' : 0 < t) (hq : 128 ≤ q) :
    2*m ≤ slots t q*demand m t q ∧ slots t q*demand m t q ≤ 4*m := by
  have h1 := Nat.mul_div_le m (slots t q)
  have h2 : m < slots t q*(m/slots t q + 1) := Nat.lt_mul_div_succ m (slots_pos t q)
  have h3 := (slots_le hq ht').trans ht
  have h4 : slots t q*demand m t q = 2*(slots t q*(m/slots t q + 1)) := by
    unfold demand
    ring
  rw [Nat.mul_succ] at h2 h4
  omega

theorem demand_le (ht : t ≤ m) (ht' : 0 < t) (hq : 128 ≤ q) :
    2*(demand m t q*t) ≤ q*m := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  calc
    _ = (8*t)*demand m t q := by ring
    _ ≤ (28*t)*demand m t q := Nat.mul_le_mul_right _ (by omega)
    _ ≤ q*slots t q*demand m t q := Nat.mul_le_mul_right _
      (Nat.lt_mul_div_succ (28*t) (by omega : 0 < q)).le
    _ = q*(slots t q*demand m t q) := by ring
    _ ≤ q*(4*m) := Nat.mul_le_mul_left _ (demand_slots ht ht' hq).2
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

def rowDemand (m t q : ℕ) := m/slots t q + 1

omit [DecidableEq L] in
theorem vertices (hinj : Function.Injective x) (ht : t ≤ I.card)
    (hq : 128 ≤ q) (hqt : q ≤ t) :
    rowDemand (points x).card t q ≤ (points x).card ∧
    (points x).card ≤ slots t q*rowDemand (points x).card t q := by
  have h1 := Nat.mul_div_le (points x).card (slots t q)
  have h2 := (Nat.mul_le_mul_right _ (slots_ge hqt (by omega : 0 < q))).trans h1
  have h4 : I.card ≤ (points x).card := by
    apply card_le_card_of_injOn x (fun i _ => mem_points x i) hinj.injOn
  exact ⟨by unfold rowDemand; omega, (Nat.lt_mul_div_succ _ (slots_pos _ _)).le⟩

theorem remainder_supply [Nonempty L] (hinj : Function.Injective x) (h : TableBounds I x T P)
    (he : -P = P) (hz : 0 ∈ P) (ht : t ≤ I.card) (hn : I.card ≤ K^2)
    (hq : 128 ≤ 2^j) (hqt : 2^j ≤ t) (hM : 10*Fintype.card L ≤ 11*I.card)
    (hk : t ≤ K) (hr : R ⊆ I) (hl : ∀ i ∈ R,
    Usable I T i (cap K t (2^j))) :
    Covers (points x) (signed (R.image x)) (2 • P) (rowDemand (points x).card t (2^j))
      (2*(7*cap K t (2^j))) := by
  have ht' : 0 < t := by omega
  have hcap : 64 ≤ cap K t (2^j) := by
    apply Nat.le_of_mul_le_mul_left _ ht'
    apply le_trans _ (cap_large ht')
    rw [mul_comm]
    exact Nat.mul_le_mul (by omega) (hk.trans (Nat.le_self_pow (by decide) _))
  have hk8 : 8*K ≤ cap K t (2^j) := by
    apply Nat.le_of_mul_le_mul_left _ ht'
    apply le_trans _ (cap_large ht')
    rw [mul_left_comm,sq]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ hk)
  have hs : 64*I.card ≤ cap K t (2^j)^2 := by
    refine (Nat.mul_le_mul_left 64 hn).trans ?_
    rw [show 64*K^2 = (8*K)^2 by ring]
    exact Nat.pow_le_pow_left hk8 _
  refine supply_rows h he hz hinj hr hM (by omega)
    hs hl ?_ hcap
  let q := 2^j
  let z := (points x).card / slots t q
  have h1 : slots t q*z ≤ (points x).card := Nat.mul_div_le _ _
  have h5 := Nat.mul_le_mul_right z
    (Nat.lt_mul_div_succ (28*t) (show 0 < q by unfold q; omega)).le
  change 28*t*z ≤ q*slots t q*z at h5
  rw [mul_assoc q,mul_assoc 28] at h5
  have hB : 10*(slots t q*z) ≤ 11*K^2 + 10 := by have := points_card x; omega
  have h6 := Nat.mul_le_mul_left q hB
  rw [mul_left_comm q 10, mul_add q, mul_left_comm q 11, mul_comm q 10] at h6
  have h7 : q*K^2 ≤ t*cap K t q := cap_large ht'
  have h8 : 1024*t ≤ t*cap K t q := by
    rw [mul_comm 1024]
    exact Nat.mul_le_mul_left _ (by unfold q; omega)
  apply Nat.le_of_mul_le_mul_left _ ht'
  change t*(24*(z+1)) ≤ t*cap K t q
  rw [mul_left_comm t 24,Nat.mul_succ]
  have : q ≤ t := hqt
  omega

end Green27.Constant.Color
