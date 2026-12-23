module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-! Amplifying a fractional vertex cover by averaging over sums.
All averages are unnormalized, with no division or measure theory. -/

namespace Green27.PairWeights.Color
open Finset
open scoped Pointwise Classical

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {B P : Finset G} {d k : ℕ} {z : G}

/-- An undirected edge with an allowable signed error at one orientation. -/
def Edge (P : Finset G) (z a b : G) : Prop :=
  z - (a-b) ∈ P ∨ z - (b-a) ∈ P

omit [DecidableEq G] in
theorem Edge.flip {z a b : G} (h : Edge P z a b) : Edge P z b a := h.symm

/-- Every set hitting all the edges of this displacement has at least d members. -/
def Supply (B P : Finset G) (d : ℕ) (z : G) : Prop :=
  ∀ S : Finset G, (∀ a ∈ B, ∀ b ∈ B, Edge P z a b → a ∈ S ∨ b ∈ S) → d ≤ S.card

omit [DecidableEq G] in
theorem Supply.mono {Q : Finset G} {z : G} (h : Supply B P d z)
    (hs : P ⊆ Q) : Supply B Q d z :=
  fun S ht => h S (fun _ ha _ hb he => ht _ ha _ hb (Or.imp (fun h => hs h) (fun h => hs h) he))

/-- Summing over independent letter choices, with multiplicity. -/
def mass (B : Finset G) (f : G → ℕ) : ℕ → G → ℕ
  | 0, u => f u
  | k+1, u => ∑ a ∈ B, mass B f k (u+a)

private lemma append {u a : G} (ha : a ∈ B) (hu : u ∈ k • B) :
    a + u ∈ (k+1) • B := by
  rw [succ_nsmul,add_comm a u]
  exact add_mem_add hu ha

lemma mass_add {u : G} {f g h : G → ℕ}
    (he : ∀ v ∈ k • B, f (u+v) = g (u+v) + h (u+v)) :
    mass B f k u = mass B g k u + mass B h k u := by
  induction k generalizing u with
  | zero => simpa [mass] using he 0 (by simp)
  | succ k ih =>
    simp only [mass,← sum_add_distrib]
    refine sum_congr rfl fun a ha => ih ?_
    intro v hv
    simpa only [add_assoc] using he _ (append ha hv)

lemma mass_upper {u : G} {f : G → ℕ} {n : ℕ}
    (he : ∀ v ∈ k • B, f (u+v) ≤ n) : mass B f k u ≤ B.card ^ k * n := by
  induction k generalizing u with
  | zero => simpa [mass] using he 0 (by simp)
  | succ k ih =>
    rw [mass]
    calc
      _ ≤ ∑ _a ∈ B, B.card ^ k * n := by
        refine sum_le_sum fun a ha => ih ?_
        intro v hv
        simpa only [add_assoc] using he _ (append ha hv)
      _ = _ := by rw [pow_succ',mul_assoc]; simp

private lemma mass_pair {u v : G} {f : G → ℕ}
    (he : ∀ t ∈ k • B, 1 ≤ f (u+t) + f (v+t)) :
    B.card ^ k ≤ mass B f k u + mass B f k v := by
  induction k generalizing u v with
  | zero => simpa [mass] using he 0 (by simp)
  | succ k ih =>
    rw [mass,mass,← sum_add_distrib]
    calc
      _ = ∑ _a ∈ B, B.card ^ k := by rw [pow_succ']; simp
      _ ≤ _ := by
        refine sum_le_sum fun a ha => ih ?_
        intro t ht
        simpa only [add_assoc] using he _ (append ha ht)

/-- At each averaging step the vertices paying at least half the full
cost cover every edge. Only the others can retain a deficit. -/
theorem amplify (sup : Supply B P d z) {f : G → ℕ} {u : G}
    (h : ∀ r, r+1 = k → ∀ t ∈ r • B, ∀ a ∈ B, ∀ b ∈ B, Edge P z a b →
      1 ≤ f (u+t+a) + f (u+t+b)) :
    B.card ^ k ≤ 2 * mass B f k u + (B.card-d)^k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    let g (a : G) := mass B f k (u+a)
    let T := B.filter fun a => B.card^k ≤ 2*g a
    have hT : d ≤ T.card := by
      apply sup
      intro a ha b hb edge
      have p : B.card^k ≤ g a + g b := by
        apply mass_pair
        intro t ht
        rw [add_right_comm u a t,add_right_comm u b t]
        exact h k rfl t ht a ha b hb edge
      by_cases big : B.card^k ≤ 2*g a
      · exact .inl (mem_filter.mpr ⟨ha,big⟩)
      · exact .inr (mem_filter.mpr ⟨hb,by omega⟩)
    have hsmall : (B \ T).card ≤ B.card - d := by
      rw [card_sdiff_of_subset (show T ⊆ B from filter_subset _ _)]
      omega
    have each (a) (ha : a ∈ B) :
        B.card^k ≤ 2*g a + (if a ∈ B \ T then (B.card-d)^k else 0) := by
      by_cases ht : a ∈ T
      · exact Nat.le_add_right_of_le (mem_filter.mp ht).2
      simp only [mem_sdiff.mpr ⟨ha,ht⟩,ite_true]
      apply ih
      intro r hr t hrt b hb c hc e
      rw [add_assoc u a t]
      exact h (r+1) (by omega) _ (append ha hrt) b hb c hc e
    have hh := sum_le_sum each
    rw [sum_add_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr sdiff_subset,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
    rw [mass,pow_succ',pow_succ' (B.card-d)]
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsmall) _)

private lemma bernoulli (m d k : ℕ) (h : d ≤ m) :
    (m+k*d)*(m-d)^k ≤ m*m^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, pow_succ',pow_succ' m k,← mul_assoc]
    have step : (m+k*d+d)*(m-d) ≤ m*(m+k*d) := by
      have eq : m-d+d = m := Nat.sub_add_cancel h
      calc
        _ ≤ (m+k*d)*(m-d+d) := by
          rw [add_mul, mul_add]
          exact Nat.add_le_add_left ((Nat.mul_le_mul_left d
            ((Nat.sub_le m d).trans (Nat.le_add_right m (k*d)))).trans_eq (mul_comm _ _)) _
        _ = _ := by rw [eq,mul_comm]
    calc
      _ ≤ m*(m+k*d)*(m-d)^k := Nat.mul_le_mul_right _ step
      _ = m*((m+k*d)*(m-d)^k) := mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left m ih

/-- If k times the cover number is at least the size of the alphabet,
a fractional cover inequality on each translate costs at least 1/4. -/
theorem quarter (sup : Supply B P d z) (hb : 0 ∈ B) (hk : B.card ≤ k*d)
    {f : G → ℕ} (h : ∀ r, r+1 = k → ∀ t ∈ r • B, ∀ a ∈ B, ∀ b ∈ B, Edge P z a b →
      1 ≤ f (t+a) + f (t+b)) : B.card^k ≤ 4 * mass B f k 0 := by
  have hd : d ≤ B.card := sup B fun _ ha _ _ _ => .inl ha
  have half : 2*(B.card-d)^k ≤ B.card^k := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show B.Nonempty from ⟨0,hb⟩))
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : B.card*2 ≤ B.card+k*d)).trans
      (bernoulli _ _ _ hd)
  have hh := amplify (k:=k) (u:=0) (f:=f) sup (by simpa only [zero_add] using h)
  omega

end Green27.PairWeights.Color
