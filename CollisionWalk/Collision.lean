import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! A finite set of states and local scored rewrite rules. No algebraic
structure is required on requests or states. The stationary law is common
to the requests in one word. -/
open Finset
namespace Green27.Walk
noncomputable section

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  positive (x : Ω) : 0 < p x
  total : (∑ x : Ω, p x) = 1

variable {Ω D : Type*} [Fintype Ω]

/-- A rule relates the state before the move, the state afterwards, and
the real reward. Different moves may have the same pair of endpoints. -/
abbrev Rule (Ω : Type*) := Ω → Ω → ℝ → Prop

/-- One-step Bellman inequality with an attainable choice at each state.
It suffices to check this locally, for each arbitrary continuation value. -/
def Pays (π : Law Ω) (R : Rule Ω) (b : ℝ) : Prop :=
  ∀ v : Ω → ℝ, ∃ w : Ω → ℝ, (∀ x, ∃ y r, R x y r ∧ w x = r + v y) ∧
    b + ∑ x, π.p x * v x ≤ ∑ x, π.p x * w x

/-- A joint law on labelled edges with both marginals π gives the local
inequality. The two laws may be coupled in a completely asymmetric way. -/
theorem pays_of_transport {ι : Type*} [Fintype ι] (π : Law Ω) (R : Rule Ω)
    (b : ℝ) (p : ι → ℝ) (s t : ι → Ω) (g : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∀ f : Ω → ℝ, ∑ i, p i * f (s i) = ∑ x, π.p x * f x)
    (ht : ∀ f : Ω → ℝ, ∑ i, p i * f (t i) = ∑ x, π.p x * f x)
    (ok : ∀ i, 0 < p i → R (s i) (t i) (g i)) (hb : b ≤ ∑ i, p i * g i) :
    Pays π R b := by
  classical
  intro v
  let F (x : Ω) := univ.filter fun i => s i = x ∧ 0 < p i
  have hn (x : Ω) : (F x).Nonempty := by
    by_contra h
    have z : ∑ i, p i * (if s i = x then (1:ℝ) else 0) = 0 := by
      apply sum_eq_zero
      intro i hi
      split
      next e =>
        have : p i = 0 := le_antisymm (le_of_not_gt fun hi' =>
          h ⟨i,mem_filter.mpr ⟨hi,e,hi'⟩⟩) (hp i)
        simp [this]
      next => simp
    rw [hs (fun y => if y = x then 1 else 0)] at z
    simp at z
    exact (π.positive x).ne' z
  choose f hf hmax using fun x => (F x).exists_max_image (fun i => g i + v (t i)) (hn x)
  let w (x : Ω) := g (f x) + v (t (f x))
  refine ⟨w,?_,?_⟩
  · intro x
    obtain ⟨e,h⟩ := (mem_filter.mp (hf x)).2
    refine ⟨t (f x), g (f x), ?_, rfl⟩
    have edge := ok (f x) h
    rw [e] at edge
    exact edge
  · rw [← hs w, ← ht v]
    apply (add_le_add hb le_rfl).trans
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← mul_add]
    rcases (hp i).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hmax (s i) i (mem_filter.mpr ⟨hi,rfl,h⟩)) h.le

/-- The score adds along a word. Keeping witnesses in Prop permits
elimination into arbitrary path invariants without allocating a path space. -/
inductive Route (R : D → Rule Ω) : List D → Ω → Ω → ℝ → Prop
  | nil (x) : Route R [] x x 0
  | cons {d ds x y z r b} : R d x y r → Route R ds y z b → Route R (d::ds) x z (r + b)

omit [Fintype Ω] in
lemma Route.mono {R T : D → Rule Ω} (h : ∀ d x y r, R d x y r → T d x y r)
    {ds x y b} (p : Route R ds x y b) : Route T ds x y b := by
  induction p with
  | nil x => exact .nil x
  | cons e _ ih => exact .cons (h _ _ _ _ e) ih

/-- Collision Walk Theorem. The two endpoint scores need only be paid
once, regardless of the number of requests. Negative scores charge for
errors, rare failures or descriptions of endpoints. -/
theorem collisionWalk (π : Law Ω) (R : D → Rule Ω) (q : D → ℝ)
    (ds : List D) (localPay : ∀ d ∈ ds, Pays π (R d) (q d)) (l u : Ω → ℝ) :
    ∃ x y b, Route R ds x y b ∧
      (∑ i, π.p i * l i) + (ds.map q).sum + (∑ i, π.p i * u i) ≤ l x + b + u y := by
  have aux : ∃ w : Ω → ℝ, (∀ x, ∃ y b, Route R ds x y b ∧ w x = b + u y) ∧
      (ds.map q).sum + ∑ i, π.p i * u i ≤ ∑ i, π.p i * w i := by
    induction ds with
    | nil =>
      exact ⟨u,fun x => ⟨x,0,.nil x,(zero_add _).symm⟩,by simp⟩
    | cons d ds ih =>
      obtain ⟨hd,hds⟩ := List.forall_mem_cons.mp localPay
      obtain ⟨v,hv,he⟩ := ih hds
      obtain ⟨w,hw,h⟩ := hd v
      refine ⟨w,?_,?_⟩
      · intro x
        obtain ⟨y,r,e,hr⟩ := hw x
        obtain ⟨z,b,p,hb⟩ := hv y
        exact ⟨z,r+b,.cons e p,by rw [hr,hb,add_assoc]⟩
      · rw [List.map_cons,List.sum_cons,add_assoc]
        exact (add_le_add le_rfl he).trans h
  obtain ⟨w,hw,he⟩ := aux
  have hn : (univ : Finset Ω).Nonempty := by
    apply card_pos.mp
    by_contra! hc
    rw [Nat.le_zero, card_eq_zero] at hc
    have hunit : (∑ x ∈ (∅ : Finset Ω), π.p x) = 1 := hc ▸ π.total
    simpa using hunit
  obtain ⟨x,_,hx⟩ := univ.exists_max_image (fun i => l i + w i) hn
  obtain ⟨y,b,p,hb⟩ := hw x
  refine ⟨x,y,b,p,?_⟩
  rw [add_assoc,add_assoc (l x),← hb]
  apply (add_le_add le_rfl he).trans
  rw [← sum_add_distrib]
  calc
    _ ≤ ∑ i, π.p i * (l x + w x) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hx i hi) (π.positive i).le
    _ = _ := by rw [← sum_mul,π.total,one_mul]

end
end Green27.Walk
