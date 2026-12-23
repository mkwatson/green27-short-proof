import Staircase.PartitionStaircase
import Staircase.RichCore

/-! A common set for many arities and any positive caps. -/
open Finset Real
open scoped Pointwise
namespace Green27.Coincidence
variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A C : Finset G} {d H R h k : ℕ}

/-- The first quota holds on every total. The second holds on any total
having at least one expression with a repeated letter. -/
structure Profile (d H R : ℕ) (A : Finset G) : Prop where
  size : H ≤ A.card
  all : ∀ h, 2 ≤ h → h ≤ H → ∀ t ∈ h • A, blocks d h ≤ (strict A h t).card
  duplicate : ∀ m, m+2 ≤ H → ∀ x ∈ A, ∀ t ∈ m • A, R ≤ (strict A (m+2) (t+(x+x))).card

def budget (d H R : ℕ) := 2*(range (H+1)).sup (blocks d) + 2*R + 2*H + 1

private theorem one_in (hz : 0 ∈ C) (hd : 0 < d) : C ⊆ d • C := by
  simpa only [one_nsmul] using nsmul_subset_nsmul_right hz (show 1 ≤ d from hd)

theorem profile_of_rich (hd : 0 < d) (odd : Doubles G) (zero : 0 ∈ C)
    (rich : Rich C (budget d H R)) : Profile d H R (d • C) := by
  have low : budget d H R ≤ C.card :=
    (rich _ zero).trans (card_le_card (filter_subset _ _))
  refine ⟨(show H ≤ budget d H R by unfold budget; omega).trans
    (low.trans (card_le_card (one_in zero hd))),?_,?_⟩
  · intro h hh hi t ht
    have lim : blocks d h ≤ (range (H+1)).sup (blocks d) := le_sup (f := blocks d) (mem_range.mpr (Nat.lt_succ_of_le hi))
    exact partition_staircase odd rich hd hh le_rfl (by unfold budget; omega) ht
  intro m hm x hx t ht
  exact rich_pair_count odd (rich.sumset hd) (by unfold budget; omega) ht
    (rich.sumset hd x hx)

/-- One logarithmic core works simultaneously. No dependence on any cap. -/
theorem common_upper (d H R : ℕ) (hd : 0 < d) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → 2*budget d H R+3 ≤ (Nat.card G).minFac →
      ∃ A : Finset G, Profile d H R A ∧ (A.card:ℝ) ≤ K * (log (Nat.card G).minFac)^d := by
  obtain ⟨K,hK,core⟩ := rich_core (budget d H R)
  refine ⟨K^d,by positivity,?_⟩
  intro G _ _ _ ng hp
  obtain ⟨C,h0,r,_,size⟩ := core G ng hp
  refine ⟨d • C,profile_of_rich hd (doubles_of_least (by omega)) h0 r,?_⟩
  calc
    _ ≤ (C.card:ℝ)^d := by exact_mod_cast (card_nsmul_le (s := C) (n := d))
    _ ≤ (K * log (Nat.card G).minFac)^d := pow_le_pow_left₀ (by positivity) size _
    _ = _ := mul_pow _ _ _


lemma sum_mem_letters {s : Multiset G} (sub : ∀ x ∈ s, x ∈ A) :
    s.sum ∈ s.card • A := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.card_cons,succ_nsmul,Multiset.sum_cons,add_comm x s.sum]
    exact add_mem_add (ih (fun y hy => sub y (by simp [hy]))) (sub x (by simp))

end Green27.Coincidence
