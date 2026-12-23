import Staircase.ManyLower
import Staircase.GroupStaircase

/-! Unrestricted unordered representations, with repeated inputs and outputs
allowed. All quantifiers over groups are uniform in their least prime. -/
open Finset Filter Real
open scoped Pointwise
namespace Green27.Coincidence
noncomputable section
variable {h k : ℕ}

/-- The arity-three quota of sixteen, stated directly for all sets and with the
simultaneous strict construction as its upper witness. -/
theorem triple_sixteen :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 3 →
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P = (Nat.card G).minFac →
      (∀ A : Finset G, A.Nonempty → Uniform A 3 16 → (log P)^(3-ε) ≤ A.card) ∧
      ∃ A : Finset G, A.Nonempty ∧ Uniform A 3 16 ∧ Profile 3 3 0 A ∧
        (A.card:ℝ) ≤ K*(log P)^3 := by
  obtain ⟨K,hK,build⟩ := common_upper 3 3 0 (by decide)
  refine ⟨K,hK,?_⟩
  intro ε he h3
  filter_upwards [M4.Trail.ManyFold.triple_lower he h3,
    eventually_ge_atTop (2*budget 3 3 0+3)] with P lo hp G _ _ _ ng eq
  obtain ⟨A,p,sz⟩ := build G ng (hp.trans_eq eq)
  have ne := card_pos.mp ((by decide : 0 < 3).trans_le p.size)
  exact ⟨lo G eq,A,ne,p.uniform (by decide) le_rfl (by decide),p,by rwa [eq]⟩

private lemma reaches (hh : 2 ≤ h) (k : ℕ) : ∃ d : ℕ, 0 < d ∧ k ≤ blocks d h := by
  let d := ThreeReps.height k
  have dp : 0 < d := (ThreeReps.height_spec k).1
  have inc : Monotone (blocks d) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [blocks]
    apply Nat.le_mul_of_pos_left
    apply Nat.choose_pos
    rw [Nat.mul_succ]
    omega
  exact ⟨d,dp,(height_quota k).trans (inc hh)⟩

/-- Zero in the constant case. When h < 2 and k > 1 the minimum does not
exist, and the law below uses the empty-set branch. -/
def exponent (h k : ℕ) : ℕ :=
  if ok : 2 ≤ h ∧ 2 ≤ k then Nat.find (reaches ok.1 k) else 0

theorem exponent_spec (hh : 2 ≤ h) (hk : 2 ≤ k) :
    IsLeast {d : ℕ | 0 < d ∧ k ≤ blocks d h} (exponent h k) := by
  rw [exponent,dite_eq_left (And.intro hh hk)]
  exact ⟨Nat.find_spec (reaches hh k),fun _ hd => Nat.find_min' (reaches hh k) hd⟩

theorem triple_degree : exponent 3 16 = 3 := by
  have sp := exponent_spec (by decide : 2 ≤ 3) (by decide : 2 ≤ 16)
  have c := sp.1.2
  have u : exponent 3 16 ≤ 3 := sp.2 (show 0 < 3 ∧ 16 ≤ blocks 3 3 by decide)
  have p := sp.1.1
  rcases (show exponent 3 16 = 1 ∨ exponent 3 16 = 2 ∨ exponent 3 16 = 3 by omega)
    with e|e|e
  · rw [e] at c
    exact ((by decide : ¬ 16 ≤ blocks 1 3) c).elim
  · rw [e] at c
    exact ((by decide : ¬ 16 ≤ blocks 2 3) c).elim
  exact e

def quotaSizes (G : Type) [AddCommGroup G] [DecidableEq G] (h k : ℕ) : Set ℕ :=
  {n | ∃ A : Finset G, A.Nonempty ∧ Uniform A h k ∧ A.card = n}

theorem many_lower (hh : 2 ≤ h) (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε)
    (he' : ε < (exponent h k:ℝ)) :
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P = (Nat.card G).minFac → ∀ A : Finset G, A.Nonempty → Uniform A h k →
        (log P)^((exponent h k:ℝ)-ε) ≤ A.card := by
  have sp := exponent_spec hh hk
  have prev (d : ℕ) (hd : 0 < d) (lt : d < exponent h k) : blocks d h < k :=
    lt_of_not_ge fun le => lt.not_ge (sp.2 (show 0 < d ∧ k ≤ blocks d h from ⟨hd,le⟩))
  exact M4.Trail.ManyFold.lower_of_sparse hh hk (Nat.cast_pos.mpr sp.1.1)
    (fun _ _ => M4.Trail.ManyFold.sparse hh hk sp.1.1 prev) he he'

private theorem singleton_min (hk : k ≤ 1) (G : Type) [AddCommGroup G] [DecidableEq G] :
    IsLeast (quotaSizes G h k) 1 := by
  refine ⟨⟨{0},singleton_nonempty _,?_,card_singleton _⟩,?_⟩
  · intro t ht
    have zero : t = 0 := by simpa using ht
    let s := Multiset.replicate h (0 : G)
    refine ⟨{s}, by simpa using hk, ?_⟩
    intro v hv
    rw [mem_singleton.mp hv]
    exact ⟨by simp [s], fun _ hx => mem_singleton.mpr (Multiset.eq_of_mem_replicate hx),
      by simp [s, zero]⟩
  rintro n ⟨A,ha,_,rfl⟩
  exact card_pos.mpr ha

private theorem impossible_small (hh : h ≤ 1) (hk : 2 ≤ k)
    (G : Type) [AddCommGroup G] [DecidableEq G] :
    quotaSizes G h k = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨A,⟨a,ha⟩,q,rfl⟩
  let s := Multiset.replicate h a
  have hs : s.sum ∈ h • A := by
    have sub : ∀ x ∈ s, x ∈ A := fun _ hx => (Multiset.eq_of_mem_replicate hx).symm ▸ ha
    simpa only [s,Multiset.card_replicate] using sum_mem_letters sub
  obtain ⟨W,cw,good⟩ := q _ hs
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (hk.trans cw)
  have cu := (good u hu).1
  have cv := (good v hv).1
  have eq := (good u hu).2.2.trans (good v hv).2.2.symm
  rcases (show h = 0 ∨ h = 1 by omega) with rfl|rfl
  · exact ne ((Multiset.card_eq_zero.mp cu).trans (Multiset.card_eq_zero.mp cv).symm)
  obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp cu
  obtain ⟨y,rfl⟩ := Multiset.card_eq_one.mp cv
  exact ne (by simpa using eq)

/-- Full law, including trivial quotas and arities. In the growing case
the least integer is attained, and the upper constant is independent of ε.
The factorial comparison specifies the exponent without a recurrence. -/
theorem coincidence_law (h k : ℕ) :
    if k ≤ 1 then
      exponent h k = 0 ∧ ∀ (G : Type) [AddCommGroup G] [DecidableEq G],
        IsLeast (quotaSizes G h k) 1
    else if h ≤ 1 then
      ∀ (G : Type) [AddCommGroup G] [DecidableEq G], quotaSizes G h k = ∅
    else
      IsLeast {d : ℕ | 0 < d ∧ k * d.factorial^h * h.factorial ≤ (d*h).factorial}
        (exponent h k) ∧
      ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < (exponent h k:ℝ) →
        ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
          1 < Nat.card G → P = (Nat.card G).minFac →
          (quotaSizes G h k).Nonempty ∧
          (log P)^((exponent h k:ℝ)-ε) ≤ ((sInf (quotaSizes G h k) : ℕ) : ℝ) ∧
          ((sInf (quotaSizes G h k) : ℕ) : ℝ) ≤ K * (log P)^exponent h k := by
  split
  next small =>
    have bad : ¬ (2 ≤ h ∧ 2 ≤ k) := by omega
    exact ⟨by simp [exponent,bad],singleton_min small⟩
  next big =>
    have hk : 2 ≤ k := by omega
    split
    next small => exact impossible_small small hk
    next high =>
      have hh : 2 ≤ h := by omega
      have sp := exponent_spec hh hk
      constructor
      · refine ⟨⟨sp.1.1,?_⟩,?_⟩
        · rw [← blocks_factorial sp.1.1]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sp.1.2)
        rintro d ⟨dp,dk⟩
        rw [← blocks_factorial dp] at dk
        exact sp.2 (show 0 < d ∧ k ≤ blocks d h from ⟨dp,Nat.le_of_mul_le_mul_right
          (Nat.le_of_mul_le_mul_right dk (Nat.factorial_pos _)) (pow_pos (Nat.factorial_pos _) _)⟩)
      obtain ⟨K,hK,build⟩ := common_upper (exponent h k) h 0 sp.1.1
      refine ⟨K,hK,?_⟩
      intro ε he he'
      filter_upwards [many_lower hh hk he he',
        eventually_ge_atTop (2*budget (exponent h k) h 0+3)] with P lo hp G _ _ _ ng eq
      obtain ⟨A,p,sz⟩ := build G ng (hp.trans_eq eq)
      have ne := card_pos.mp ((show 0 < h by omega).trans_le p.size)
      have mem : A.card ∈ quotaSizes G h k := ⟨A,ne,p.uniform hh le_rfl sp.1.2,rfl⟩
      have ex : (quotaSizes G h k).Nonempty := ⟨_,mem⟩
      obtain ⟨Z,hZ,u,c⟩ := Nat.sInf_mem ex
      rw [← eq] at sz
      refine ⟨ex,?_,(Nat.cast_le.mpr (Nat.sInf_le mem)).trans sz⟩
      rw [← c]
      exact lo G eq Z hZ u

end
end Green27.Coincidence
