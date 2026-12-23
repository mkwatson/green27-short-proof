import Staircase.TrailMain
import Staircase.Optimum

/-! Pair demands and simultaneous higher-arity demands in arbitrary finite
abelian groups. Only the lower estimate needs the colored trails. -/
open Finset Filter Real ThreeReps
open scoped Pointwise
namespace Green27.Coincidence
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {H R k : ℕ}

/-- Convert an unordered multiset quota into the trail hypothesis. -/
lemma Uniform.pairs (u : Uniform A 2 k) : M4.AtLeast k A := by
  classical
  intro a ha b hb
  obtain ⟨T,sz,good⟩ := u (a+b) (by rw [two_nsmul]; exact add_mem_add ha hb)
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe T)).symm
  let f (i : Fin k) := e (Fin.castLE sz i)
  have inj : Function.Injective f := fun _ _ eq =>
    Fin.ext (congrArg (fun j : Fin T.card => j.val) (e.injective eq))
  have pair (i : Fin k) : ∃ x y, (f i).val = ({x,y} : Multiset G) :=
    Multiset.card_eq_two.mp (good _ (f i).property).1
  choose x y h using pair
  have facts (i) : x i ∈ A ∧ y i ∈ A ∧ x i + y i = a+b := by
    obtain ⟨_,mem,s⟩ := good _ (f i).property
    rw [h] at mem s
    exact ⟨mem _ (by simp),mem _ (by simp),by simpa using s⟩
  refine ⟨fun i t => if t then y i else x i,?_,fun i => (facts i).2.2,?_⟩
  · intro i t
    cases t
    · exact (facts i).1
    exact (facts i).2.1
  intro i j ne same
  apply ne (inj (Subtype.ext ?_))
  rw [h,h]
  change x i = x j ∧ y i = y j ∨ x i = y j ∧ y i = x j at same
  rcases same with ⟨l,r⟩|⟨l,r⟩
  · rw [l,r]
  rw [l,r,Multiset.pair_comm]

lemma height_quota (k : ℕ) : k ≤ blocks (ThreeReps.height k) 2 := by
  have e := blocks_pair (ThreeReps.height k) (height_spec k).1
  have := (height_spec k).2
  omega

/-- A uniform lower bound for every group with sufficiently large least prime. -/
theorem group_pair_lower (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) (he' : ε < (ThreeReps.height k : ℝ)) :
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P = (Nat.card G).minFac → ∀ A : Finset G, A.Nonempty → Uniform A 2 k →
        (log P)^((ThreeReps.height k : ℝ)-ε) ≤ A.card := by
  have h2 := (height_bounds hk).1
  have prev : Nat.centralBinom (ThreeReps.height k-1) < 2*k := by
    by_contra! hc
    have := height_min (show 1 ≤ ThreeReps.height k-1 by omega) hc
    omega
  have hh : (1:ℝ) ≤ ThreeReps.height k := by exact_mod_cast (height_spec k).1
  filter_upwards [M4.Trail.group_lower_of_sparse_tables hk hh
    (M4.Trail.sparse_tables k _ h2 prev) he he'] with P small G _ _ _ eq A ne u
  exact small G eq A ne u.pairs

/-- A single witness simultaneously satisfies the strict quotas
through H and supplies R strict outputs on repeated inputs. Any nonempty set
meeting even just the pair requirement pays the same exponent. -/
theorem group_staircase (hk : 2 ≤ k) (hi : 2 ≤ H) (R : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < (ThreeReps.height k : ℝ) →
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P = (Nat.card G).minFac →
      (∀ A : Finset G, A.Nonempty → Uniform A 2 k → (log P)^((ThreeReps.height k : ℝ)-ε) ≤ A.card) ∧
      ∃ A : Finset G, A.Nonempty ∧ Uniform A 2 k ∧ Profile (ThreeReps.height k) H R A ∧
        (A.card:ℝ) ≤ K*(log P)^ThreeReps.height k := by
  obtain ⟨K,hK,build⟩ := common_upper (ThreeReps.height k) H R (height_spec k).1
  refine ⟨K,hK,?_⟩
  intro ε he he'
  filter_upwards [group_pair_lower hk he he',
    eventually_ge_atTop (2*budget (ThreeReps.height k) H R+3)] with P lo hp G _ _ _ ng e
  obtain ⟨A,p,c⟩ := build G ng (hp.trans_eq e)
  have ne := card_pos.mp (lt_of_lt_of_le (by omega : 0 < H) p.size)
  exact ⟨lo G e,A,ne,p.uniform le_rfl hi (height_quota k),p,by rwa [e]⟩

/-- A test solely on sufficient and necessary conditions for the pattern.
It covers unboundedly many exponents, with fixed data at each step. -/
theorem Pattern.pair_order {p : Pattern} (hk : 2 ≤ k) (hi : 2 ≤ H)
    (accept : p.Accepts (ThreeReps.height k) H R)
    (need : ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G] (A : Finset G),
      p.Fits A → Uniform A 2 k) :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < (ThreeReps.height k : ℝ) →
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → P = (Nat.card G).minFac →
      (p.sizes G).Nonempty ∧ (log P)^((ThreeReps.height k : ℝ)-ε) ≤ p.least G ∧
        (p.least G:ℝ) ≤ K*(log P)^ThreeReps.height k := by
  obtain ⟨K,hK,bounds⟩ := group_staircase hk hi R
  refine ⟨K,hK,?_⟩
  intro ε he he'
  filter_upwards [bounds ε he he'] with P both G _ _ _ ng e
  obtain ⟨lo,A,_,_,pA,c⟩ := both G ng e
  have ok := accept G A pA
  have ne : (p.sizes G).Nonempty := ⟨_,A,ok,rfl⟩
  obtain ⟨B,hB,cb⟩ := Pattern.attain ne
  exact ⟨ne,by rw [← cb]; exact lo B hB.1 (need G B hB),(Nat.cast_le.mpr (Pattern.le_size ok)).trans c⟩

end Green27.Coincidence
