import Staircase.ManyLower
import Mathlib.Algebra.Group.TransferInstance

/-! Green's bound is the (2,2) specialization. The unordered quota
includes the input, even when the two input letters coincide. -/
open Finset Real
open scoped Pointwise
namespace Green27.Coincidence

theorem uniform_two_iff {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} :
    Uniform A 2 2 ↔ ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a+b = u+v ∧
        ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  classical
  constructor
  · exact fun q => q.other_pair le_rfl
  intro alt t ht
  rw [two_nsmul] at ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
  obtain ⟨x,hx,y,hy,e,ne⟩ := alt a ha b hb
  refine ⟨{({a,b} : Multiset G),{x,y}},one_lt_card.mpr ⟨_,mem_insert_self ..,_,
    mem_insert_of_mem (mem_singleton_self _),?_⟩,?_⟩
  · intro eq
    have h : a = x ∨ a = y := by
      simpa using (show a ∈ ({x,y} : Multiset G) by rw [← eq]; simp)
    rcases h with rfl | rfl
    · exact ne (.inl ⟨rfl,add_left_cancel e⟩)
    exact ne (.inr ⟨rfl,add_left_cancel (e.trans (add_comm ..))⟩)
  intro v hv
  rcases mem_insert.mp hv with rfl|hv
  · simp [ha,hb]
  rw [mem_singleton.mp hv]
  simp [hx,hy,e]

open Green27.Color

/-- No asymptotic limiting argument is used in this specialization. -/
theorem pair_endpoint {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A : Finset G} (ha : A.Nonempty) (q : Uniform A 2 2) :
    primeLowerConstant * (log (Nat.card G).minFac)^2 ≤ A.card := by
  have hk : 2 ≤ 2 := le_rfl
  have hD : (1:ℝ) < exponent 2 2 := by
    rw [pair_exponent hk]
    exact_mod_cast (ThreeReps.height_bounds hk).1
  obtain ⟨_,_,_,lower⟩ := coincidence_bound hk hk
  obtain ⟨_,_,bound⟩ := lower 1 ((div_lt_iff₀ (zero_lt_one.trans hD)).mpr (by rwa [one_mul]))
  obtain ⟨_,lo,len⟩ := bound G A ha q
  have cap : (width G : ℝ) ≤ K A.card := by simpa using len.trans (min_le_left _ _)
  have hlog : log (Nat.card G).minFac ≤ (2*orderFactor)*√(A.card : ℝ) :=
    (lo.trans (mul_le_mul_of_nonneg_left (cap.trans (K_le (card_pos.mpr ha)))
      orderFactor_pos.le)).trans_eq (by ring)
  have hs := pow_le_pow_left₀ (log_natCast_nonneg _) hlog 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hs
  exact (inv_mul_le_iff₀ (pow_pos (mul_pos (by norm_num) orderFactor_pos) 2)).mpr hs

end Green27.Coincidence
namespace Green27.Color
open Coincidence

/-- Transfer a finite group to a small carrier for the uniform law. -/
theorem group_lower_explicit {G : Type*} [AddCommGroup G] [Finite G]
    (A : Finset G) (hn : A.Nonempty)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    primeLowerConstant * (Real.log (Nat.card G).minFac)^2 ≤ A.card := by
  classical
  let := Fintype.ofFinite G
  suffices ∀ (T : Type) [Finite T], (T ≃ G) → primeLowerConstant * (log (Nat.card G).minFac)^2 ≤ A.card
    from this _ (Fintype.equivFin G).symm
  intro T _ e
  let := e.addCommGroup
  let f := e.addEquiv.symm
  have q : Uniform (A.image f) 2 2 := by
    apply uniform_two_iff.mpr
    intro a h₁ b h₂
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h₁
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
    obtain ⟨z,hz,w,hw,eq,diff⟩ := ha x hx y hy
    refine ⟨_,mem_image_of_mem f hz,_,mem_image_of_mem f hw,by rw [← map_add,eq,map_add],?_⟩
    exact fun h => diff (h.imp
      (fun t => ⟨f.injective t.1,f.injective t.2⟩) (fun t => ⟨f.injective t.1,f.injective t.2⟩))
  have l := pair_endpoint (hn.image f) q
  rwa [card_image_of_injective _ f.injective,Nat.card_congr e] at l

theorem prime_lower_explicit (p : ℕ) (hp : p.Prime) (A : Finset (ZMod p)) (hn : A.Nonempty)
    (ha : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) :
    primeLowerConstant * (Real.log p)^2 ≤ A.card := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [Nat.card_zmod, hp.minFac_eq] using pair_endpoint hn (uniform_two_iff.mpr ha)

/-- With an absolute constant, every nonempty prime-field set with a second
unordered representation for each pair sum has at least c (log p)^2 elements. -/
theorem prime_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), A.Nonempty →
      (∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a + b = u + v ∧
        ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) →
      c * (Real.log p) ^ 2 ≤ A.card :=
  ⟨primeLowerConstant, primeLowerConstant_pos, prime_lower_explicit⟩

end Green27.Color
