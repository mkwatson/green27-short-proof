import Staircase.TrailStaircase
import Staircase.CyclicEmbedding
import SpotProgram.ColorFinish

/-! Order of growth for the two-representation minimum. -/

open Finset Filter Real Asymptotics
universe u

namespace Green27

private theorem two_height : ThreeReps.height 2 = 2 := by
  have le := ThreeReps.height_min (k := 2) (h := 2) (by decide) (by decide)
  have ge := (ThreeReps.height_bounds (k := 2) (by decide)).1
  exact le.antisymm ge

theorem group_witness :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type u) [AddCommGroup G] [Finite G],
      1 < Nat.card G → Odd (Nat.card G) →
      ∃ A : Finset G, 2 ≤ A.card ∧ NoUniqueSums A ∧
        (A.card:ℝ) ≤ C * (log (Nat.card G).minFac)^2 := by
  obtain ⟨C,hC,upper⟩ := ThreeReps.staircase
  refine ⟨C,hC,?_⟩
  intro G _ _ hg odd
  classical
  let p := (Nat.card G).minFac
  have hp : p.Prime := Nat.minFac_prime hg.ne'
  have oddp := odd.of_dvd_nat (Nat.minFac_dvd (Nat.card G))
  have h3 : 3 ≤ p := by
    have ht := hp.two_le
    have hn := Nat.odd_iff.mp oddp
    change p % 2 = 1 at hn
    omega
  obtain ⟨A,ct,ne,rep⟩ := ThreeReps.minimum_attained (k := 2) (by decide) h3
  have hA := M4.Trail.atLeast_iff_kReps.mpr rep
  obtain ⟨f,fi⟩ := prime_embedding G p hp (Nat.minFac_dvd _)
  let F : ZMod p ↪ G := ⟨f,fi⟩
  refine ⟨A.map F, by simpa using hA.two_le (by decide) ne, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hb
    obtain ⟨z,hz,w,hw,e,ne⟩ := hA.noUnique (by decide) x hx y hy
    have same : f x + f y = f z + f w := by simpa only [map_add] using congrArg f e
    exact ⟨F z,mem_map_of_mem F hz,F w,mem_map_of_mem F hw,same,
      fun h => ne (h.imp (fun ⟨h₁,h₂⟩ => ⟨F.injective h₁,F.injective h₂⟩)
        (fun ⟨h₁,h₂⟩ => ⟨F.injective h₁,F.injective h₂⟩))⟩
  rw [card_map,ct]
  simpa only [two_height] using upper 2 p (by decide) h3

theorem group_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G : Type u) [AddCommGroup G] [Finite G],
        1 < Nat.card G → Odd (Nat.card G) →
          c * (log (Nat.card G).minFac)^2 ≤ minimum G ∧
          (minimum G : ℝ) ≤ C * (log (Nat.card G).minFac)^2 := by
  obtain ⟨C,hC,build⟩ := group_witness.{u}
  refine ⟨Color.primeLowerConstant,C,Color.primeLowerConstant_pos,hC,?_⟩
  intro G _ _ hg odd
  obtain ⟨A,ha,hu,size⟩ := build G hg odd
  have bound : minimum G ≤ A.card := Nat.sInf_le ⟨A,rfl,ha,hu⟩
  refine ⟨?_,(Nat.cast_le.mpr bound).trans size⟩
  obtain ⟨B,hB,hcard,huB⟩ := Nat.sInf_mem
    (s := {n : ℕ | ∃ B : Finset G, B.card = n ∧ 2 ≤ n ∧ NoUniqueSums B})
    ⟨_,A,rfl,ha,hu⟩
  change B.card = minimum G at hB
  have hnB : 0 < B.card := by
    rw [hB]
    exact (by decide : 0 < 2).trans_le hcard
  rw [← hB]
  exact Color.group_lower_explicit B (card_pos.mp hnB) huB

theorem prime_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℕ, p.Prime → 3 ≤ p →
      c * (log p)^2 ≤ m p ∧ (m p : ℝ) ≤ C * (log p)^2 := by
  obtain ⟨c,C,hc,hC,bound⟩ := group_order.{0}
  refine ⟨c,C,hc,hC,?_⟩
  intro p hp h3
  letI : Fact p.Prime := ⟨hp⟩
  have e := bound (ZMod p) (by simpa using hp.one_lt)
    (by simpa using hp.odd_of_ne_two (by omega))
  simpa only [Nat.card_zmod, hp.minFac_eq, m] using e

noncomputable def realMinimum (p : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ A : Finset (ZMod p), 2 ≤ A.card ∧ NoUniqueSums A ∧ x = A.card}

theorem realMinimum_eq (p : ℕ) (hp : p.Prime) (h3 : 3 ≤ p) :
    realMinimum p = (m p : ℝ) := by
  obtain ⟨A,ha,sz,hu⟩ := prime_minimum p hp h3
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨A,ha ▸ sz,hu,by rw [ha]⟩
  · rintro _ ⟨B,hB,huB,rfl⟩
    exact Nat.cast_le.mpr (Nat.sInf_le ⟨B,rfl,hB,huB⟩)

theorem green_27 : realMinimum =Θ[primesAtTop] (fun p : ℕ => (log p)^2) := by
  obtain ⟨c,C,hc,_,bound⟩ := prime_order
  have bound₁ : ∀ᶠ p : ℕ in primesAtTop, 3 ≤ p :=
    (eventually_ge_atTop 3).filter_mono inf_le_left
  have bound₂ : ∀ᶠ p : ℕ in primesAtTop, p.Prime :=
    eventually_inf_principal.mpr (Filter.Eventually.of_forall (fun _ hp => hp))
  have large := bound₁.and bound₂
  constructor
  · apply isBigO_iff.mpr
    refine ⟨C,?_⟩
    filter_upwards [large] with p hp
    rw [realMinimum_eq p hp.2 hp.1, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact (bound p hp.2 hp.1).2
  · apply isBigO_iff.mpr
    refine ⟨c⁻¹,?_⟩
    filter_upwards [large] with p hp
    rw [realMinimum_eq p hp.2 hp.1, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (sq_nonneg _)]
    exact (le_inv_mul_iff₀ hc).mpr (bound p hp.2 hp.1).1

end Green27
