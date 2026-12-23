import Nonabelian.Nilpotent
import Nonabelian.Ordered
import Nonabelian.Quota

/-! The first two thresholds. All constants are independent of the group. -/

open Finset Real Filter
open scoped Pointwise Classical
namespace Green27.Product
open Coincidence
noncomputable section

theorem odd_reversed {G : Type} [Group G] [Finite G] {A B : Finset G}
    (hi : 2 < (Nat.card G).minFac) (rep : Repeats A B) : NUS (B*A) := by
  apply reversed_nus rep
  intro a _ c _ e
  have dv := orderOf_dvd_of_pow_eq_one e
  rcases (Nat.dvd_prime Nat.prime_two).mp dv with one|two
  · exact inv_mul_eq_one.mp (orderOf_eq_one_iff.mp one)
  exact (hi.not_ge (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2)
    (two ▸ orderOf_dvd_natCard (a⁻¹*c)))).elim

/-- A quadratic lower bound on the reversed product set of any
rectangle with no unique product. In particular this controls |A| |B|. -/
theorem reversed_growth :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G],
    2 < (Nat.card G).minFac → ∀ A B : Finset G, A.Nonempty → B.Nonempty → Repeats A B →
    c * (log (Nat.card G).minFac)^2 ≤ (B*A).card := by
  obtain ⟨c,hc,h⟩ := nilpotent_lower
  exact ⟨c,hc,fun G _ _ _ hi A B na nb rep => h G _ (nb.mul na) (odd_reversed hi rep)⟩

theorem ordered_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [Group G] [Finite G], 1 < Nat.card G →
      7 ≤ (Nat.card G).minFac →
      ∃ A : Finset G, A.Nonempty ∧ Repeats A A ∧
        (A.card:ℝ) ≤ C * log (Nat.card G).minFac := by
  obtain ⟨C,hC,build⟩ := rich_core 2
  refine ⟨C,hC,?_⟩
  intro G _ _ ng high
  obtain ⟨H,inst,fin,f,ord,inj,z,mul⟩ := prime_copy G ng
  have pr := Nat.minFac_prime ng.ne'
  have em : (Nat.card H).minFac = (Nat.card G).minFac := by rw [ord,pr.minFac_eq]
  obtain ⟨B,hb,rich,_,bd⟩ := build H (by rw [ord]; exact pr.one_lt) (by rwa [em])
  refine ⟨_,(show B.Nonempty from ⟨0,hb⟩).image f,?_,by rwa [card_image_of_injective _ inj,← em]⟩
  intro a ha b hb'
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb'
  by_cases same : x = y
  · subst y
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (rich x hx)
    obtain ⟨t,ht,d⟩ : ∃ t ∈ ThreeReps.firsts B (x+x), x ≠ t := by
      by_cases e : x = u
      · exact ⟨v,hv,fun bad => ne (e.symm.trans bad)⟩
      exact ⟨u,hu,e⟩
    obtain ⟨ht,hr⟩ := mem_filter.mp ht
    exact ⟨_,mem_image_of_mem f ht,_,mem_image_of_mem f hr,
      by rw [← mul,← mul,add_sub_cancel],fun e => d (inj e)⟩
  exact ⟨_,mem_image_of_mem f hy,_,mem_image_of_mem f hx,
    by rw [← mul,← mul,add_comm],fun e => same (inj e)⟩

theorem ordered_law :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G], 1 < Nat.card G →
      7 ≤ (Nat.card G).minFac →
      (∀ A : Finset G, A.Nonempty → Repeats A A →
        c * log (Nat.card G).minFac ≤ A.card) ∧
      ∃ A : Finset G, A.Nonempty ∧ Repeats A A ∧
        (A.card:ℝ) ≤ C * log (Nat.card G).minFac := by
  obtain ⟨C,hC,up⟩ := ordered_upper
  have h8 := log_pos (by norm_num : (1:ℝ) < 8)
  refine ⟨(5*log 8)⁻¹,C,by positivity,hC,fun G _ _ _ ng high =>
    ⟨?_,up G ng high⟩⟩
  intro A ne h
  have le := solvable_ordered ne ne h
  have he := log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _))
    (Nat.cast_le.mpr le : ((Nat.card G).minFac:ℝ) ≤ _)
  rw [Nat.cast_pow,log_pow] at he
  push_cast at he
  have hn : 1 ≤ (A.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  apply (inv_mul_le_iff₀ (by positivity : 0 < 5*log 8)).mpr
  exact he.trans (by nlinarith)

lemma small_degree {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 3) : exponent 2 k = 2 := by
  have sp := exponent_spec (by decide : 2 ≤ 2) lo
  have up := sp.2 (show 0 < 2 ∧ k ≤ blocks 2 2 from ⟨by decide,hi.trans (by decide)⟩)
  have pos := sp.1.1
  have low := sp.1.2
  by_contra ne
  rw [show exponent 2 k = 1 by omega,show blocks 1 2 = 1 by decide] at low
  omega

theorem nilpotent_pair_law {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ 3) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ P : ℕ in atTop,
      ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G],
        1 < Nat.card G → P = (Nat.card G).minFac →
        (∀ A : Finset G, A.Nonempty → Quota A 2 k → c*(log P)^2 ≤ A.card) ∧
        ∃ A : Finset G, A.Nonempty ∧ Quota A 2 k ∧ (A.card:ℝ) ≤ C*(log P)^2 := by
  obtain ⟨c,hc,lower⟩ := nilpotent_lower
  obtain ⟨C,hC,upper⟩ := quota_upper (by decide : 2 ≤ 2) lo
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [upper] with P up G _ _ _ ng he
  have u := up G ng he
  rw [small_degree lo hi] at u
  exact ⟨fun A ne q => he.symm ▸ lower G A ne (q.nus lo),u⟩

end
end Green27.Product
