import Nonabelian.TwoCosets

open Finset Filter Subgroup
open Real (log)
open scoped IsMulCommutative Classical
namespace Green27.Product
open Coincidence

/-- On sets meeting few central cosets, the exact factorial exponent
persists even if a noncommuting pair in the witness is mandatory. -/
theorem mixed_law {h k : ℕ} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε < (exponent h k:ℝ) →
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G],
      1 < Nat.card G → P = (Nat.card G).minFac → (∃ x y : G, x*y ≠ y*x) →
      (∀ A : Finset G, A.Nonempty → Quota A h k →
        (2*(h+1))^((centralImage A).card+3) < P →
        (log P)^((exponent h k:ℝ)-ε) ≤ A.card) ∧
      ∃ A : Finset G, A.Nonempty ∧ Mixed A ∧ Quota A h k ∧
        (centralImage A).card ≤ 2 ∧ (2*(h+1))^((centralImage A).card+3) < P ∧
        (A.card:ℝ) ≤ C*(log P)^exponent h k := by
  have sp := (exponent_spec hh hk).1
  obtain ⟨C,hC,build⟩ := common_upper (exponent h k) h 0 sp.1
  refine ⟨2*C,by positivity,?_⟩
  intro ε ep es
  filter_upwards [few_cosets_lower hh hk ep es,
    eventually_ge_atTop (2*budget (exponent h k) h 0+3),
    eventually_gt_atTop ((2*(h+1))^5)] with P lo high large G _ _ _ ng pe noncomm
  refine ⟨lo G pe,?_⟩
  obtain ⟨x,y,ne⟩ := noncomm
  have pr : P.Prime := pe.symm ▸ Nat.minFac_prime ng.ne'
  have : Fact P.Prime := ⟨pr⟩
  have dv : P ∣ Nat.card (Z G) := Group.IsNilpotent.prime_dvd_card_center
    (G := G) (pe.symm ▸ Nat.minFac_dvd _)
  have big : 1 < Nat.card (Z G) := pr.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos dv)
  have eq : (Nat.card (Z G)).minFac = P := by
    apply le_antisymm (Nat.minFac_le_of_dvd pr.two_le dv)
    exact pe.trans_le (Nat.minFac_le_of_dvd (Nat.minFac_prime big.ne').two_le
      ((Nat.minFac_dvd _).trans (card_subgroup_dvd_card (center G))))
  obtain ⟨B,p,bd⟩ := build (Z G) big (high.trans_eq eq.symm)
  have nb := card_pos.mp ((by omega : 0 < h).trans_le p.size)
  obtain ⟨A,na,m,q,cos,card⟩ := two_translates ne nb (p.uniform hh le_rfl sp.2)
  refine ⟨A,na,m,q,cos,(Nat.pow_le_pow_right (by omega : 0 < 2*(h+1))
    (by omega : (centralImage A).card+3 ≤ 5)).trans_lt large,?_⟩
  rw [eq] at bd
  have hs : (A.card:ℝ) ≤ 2*(B.card:ℝ) := by exact_mod_cast card
  exact hs.trans ((mul_le_mul_of_nonneg_left bd zero_le_two).trans_eq (mul_assoc ..).symm)

end Green27.Product
