import ThreeReps.Staircase
import Staircase.CyclicEmbedding
import Staircase.StrictPairs

/-! A single logarithmic core for a bounded collection of requirements. -/
open Finset ThreeReps Real
open scoped Pointwise
namespace Green27.Coincidence

lemma doubles_of_least {G : Type} [AddCommGroup G] [Finite G]
    (hp : 2 < (Nat.card G).minFac) : Doubles G := by
  intro x y he
  by_contra hn
  have nz : addOrderOf (x-y) ≠ 1 := by
    rwa [Ne,AddMonoid.addOrderOf_eq_one_iff, sub_eq_zero]
  have ht : 2 • (x-y) = 0 := by rw [smul_sub,two_nsmul,two_nsmul,he,sub_self]
  have hpos := addOrderOf_pos (x-y)
  exact hp.not_ge ((Nat.minFac_le_of_dvd (by omega) (addOrderOf_dvd_natCard (x-y))).trans
    (addOrderOf_le_of_nsmul_eq_zero (by decide : 0 < 2) ht))

lemma Rich.map {G H : Type} [AddCommGroup G] [DecidableEq G]
    [AddCommGroup H] [DecidableEq H] {C : Finset G} {D : ℕ} (r : Rich C D)
    (f : G →+ H) (inj : Function.Injective f) : Rich (C.image f) D := by
  intro x hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  apply (r u hu).trans
  apply card_le_card_of_injOn f _ inj.injOn
  intro y hy
  obtain ⟨ym,zm⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨mem_image_of_mem _ ym,mem_image.mpr ⟨_,zm,by rw [map_sub,map_add]⟩⟩

theorem rich_core (D : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      1 < Nat.card G → 2*D+3 ≤ (Nat.card G).minFac →
      ∃ C : Finset G, 0 ∈ C ∧ Rich C D ∧ D ≤ C.card ∧
        (C.card : ℝ) ≤ K * log (Nat.card G).minFac := by
  have l2 : 0 < log 2 := log_pos (by norm_num)
  let b := 2*(5*D+1)+1
  refine ⟨(3/log 2)*b,by unfold b; positivity,?_⟩
  intro G _ _ _ hn hp
  let p := (Nat.card G).minFac
  change 2*D+3 ≤ p at hp
  obtain ⟨S,B,L,hz,r,sub,hb,hl⟩ := core_cover (p := p) (m := D) (by omega)
  obtain ⟨f,inj⟩ := prime_embedding G p (Nat.minFac_prime hn.ne') (Nat.minFac_dvd _)
  have rich : Rich S D := fun x hx => (show D ≤ 2*D+1 by omega).trans (r x hx)
  have bound : S.card ≤ (2*L+1)*b := (card_le_card sub).trans
    (card_add_le.trans (Nat.mul_le_mul hb (card_box _ _)))
  refine ⟨S.image f,mem_image.mpr ⟨_,hz,map_zero f⟩,rich.map f inj,?_,?_⟩
  · rw [card_image_of_injective _ inj]
    exact (rich _ hz).trans (card_le_card (filter_subset _ _))
  have lo : 2^L ≤ p := (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*D+1)).trans hl
  have ll := log_le_log (show (0:ℝ) < (2:ℝ)^L by positivity)
    (show (2:ℝ)^L ≤ p by exact_mod_cast lo)
  rw [log_pow] at ll
  have lp := log_le_log (show (0:ℝ) < 2 by norm_num)
    (show (2:ℝ) ≤ p by exact_mod_cast (show 2 ≤ p by omega))
  have est : 2*(L:ℝ)+1 ≤ 3/log 2 * log p := by
    rw [div_mul_eq_mul_div,le_div_iff₀ l2]; linarith
  rw [card_image_of_injective _ inj]
  calc
    (S.card:ℝ) ≤ (2*(L:ℝ)+1)*b := by exact_mod_cast bound
    _ ≤ (3/log 2 * log p)*b := mul_le_mul_of_nonneg_right est (Nat.cast_nonneg _)
    _ = _ := by change _ = 3/log 2 * b * log p; ring

end Green27.Coincidence
