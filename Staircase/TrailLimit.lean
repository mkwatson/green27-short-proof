import Staircase.Support
import Staircase.TrailIteration
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Finset Filter Real

namespace Green27.M4.Trail

private lemma log_fifth_absorb {C γ : ℝ} (hC : 0 < C) (hγ : 0 < γ) :
    ∀ᶠ n : ℕ in atTop, C * log (2*n)^5 ≤ (n : ℝ)^γ := by
  have hC' : 0 < 32*C := by positivity
  have h := (isLittleO_log_rpow_rpow_atTop ((5 : ℕ) : ℝ) hγ).bound (inv_pos.mpr hC')
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop (2 : ℕ)]
    with n hlog hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith only [hn']
  have hlog2 : log (2*n) ≤ 2 * log n := by
    rw [log_mul (by norm_num) hn0.ne']
    linarith only [log_le_log (by norm_num : (0 : ℝ) < 2) hn']
  change ‖log (n : ℝ) ^ ((5 : ℕ) : ℝ)‖ ≤ (32*C)⁻¹ * ‖(n : ℝ)^γ‖ at hlog
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (log_natCast_nonneg n) _),
    Real.norm_of_nonneg (by positivity)] at hlog
  have hl0 : 0 ≤ log (2*n) := log_nonneg (by linarith only [hn'])
  calc
    _ ≤ C * (2 * log n)^5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hlog2 5) hC.le
    _ = (32*C) * (log n)^5 := by ring
    _ ≤ _ := (le_inv_mul_iff₀ hC').mp hlog

/-- PROVED. The sparse table estimates at exponents arbitrarily close to
`1/h` give every lower exponent strictly below `h` in finite abelian groups. -/
theorem group_lower_of_sparse_tables {k : ℕ} {h ε : ℝ} (hk : 2 ≤ k) (hh : 1 ≤ h)
    (ht : ∀ α δ : ℝ, 1/h < α → 0 < δ → SparseTable k α δ) (hε : 0 < ε) (hεh : ε < h) :
    ∀ᶠ p : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      p = (Nat.card G).minFac → ∀ A : Finset G, A.Nonempty → AtLeast k A →
      (log p)^(h-ε) ≤ A.card := by
  let θ := h-ε
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hθ : 0 < θ := sub_pos.mpr hεh
  have hgap : 1/h < 1/θ := (div_lt_div_iff₀ hh0 hθ).mpr (by dsimp only [θ]; linarith only [hε])
  let gap := 1/θ - 1/h
  have hgap0 : 0 < gap := sub_pos.mpr hgap
  let α := 1/h + gap/4
  let δ := gap/8
  let β := α+2*δ
  let γ := 1/θ-β
  have hα : 1/h < α := by dsimp only [α]; linarith only [hgap0]
  have hα0 : 0 < α := (one_div_pos.mpr hh0).trans hα
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hγ : 0 < γ := by dsimp only [γ, β, α, δ, gap]; linarith only [hgap]
  obtain ⟨C, hC, hprime⟩ := group_of_sparse_table hk hα0 hδ (ht α δ hα hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (log_fifth_absorb hC hγ)
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let cutoff : ℝ := C * ((max N 2:ℝ)^β * log (2*(max N 2:ℝ))^5)
  filter_upwards [hlog.eventually_gt_atTop cutoff, hlog.eventually_ge_atTop (0 : ℝ)]
    with p hpN hp0 G _ _ _ hp A ha hA
  have hlarge : N ≤ A.card := by
    by_contra! small
    apply hpN.not_ge
    refine (show log p ≤ C * ((A.card:ℝ)^β * log (2*A.card)^5) from
      hp.symm ▸ hprime G A ha hA).trans ?_
    unfold cutoff
    have le : (A.card:ℝ) ≤ (max N 2:ℝ) := by
      exact_mod_cast small.le.trans (le_max_left N 2)
    have pos : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
    have posLog : 0 ≤ log (2*(A.card:ℝ)) := by
      apply log_nonneg
      have one : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr ha
      linarith
    have beta : 0 ≤ β := by unfold β; positivity
    gcongr
  have hm : (0 : ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  have hbound : log p ≤ (A.card : ℝ)^(1/θ) := calc
    _ ≤ C * ((A.card : ℝ)^β * log (2*A.card)^5) := by rw [hp]; exact hprime G A ha hA
    _ = (A.card : ℝ)^β * (C * log (2*A.card)^5) := by ring
    _ ≤ (A.card : ℝ)^β * (A.card : ℝ)^γ := mul_le_mul_of_nonneg_left (hN _ hlarge) (by positivity)
    _ = _ := by rw [← Real.rpow_add hm, show β+γ = 1/θ by dsimp only [γ]; ring]
  have hinv := Real.rpow_le_rpow hp0 hbound hθ.le
  rw [← Real.rpow_mul hm.le, div_mul_cancel₀ 1 hθ.ne', Real.rpow_one] at hinv
  exact hinv

theorem eventually_of_sparse_tables {k : ℕ} {h ε : ℝ} (hk : 2 ≤ k) (hh : 1 ≤ h)
    (ht : ∀ α δ : ℝ, 1/h < α → 0 < δ → SparseTable k α δ) (hε : 0 < ε) (hεh : ε < h) :
    ∀ᶠ p : ℕ in primesAtTop, ∀ A : Finset (ZMod p), A.Nonempty → AtLeast k A →
      (log p)^(h-ε) ≤ A.card := by
  apply eventually_inf_principal.mpr
  filter_upwards [group_lower_of_sparse_tables hk hh ht hε hεh] with p small hp
  change p.Prime at hp
  letI : Fact p.Prime := ⟨hp⟩
  exact small (ZMod p) (by rw [Nat.card_eq_fintype_card,ZMod.card,hp.minFac_eq])

/-- PROVED. With four representations the conditional exponent is three. -/
theorem eventually_four_of_sparse_tables {ε : ℝ}
    (ht : ∀ α δ : ℝ, (1 : ℝ)/3 < α → 0 < δ → SparseTable 4 α δ) (hε : 0 < ε) (hε3 : ε < 3) :
    ∀ᶠ p : ℕ in primesAtTop, ∀ A : Finset (ZMod p), A.Nonempty → Four A →
      (log p)^(3-ε) ≤ A.card :=
  eventually_of_sparse_tables (by decide : 2 ≤ 4) (by norm_num : (1 : ℝ) ≤ 3) ht hε hε3

end Green27.M4.Trail
