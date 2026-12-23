import Staircase.TrailFinish
import Staircase.TrailProduce
import Staircase.TrailToSquare
import Staircase.TrailMatches
import Staircase.TrailStaircase

/-! The staircase, for unordered representations allowing equal summands. -/
open Finset Filter Real
namespace Green27.M4.Trail

theorem sparse_tables : StaircaseCriterion := by
  intro k h hh hc α δ hα hδ
  have hk : 2 ≤ k := by
    have hl := Nat.centralBinom_strictMono.monotone (show 1 ≤ h-1 by omega)
    rw [show Nat.centralBinom 1 = 2 by decide] at hl
    omega
  have hchoose : Nat.choose (2*h-2) (h-1) < 2*k := by
    rw [Nat.centralBinom_eq_two_mul_choose,show 2*(h-1) = 2*h-2 by omega] at hc
    exact hc
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (by omega : 0 < h)
  obtain ⟨b,hb₀,hbα⟩ := exists_between hα
  have hb : 0 < b := (one_div_pos.mpr hh0).trans hb₀
  have hbh : 1 < b*h := (div_lt_iff₀ hh0).mp hb₀
  let ε := min (b/8) ((α-b)/32)
  have he : 0 < ε := lt_min (by positivity) (div_pos (by linarith) (by norm_num))
  have hes : 4*ε < b := by linarith only [hb, show ε ≤ b/8 from min_le_left _ _]
  have hgap : b+16*ε < α := by linarith only [hbα, show ε ≤ (α-b)/32 from min_le_right _ _]
  by_contra bad
  obtain ⟨B⟩ := bad_world hk (hb.trans hbα) hδ bad
  letI : NeZero k := ⟨by omega⟩
  apply impossible_of_squares hk hchoose hb hbh he hes (initial_expansion B.size) _ (no_repeat B hb hgap hδ)
  intro E
  obtain ⟨D⟩ := produce B.size E
  exact D.toSquare

/-- For any fixed positive loss, every nonempty four-representation set
has at least the indicated number of elements for all large primes. -/
theorem four_lower {ε : ℝ} (he : 0 < ε) (he3 : ε < 3) :
    ∀ᶠ p : ℕ in primesAtTop, ∀ A : Finset (ZMod p), A.Nonempty → Four A →
      (log p)^(3-ε) ≤ A.card := by
  apply eventually_four_of_sparse_tables _ he he3
  simpa using (sparse_tables 4 3 (by decide) (by decide))

/-- The exponent of the minimum for every fixed k ≥ 2. -/
theorem staircase_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ), 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < (ThreeReps.height k : ℝ) →
      ∀ᶠ p : ℕ in primesAtTop, (log p)^((ThreeReps.height k : ℝ)-ε) ≤ (ThreeReps.M k p : ℝ) ∧
        (ThreeReps.M k p : ℝ) ≤ K*(log p)^ThreeReps.height k :=
  staircase_bounds_of_sparse sparse_tables

theorem height_four : ThreeReps.height 4 = 3 := by
  have hi : ThreeReps.height 4 ≤ 3 := ThreeReps.height_min (by decide) (by decide)
  have lo := (ThreeReps.height_spec 4).2
  by_contra! ne
  have bad := lo.trans (Nat.centralBinom_strictMono.monotone (show ThreeReps.height 4 ≤ 2 by omega))
  exact (by decide : ¬ 2*4 ≤ Nat.centralBinom 2) bad

theorem four_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 3 →
      ∀ᶠ p : ℕ in primesAtTop, (log p)^(3-ε) ≤ (ThreeReps.M 4 p : ℝ) ∧
        (ThreeReps.M 4 p : ℝ) ≤ K*(log p)^3 := by
  obtain ⟨K,hK,all⟩ := staircase_bounds
  exact ⟨K,hK,by simpa [height_four] using all 4 (by decide)⟩

/-- The exponent as a limit, with k fixed and p tending to infinity through primes. -/
theorem staircase_limit {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun p : ℕ => log (ThreeReps.M k p : ℝ) / log (log p)) primesAtTop
      (nhds (ThreeReps.height k : ℝ)) :=
  staircase_limit_of_sparse sparse_tables hk

theorem four_limit :
    Tendsto (fun p : ℕ => log (ThreeReps.M 4 p : ℝ) / log (log p)) primesAtTop (nhds 3) := by
  simpa [height_four] using staircase_limit (k:=4) (by decide)

end Green27.M4.Trail
