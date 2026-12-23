import Staircase.TrailFinish
import Staircase.TrailProduce
import Staircase.TrailToSquare
import Staircase.TrailMatches
import Staircase.TrailStaircase

/-! The pair staircase specializes the single quota estimate. -/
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

theorem pair_lower {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε)
    (he' : ε < (ThreeReps.height k : ℝ)) :
    ∀ᶠ p : ℕ in primesAtTop, ∀ A : Finset (ZMod p), A.Nonempty → AtLeast k A →
      (log p)^((ThreeReps.height k:ℝ)-ε) ≤ A.card := by
  apply eventually_inf_principal.mpr
  filter_upwards [Coincidence.group_pair_lower hk he he'] with p small hp A ha q
  change p.Prime at hp
  let : Fact p.Prime := ⟨hp⟩
  exact small (ZMod p) (by rw [Nat.card_zmod,hp.minFac_eq]) A ha q.uniform

theorem height_four : ThreeReps.height 4 = 3 := by
  have hi : ThreeReps.height 4 ≤ 3 := ThreeReps.height_min (by decide) (by decide)
  have lo := (ThreeReps.height_spec 4).2
  by_contra! ne
  have bad := lo.trans (Nat.centralBinom_strictMono.monotone (show ThreeReps.height 4 ≤ 2 by omega))
  exact (by decide : ¬ 2*4 ≤ Nat.centralBinom 2) bad

/-- For any fixed positive loss, every nonempty four-representation set
has at least the indicated number of elements for all large primes. -/
theorem four_lower {ε : ℝ} (he : 0 < ε) (he3 : ε < 3) :
    ∀ᶠ p : ℕ in primesAtTop, ∀ A : Finset (ZMod p), A.Nonempty → Four A →
      (log p)^(3-ε) ≤ A.card := by
  simpa [height_four,Four,AtLeast,DistinctPairs] using
    pair_lower (by decide : 2 ≤ 4) he (by simpa [height_four] using he3)

theorem staircase_lower {k : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < (ThreeReps.height k : ℝ)) :
    ∀ᶠ p : ℕ in primesAtTop, (log p)^((ThreeReps.height k : ℝ)-ε) ≤ (ThreeReps.M k p : ℝ) := by
  have he := pair_lower hk hε hεh
  have hpLarge : ∀ᶠ p : ℕ in primesAtTop, 2*k-1 ≤ p :=
    (eventually_ge_atTop _).filter_mono inf_le_left
  filter_upwards [he, hpLarge] with p hp hLarge
  obtain ⟨A, hAM, hA, hReps⟩ := ThreeReps.minimum_attained hk hLarge
  rw [← hAM]
  exact hp A hA (atLeast_iff_kReps.mpr hReps)

theorem staircase_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ), 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < (ThreeReps.height k : ℝ) →
      ∀ᶠ p : ℕ in primesAtTop, (log p)^((ThreeReps.height k : ℝ)-ε) ≤ (ThreeReps.M k p : ℝ) ∧
        (ThreeReps.M k p : ℝ) ≤ K*(log p)^ThreeReps.height k := by
  obtain ⟨K, hK, hupper⟩ := ThreeReps.staircase_prime
  refine ⟨K, hK, fun k hk ε hε hεh => (staircase_lower hk hε hεh).and ?_⟩
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop (2*k-1)] with p hpLarge hp
  exact hupper k p (by omega) hp hpLarge

theorem four_bounds :
    ∃ K : ℝ, 0 < K ∧ ∀ ε : ℝ, 0 < ε → ε < 3 →
      ∀ᶠ p : ℕ in primesAtTop, (log p)^(3-ε) ≤ (ThreeReps.M 4 p : ℝ) ∧
        (ThreeReps.M 4 p : ℝ) ≤ K*(log p)^3 := by
  obtain ⟨K,hK,all⟩ := staircase_bounds
  exact ⟨K,hK,by simpa [height_four] using all 4 (by decide)⟩

/-- PROVED. Along the primes the logarithmic exponent of the minimum
converges to the staircase height. -/
theorem staircase_limit {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun p : ℕ => log (ThreeReps.M k p : ℝ) / log (log p)) primesAtTop
      (nhds (ThreeReps.height k : ℝ)) := by
  obtain ⟨K, hK, hbounds⟩ := staircase_bounds
  let H : ℝ := ThreeReps.height k
  have hH : 0 < H := Nat.cast_pos.mpr (by have := (ThreeReps.height_spec k).1; omega)
  have hbase : primesAtTop ≤ atTop := inf_le_left
  have hlog : Tendsto (fun p : ℕ => log p) primesAtTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).mono_left hbase
  have hloglog : Tendsto (fun p : ℕ => log (log p)) primesAtTop atTop :=
    tendsto_log_atTop.comp hlog
  change Tendsto _ _ (nhds H)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro x hx
    let ε := min ((H-x)/2) (H/2)
    have hdiff : 0 < H-x := sub_pos.mpr hx
    have hε : 0 < ε := lt_min (by positivity) (by positivity)
    have hεH : ε < H := (min_le_right _ _).trans_lt (by linarith only [hH])
    have hxε : x < H-ε := by
      have h := min_le_left ((H-x)/2) (H/2)
      linarith only [h, hx]
    filter_upwards [hbounds k hk ε hε hεH, hlog.eventually_ge_atTop 1,
      hloglog.eventually_ge_atTop 1] with p hp hpLog hpLogLog
    have hp0 : 0 < log (p : ℝ) := zero_lt_one.trans_le hpLog
    have hden : 0 < log (log (p : ℝ)) := zero_lt_one.trans_le hpLogLog
    have hlow := log_le_log (Real.rpow_pos_of_pos hp0 _) hp.1
    rw [Real.log_rpow hp0] at hlow
    exact hxε.trans_le ((le_div_iff₀ hden).mpr hlow)
  · intro x hx
    have hdiff : 0 < x-H := sub_pos.mpr hx
    have hε : 0 < H/2 := by positivity
    have hεH : H/2 < H := by linarith only [hH]
    have hcut := hloglog.eventually (eventually_gt_atTop (log K/(x-H)))
    filter_upwards [hbounds k hk (H/2) hε hεH, hlog.eventually_ge_atTop 1,
      hloglog.eventually_ge_atTop 1, hcut] with p hp hpLog hpLogLog hpCut
    have hp0 : 0 < log (p : ℝ) := zero_lt_one.trans_le hpLog
    have hden : 0 < log (log (p : ℝ)) := zero_lt_one.trans_le hpLogLog
    have hMpos : (0 : ℝ) < ThreeReps.M k p := (Real.rpow_pos_of_pos hp0 _).trans_le hp.1
    have hhigh := log_le_log hMpos hp.2
    rw [log_mul hK.ne' (pow_ne_zero _ hp0.ne'), log_pow] at hhigh
    have hsmall := (div_lt_iff₀ hdiff).mp hpCut
    apply (div_lt_iff₀ hden).mpr
    change log (ThreeReps.M k p : ℝ) ≤ log K + H * log (log (p : ℝ)) at hhigh
    nlinarith only [hsmall, hhigh]

theorem four_limit :
    Tendsto (fun p : ℕ => log (ThreeReps.M 4 p : ℝ) / log (log p)) primesAtTop (nhds 3) := by
  simpa [height_four] using staircase_limit (k:=4) (by decide)

end Green27.M4.Trail
