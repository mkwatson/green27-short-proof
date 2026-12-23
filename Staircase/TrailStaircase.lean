import Staircase.ManyLaw
import Staircase.TrailLimit
import ThreeReps.Staircase

/-! Equivalence of the pair conventions and the pair exponent. -/
open Finset Filter Real
open scoped Pointwise

namespace Green27.M4

theorem AtLeast.card_le {G : Type*} [AddCommGroup G] {A : Finset G} {k : ℕ}
    (h : AtLeast k A) (ha : A.Nonempty) : k ≤ A.card := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨x,hx,hs,hd⟩ := h a ha a ha
  let f (i : Fin k) : A := ⟨x i false,hx i false⟩
  have inj : Function.Injective f := by
    intro i j e
    have same : x i false = x j false := congrArg Subtype.val e
    by_contra ne
    have eq := (hs i).trans (hs j).symm
    rw [same] at eq
    exact hd i j ne (.inl ⟨same,add_left_cancel eq⟩)
  simpa using Fintype.card_le_of_injective f inj

theorem AtLeast.uniform {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {k : ℕ}
    (h : AtLeast k A) : Coincidence.Uniform A 2 k := by
  intro t ht
  rw [two_nsmul] at ht
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp ht
  obtain ⟨x,hx,hs,hd⟩ := h a ha b hb
  let f (i : Fin k) := ({x i false,x i true} : Multiset G)
  have inj : Function.Injective f := by
    intro i j e
    have mem : x i false ∈ f j := by rw [← e]; simp [f]
    have cases : x i false = x j false ∨ x i false = x j true := by simpa [f] using mem
    have eq := (hs i).trans (hs j).symm
    by_contra ne
    apply hd i j ne
    rcases cases with m|m
    · rw [m] at eq
      exact .inl ⟨m,add_left_cancel eq⟩
    rw [m, add_comm (x j false)] at eq
    exact .inr ⟨m,add_left_cancel eq⟩
  refine ⟨univ.image f,by simp [card_image_of_injective _ inj],?_⟩
  intro u hu
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  simp [f,hx,hs]

end Green27.M4

namespace Green27.M4.Trail

/-- The local assertion needed for each staircase height. -/
def StaircaseCriterion : Prop :=
  ∀ k h : ℕ, 2 ≤ h → Nat.centralBinom (h-1) < 2*k →
    ∀ α δ : ℝ, (1 : ℝ)/h < α → 0 < δ → SparseTable k α δ

/-- PROVED. Indexed distinct pairs and the staircase count use the same
unordered representations, including pairs with repeated summands. -/
theorem atLeast_iff_kReps {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} {A : Finset G} : AtLeast k A ↔ ThreeReps.KReps k A := by
  classical
  constructor
  · intro h t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp ht
    obtain ⟨x, hx, he, hd⟩ := h a ha b hb
    let f (j : Fin k) : ThreeReps.pairs A (a+b) :=
      ⟨s(x j false, x j true), by
        have hs : a+b-x j false = x j true := by rw [← he j]; abel
        exact mem_image.mpr ⟨x j false, mem_filter.mpr ⟨hx j false, by rw [hs]; exact hx j true⟩,
          by rw [hs]⟩⟩
    have hf : Function.Injective f := by
      intro i j e
      by_contra hne
      exact hd i j hne (Sym2.eq_iff.mp (congrArg Subtype.val e))
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hf
  · intro h a ha b hb
    let t := a+b
    let P := ThreeReps.pairs A t
    have hk : k ≤ P.card := h t (add_mem_add ha hb)
    let e := (Fintype.equivFinOfCardEq (Fintype.card_coe P)).symm
    let f (j : Fin k) := e (Fin.castLE hk j)
    have hf : Function.Injective f := fun _ _ h =>
      Fin.ext (congrArg (fun j : Fin P.card => j.val) (e.injective h))
    have hw (j : Fin k) : ∃ w ∈ ThreeReps.firsts A t, s(w, t-w) = (f j).val :=
      mem_image.mp (f j).prop
    choose w hw he using hw
    let x (j : Fin k) (b : Bool) := if b then t-w j else w j
    refine ⟨x, ?_, ?_, ?_⟩
    · intro j b
      cases b
      · exact (mem_filter.mp (hw j)).1
      · exact (mem_filter.mp (hw j)).2
    · intro j
      change w j + (t-w j) = t
      abel
    · intro i j hne hs
      apply hne (hf (Subtype.ext ?_))
      exact (he i).symm.trans ((Sym2.eq_iff.mpr hs).trans (he j))

theorem staircase_lower_of_sparse (ht : StaircaseCriterion) {k : ℕ} (hk : 2 ≤ k)
    {ε : ℝ} (hε : 0 < ε) (hεh : ε < (ThreeReps.height k : ℝ)) :
    ∀ᶠ p : ℕ in primesAtTop, (log p)^((ThreeReps.height k : ℝ)-ε) ≤ (ThreeReps.M k p : ℝ) := by
  have h2 := (ThreeReps.height_bounds hk).1
  have hprev : Nat.centralBinom (ThreeReps.height k-1) < 2*k := by
    by_contra! hc
    have hmin := ThreeReps.height_min (show 1 ≤ ThreeReps.height k-1 by omega) hc
    omega
  have hh1 : (1 : ℝ) ≤ ThreeReps.height k := by
    exact_mod_cast (ThreeReps.height_spec k).1
  have he := eventually_of_sparse_tables hk hh1 (ht k _ h2 hprev) hε hεh
  have hpLarge : ∀ᶠ p : ℕ in primesAtTop, 2*k-1 ≤ p :=
    (eventually_ge_atTop _).filter_mono inf_le_left
  filter_upwards [he, hpLarge] with p hp hLarge
  obtain ⟨A, hAM, hA, hReps⟩ := ThreeReps.minimum_attained hk hLarge
  rw [← hAM]
  exact hp A hA (atLeast_iff_kReps.mpr hReps)

/-- PROVED. The staircase criterion supplies the lower exponent and the
existing dyadic construction supplies the matching upper bound. -/
theorem staircase_bounds_of_sparse (ht : StaircaseCriterion) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ), 2 ≤ k → ∀ ε : ℝ, 0 < ε → ε < (ThreeReps.height k : ℝ) →
      ∀ᶠ p : ℕ in primesAtTop, (log p)^((ThreeReps.height k : ℝ)-ε) ≤ (ThreeReps.M k p : ℝ) ∧
        (ThreeReps.M k p : ℝ) ≤ K*(log p)^ThreeReps.height k := by
  obtain ⟨K, hK, hupper⟩ := ThreeReps.staircase_prime
  refine ⟨K, hK, fun k hk ε hε hεh => (staircase_lower_of_sparse ht hk hε hεh).and ?_⟩
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop (2*k-1)] with p hpLarge hp
  exact hupper k p (by omega) hp hpLarge

/-- PROVED. Along the primes the logarithmic exponent of the minimum
converges to the staircase height. -/
theorem staircase_limit_of_sparse (ht : StaircaseCriterion) {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun p : ℕ => log (ThreeReps.M k p : ℝ) / log (log p)) primesAtTop
      (nhds (ThreeReps.height k : ℝ)) := by
  obtain ⟨K, hK, hbounds⟩ := staircase_bounds_of_sparse ht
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

end Green27.M4.Trail

namespace Green27.Coincidence

variable {k : ℕ}

/-- A uniform lower bound for every group with sufficiently large least prime. -/
theorem group_pair_lower (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε) (he' : ε < (ThreeReps.height k : ℝ)) :
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P = (Nat.card G).minFac → ∀ A : Finset G, A.Nonempty → Uniform A 2 k →
        (log P)^((ThreeReps.height k : ℝ)-ε) ≤ A.card := by
  rw [← pair_exponent hk] at he' ⊢
  exact many_lower (by decide) hk he he'

end Green27.Coincidence
