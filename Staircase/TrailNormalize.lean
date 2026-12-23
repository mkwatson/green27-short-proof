import Staircase.TrailScale
import Staircase.TrailRegular
import Staircase.TrailMultiplicity

open Finset Filter Real

namespace Green27.M4.Trail

private def dyadicLoss (C D m : ℕ) : ℕ := (1+C*(Nat.log 2 m+1))^D

private theorem dyadicLoss_has_zero (s : Scale) (C D : ℕ) :
    s.Has (fun i => dyadicLoss C D (s.m i)) 0 := by
  have hloss {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in (s.U : Filter ℕ),
      (2 : ℝ) * (dyadicLoss C D (s.m i) : ℝ) ≤ (s.m i : ℝ)^ε := by
    have he := (s.grows.eventually (dyadic_loss_eventually C D hε)).filter_mono s.free
    simpa only [dyadicLoss, Nat.cast_pow] using he
  have hpos (i : ℕ) : 0 < dyadicLoss C D (s.m i) := by unfold dyadicLoss; positivity
  have hbound : ∀ᶠ i in (s.U : Filter ℕ), dyadicLoss C D (s.m i) ≤ (s.m i)^1 := by
    filter_upwards [hloss one_pos] with i hi
    rw [Real.rpow_one] at hi
    have hle : (dyadicLoss C D (s.m i) : ℝ) ≤ s.m i := by
      linarith only [hi, Nat.cast_nonneg (α := ℝ) (dyadicLoss C D (s.m i))]
    simpa only [pow_one] using (Nat.cast_le (α := ℝ)).mp hle
  obtain ⟨e, he⟩ := s.exists_has (Eventually.of_forall hpos) hbound
  have h0e : 0 ≤ e := (s.const (c := 1) (by decide)).mono he (Eventually.of_forall hpos)
  have he0 : e ≤ 0 := by
    by_contra! hepos
    have hε : 0 < e/3 := by positivity
    obtain ⟨i, hi, hj⟩ := ((he.lower hε).and (hloss hε)).exists
    have hle : (dyadicLoss C D (s.m i) : ℝ) ≤ (s.m i : ℝ)^(e/3) := by
      linarith only [hj, Nat.cast_nonneg (α := ℝ) (dyadicLoss C D (s.m i))]
    have hbase : (1 : ℝ) < s.m i := by
      exact_mod_cast (show 1 < s.m i by have := s.large i; omega)
    exact (not_lt_of_ge (hi.trans hle)) (Real.rpow_lt_rpow_of_exponent_lt hbase (by linarith))
  simpa only [le_antisymm he0 h0e] using he

/-- PROVED. Regularize all tests without changing the sample exponent.
For each test the image and maximal fiber exponents add to that exponent. -/
theorem normalize_projections (s : Scale) {W β : ℕ → Type} {ι : Type} [Fintype ι]
    [∀ i, DecidableEq (β i)] (S : ∀ i, Finset (W i)) (f : ∀ i, ι → W i → β i)
    {d : ℝ} (hs : s.Has (fun i => (S i).card) d) :
    ∃ T : ∀ i, Finset (W i), (∀ i, T i ⊆ S i) ∧ s.Has (fun i => (T i).card) d ∧
      ∀ j : ι, ∃ a : ℝ, s.Has (fun i => ((T i).image (f i j)).card) a ∧
        s.Has (fun i => multiplicity (T i) (f i j)) (d-a) := by
  classical
  obtain ⟨C, hC⟩ := exists_nat_gt (d+1)
  have hSbound : ∀ᶠ i in (s.U : Filter ℕ), (S i).card ≤ (s.m i)^C := by
    filter_upwards [hs.upper one_pos] with i hi
    have hm1 : (1 : ℝ) ≤ s.m i := by exact_mod_cast (show 1 ≤ s.m i by have := s.large i; omega)
    have hle : ((S i).card : ℝ) ≤ (s.m i : ℝ)^C := by
      rw [← Real.rpow_natCast]
      exact hi.trans (Real.rpow_le_rpow_of_exponent_le hm1 hC.le)
    exact_mod_cast hle
  have hchoose (i : ℕ) : ∃ T : Finset (W i), T ⊆ S i ∧
      (¬ (0 < (S i).card ∧ (S i).card ≤ (s.m i)^C) → T = S i) ∧
      (0 < (S i).card → (S i).card ≤ (s.m i)^C → T.Nonempty ∧
        (S i).card ≤ dyadicLoss C (Fintype.card ι) (s.m i) * T.card ∧
        ∀ j b, (T.image (f i j)).card * (T.filter fun w => f i j w = b).card ≤ 2*(S i).card) := by
    by_cases hi : 0 < (S i).card ∧ (S i).card ≤ (s.m i)^C
    · obtain ⟨T, hsub, hne, hsize, hprod⟩ :=
        dyadic_regularize (S i) (f i) (card_pos.mp hi.1) (s.large i) hi.2
      exact ⟨T, hsub, fun hn => (hn hi).elim, fun _ _ => ⟨hne, hsize, hprod⟩⟩
    · exact ⟨S i, Subset.refl _, fun _ => rfl, fun hp hb => (hi ⟨hp, hb⟩).elim⟩
  choose T hsub _hdefault hstep using hchoose
  have hTpos : ∀ᶠ i in (s.U : Filter ℕ), 0 < (T i).card := by
    filter_upwards [hs.1, hSbound] with i hi hb
    exact card_pos.mpr (hstep i hi hb).1
  have hTbound : ∀ᶠ i in (s.U : Filter ℕ), (T i).card ≤ (s.m i)^C := by
    filter_upwards [hSbound] with i hb
    exact (card_le_card (hsub i)).trans hb
  obtain ⟨dT, hT⟩ := s.exists_has hTpos hTbound
  have hTd : dT ≤ d := hT.mono hs (Eventually.of_forall fun i => card_le_card (hsub i))
  have hdT : d ≤ dT := by
    have hprod := (dyadicLoss_has_zero s C (Fintype.card ι)).mul hT
    rw [zero_add] at hprod
    apply hs.mono hprod
    filter_upwards [hs.1, hSbound] with i hi hb
    exact (hstep i hi hb).2.1
  have hT' : s.Has (fun i => (T i).card) d := by simpa only [le_antisymm hTd hdT] using hT
  refine ⟨T, hsub, hT', fun j => ?_⟩
  let I (i : ℕ) := ((T i).image (f i j)).card
  let M (i : ℕ) := multiplicity (T i) (f i j)
  have hIpos : ∀ᶠ i in (s.U : Filter ℕ), 0 < I i := by
    filter_upwards [hTpos] with i hi
    exact card_pos.mpr ((card_pos.mp hi).image _)
  have hMpos : ∀ᶠ i in (s.U : Filter ℕ), 0 < M i := by
    filter_upwards [hTpos] with i hi
    exact Nat.pos_of_mul_pos_left (hi.trans_le (card_le_image_mul_multiplicity (T i) (f i j)))
  have hIbound : ∀ᶠ i in (s.U : Filter ℕ), I i ≤ (s.m i)^C := by
    filter_upwards [hTbound] with i hi
    exact card_image_le.trans hi
  have hMbound : ∀ᶠ i in (s.U : Filter ℕ), M i ≤ (s.m i)^C := by
    filter_upwards [hTbound] with i hi
    exact (multiplicity_le_card (T i) (f i j)).trans hi
  obtain ⟨a, ha⟩ := s.exists_has hIpos hIbound
  obtain ⟨e, he⟩ := s.exists_has hMpos hMbound
  have hlower : d ≤ a+e := hT'.mono (ha.mul he)
    (Eventually.of_forall fun i => card_le_image_mul_multiplicity (T i) (f i j))
  have htwo : s.Has (fun i => 2*(S i).card) d := by
    simpa only [zero_add] using (s.const (c := 2) (by decide)).mul hs
  have hupper : a+e ≤ d := by
    apply (ha.mul he).mono htwo
    filter_upwards [hs.1, hSbound] with i hi hb
    exact image_mul_multiplicity_le_of_fibres (T i) (f i j) _ ((hstep i hi hb).2.2 j)
  have heq : e = d-a := by linarith only [hlower, hupper]
  exact ⟨a, ha, heq ▸ he⟩

end Green27.M4.Trail
