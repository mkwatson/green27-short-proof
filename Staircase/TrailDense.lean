import Staircase.TrailModel

open Finset Filter

namespace Green27.M4.Trail

/-- Restricting to a set of at least half the records preserves the regular exponents. -/
theorem Reg.restrict {I : Type} [DecidableEq I] [Fintype I] {W A : ℕ → Type}
    [∀ i, DecidableEq (A i)] {s : Scale} {d : ℝ} {R : Rank I}
    {S T : ∀ i, Finset (W i)} {L : ∀ i, W i → I → A i}
    (h : Reg s S L d R) (hT : ∀ i, T i ⊆ S i)
    (hd : ∀ᶠ i in (s.U : Filter ℕ), (S i).card ≤ 2 * (T i).card) : Reg s T L d R := by
  obtain ⟨C, hC⟩ := exists_nat_gt (d + 1)
  have hpos : ∀ᶠ i in (s.U : Filter ℕ), 0 < (T i).card := by
    filter_upwards [h.1.1, hd] with i hi hdi
    omega
  have hbound : ∀ᶠ i in (s.U : Filter ℕ), (T i).card ≤ (s.m i)^C := by
    filter_upwards [h.1.upper (by norm_num : (0 : ℝ) < 1)] with i hi
    have hbase : (1 : ℝ) ≤ s.m i := by
      exact_mod_cast (show 1 ≤ s.m i from (by decide : 1 ≤ 2).trans (s.large i))
    have hle := hi.trans (Real.rpow_le_rpow_of_exponent_le hbase hC.le)
    rw [Real.rpow_natCast] at hle
    exact (card_le_card (hT i)).trans (by exact_mod_cast hle)
  obtain ⟨e, he⟩ := s.exists_has hpos hbound
  have hed : e ≤ d := he.mono h.1 (Eventually.of_forall fun i => card_le_card (hT i))
  have hde : d ≤ e := by
    simpa only [zero_add] using h.1.mono ((s.const (c := 2) (by decide)).mul he) hd
  have hcard : s.Has (fun i => (T i).card) d := (le_antisymm hed hde) ▸ he
  refine ⟨hcard, fun J => ?_⟩
  let p (i : ℕ) := proj (L i) J
  have hipos : ∀ᶠ i in (s.U : Filter ℕ), 0 < ((T i).image (p i)).card := by
    filter_upwards [hpos] with i hi
    exact card_pos.mpr ((card_pos.mp hi).image _)
  have hmpos : ∀ᶠ i in (s.U : Filter ℕ), 0 < multiplicity (T i) (p i) := by
    filter_upwards [hpos] with i hi
    exact Nat.pos_of_mul_pos_left (hi.trans_le (card_le_image_mul_multiplicity (T i) (p i)))
  obtain ⟨a, ha⟩ := s.exists_has hipos (hbound.mono fun _ hi => card_image_le.trans hi)
  obtain ⟨b, hb⟩ := s.exists_has hmpos
    (hbound.mono fun i hi => (multiplicity_le_card (T i) (p i)).trans hi)
  have hal : a ≤ R.H J := ha.mono (h.2 J).1 (Eventually.of_forall fun i =>
    card_le_card (image_subset_image (hT i)))
  have hbl : b ≤ d - R.H J := hb.mono (h.2 J).2
    (Eventually.of_forall fun i => multiplicity_sub (hT i) (p i))
  have hsum : d ≤ a + b := hcard.mono (ha.mul hb)
    (Eventually.of_forall fun i => card_le_image_mul_multiplicity (T i) (p i))
  have hea : a = R.H J := by linarith
  have heb : b = d - R.H J := by linarith
  exact ⟨hea ▸ ha, heb ▸ hb⟩

/-- An ultrafilter picks one of two covering predicates with a dense fibre. -/
theorem dense_or (s : Scale) {W : ℕ → Type} (S : ∀ i, Finset (W i))
    (p q : ∀ i, W i → Prop)
    (h : ∀ᶠ i in (s.U : Filter ℕ), ∀ w ∈ S i, p i w ∨ q i w) :
    (∃ T : ∀ i, Finset (W i), (∀ i, T i ⊆ S i) ∧
      (∀ᶠ i in (s.U : Filter ℕ), (S i).card ≤ 2 * (T i).card) ∧ ∀ i, ∀ w ∈ T i, p i w) ∨
    (∃ T : ∀ i, Finset (W i), (∀ i, T i ⊆ S i) ∧
      (∀ᶠ i in (s.U : Filter ℕ), (S i).card ≤ 2 * (T i).card) ∧ ∀ i, ∀ w ∈ T i, q i w) := by
  classical
  let P (i : ℕ) := (S i).filter (p i)
  let Q (i : ℕ) := (S i).filter (q i)
  have hpq : ∀ᶠ i in (s.U : Filter ℕ), (S i).card ≤ 2 * (P i).card ∨ (S i).card ≤ 2 * (Q i).card := by
    filter_upwards [h] with i hi
    have hsub : S i ⊆ P i ∪ Q i := by
      intro w hw
      rcases hi w hw with hp | hq
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hw, hp⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw, hq⟩))
    have hn := (card_le_card hsub).trans (card_union_le (P i) (Q i))
    omega
  rcases (Ultrafilter.eventually_or (f := s.U)).mp hpq with hp | hq
  · exact Or.inl ⟨P, fun _ => filter_subset _ _, hp, fun _ _ hw => (mem_filter.mp hw).2⟩
  · exact Or.inr ⟨Q, fun _ => filter_subset _ _, hq, fun _ _ hw => (mem_filter.mp hw).2⟩

end Green27.M4.Trail
