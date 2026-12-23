import Staircase.TrailSquare

/-! PROVED. Squares of near-minimal expansions force a repeated matched peak. -/

namespace Green27.M4.Trail
open Finset

private theorem matched_empty {V ι : Type*} [DecidableEq V] [DecidableEq ι]
    (r : Rank V) (L : ι → V) {b e : ℝ} (M : Finset V) (z : V)
    (he : 0 ≤ e) (hL : ∀ J : Finset ι, r.H (J.image L) = J.card)
    (hupper : ∀ J, score r L b {z} J ≤ 2 * e) :
    Matched r L b e M ∅ z := by
  constructor
  · simpa [Rank.info, r.empty] using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10) he)
  · intro J _
    have h := hupper J
    unfold score at h
    rw [r.info_symm, r.info_eq, hL] at h
    simp only [image_empty, empty_union]
    linarith only [h, he]

theorem impossible_of_squares {h k : ℕ} {s : Scale} {T : ℕ → GroupTable k} {b ε : ℝ}
    (hk : 2 ≤ k) (hc : Nat.choose (2 * h - 2) (h - 1) < 2 * k)
    (hb : 0 < b) (hh : 1 < b * h) (he : 0 < ε) (hes : 4 * ε < b)
    (h0 : Nonempty (Expansion s T)) (sq : ∀ E : Expansion s T, Nonempty (Square E))
    (norepeat : ∀ (E : Expansion s T) (Q : Square E), Q.Excludes b ε) : False := by
  classical
  letI : Nonempty (Expansion s T) := h0
  have hfloor (E : Expansion s T) : ε ≤ E.peak b := by
    by_contra! hlow
    obtain ⟨Q⟩ := sq E
    have hmatched (j : Fin k) (u : Bool) : Matched Q.F.r Q.p b ε Q.M ∅ (Q.x j u) := by
      apply matched_empty Q.F.r Q.p Q.M (Q.x j u) he.le Q.full
      intro J
      have hsub : {Q.x j u} ⊆ Q.M := singleton_subset_iff.mpr (Q.mem j u)
      exact (score_mono Q.F.r Q.p b hsub J).trans ((Q.ceiling b J).trans (by linarith))
    let j : Fin k := ⟨0, by omega⟩
    let l : Fin k := ⟨1, by omega⟩
    have hjl : j ≠ l := by
      intro hjl
      have hval : (0 : ℕ) = 1 := congrArg Fin.val hjl
      omega
    exact norepeat E Q ε he.le le_rfl j l false false ∅ ∅ hjl
      (hmatched j false) (hmatched l false) (hmatched j true) (hmatched l true)
  have hbelow : BddBelow (Set.range (fun E : Expansion s T => E.peak b)) := by
    refine ⟨ε, ?_⟩
    rintro _ ⟨E, rfl⟩
    exact hfloor E
  obtain ⟨f, hf, _, d, hd, hdh, hnear, δ, hδ, hstable⟩ :=
    near_minimal_peak_size (h := h) (fun E : Expansion s T => E.points b) (fun E => E.peak b)
      he hfloor (fun E => E.peak_attained b) (fun E => (E.empty_points b).le)
      (fun E J hJ => E.few b hb hh J hJ)
  let e := min ε (δ / 4)
  have hepos : 0 < e := lt_min he (by linarith)
  have heε : e ≤ ε := min_le_left _ _
  have heδ : 4 * e ≤ δ := by
    have htol : e ≤ δ / 4 := min_le_right _ _
    linarith only [htol]
  have hegap : 4 * e < b := by linarith only [heε, hes]
  obtain ⟨E, J, hJ, hEpeak, hEpoint⟩ := hnear e hepos
  obtain ⟨Q⟩ := sq E
  obtain ⟨B, hB, hBscore⟩ := Q.lift b J
  have hBcard : B.card = 2 * d := by rwa [hJ] at hB
  have hG (U : Finset (Bool × E.P)) : score Q.F.r Q.p b Q.M U ≤ 2 * f + 2 * e :=
    (Q.ceiling b U).trans (by linarith only [hEpeak])
  have hGB : 2 * f - 2 * e ≤ score Q.F.r Q.p b Q.M B := by
    rw [hBscore]
    linarith only [hEpoint]
  have hwitness (j : Fin k) (u : Bool) : ∃ U, f ≤ score Q.F.r Q.p b {Q.x j u} U := by
    have hbest : f ≤ (Q.output j u).peak b := by
      rw [hf]
      exact csInf_le hbelow ⟨Q.output j u, rfl⟩
    obtain ⟨U, hU⟩ := (Q.output j u).peak_attained b
    exact ⟨U, hbest.trans_eq hU.symm⟩
  have hlarge (j : Fin k) (u : Bool)
      (hupper : ∀ U, score Q.F.r Q.p b {Q.x j u} U ≤ f + 2 * e)
      (U : Finset (Bool × E.P)) (hU : f - 4 * e ≤ score Q.F.r Q.p b {Q.x j u} U) :
      d ≤ U.card := by
    apply hstable (Q.output j u) U
    · obtain ⟨W, hW⟩ := (Q.output j u).peak_attained b
      have hscore := hupper W
      change (Q.output j u).points b W ≤ f + 2 * e at hscore
      rw [hW] at hscore
      linarith only [hscore, heδ, hepos]
    · change f - δ ≤ score Q.F.r Q.p b {Q.x j u} U
      linarith only [hU, heδ]
  obtain ⟨j, l, p, q, U, W, hjl, _, _, _, _, hjU, hlU, hjW, hlW⟩ :=
    matching_peak Q.F.r Q.p hd hBcard (central_choose_lt_of_lt hdh hc) hepos.le hegap
      Q.x Q.mem Q.indep Q.full hG hGB hwitness hlarge
  exact norepeat E Q e hepos.le heε j l p q U W hjl hjU hlU hjW hlW

end Green27.M4.Trail
