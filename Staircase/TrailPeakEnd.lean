import Staircase.TrailPeak
import Staircase.TrailScore

/-! PROVED. Matching peak positions give both bounds needed for cancellation. -/

namespace Green27.M4.Trail
open Finset

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

/-- The common positions carry almost as much information about a label
as about the row. Remaining positions retain conditional rank. -/
structure Matched (r : Rank V) (L : ι → V) (b e : ℝ) (M : Finset V)
    (S : Finset ι) (z : V) : Prop where
  informationLoss : r.info M (S.image L) - r.info {z} (S.image L) ≤ 10 * e
  conditionalRank : ∀ J : Finset ι, Disjoint J S →
    (1 - b) * (J.card : ℝ) - 6 * e ≤ r.cond (J.image L) (S.image L ∪ {z})

theorem matching_peak (r : Rank V) (L : ι → V) {b e f : ℝ} {k d : ℕ}
    {M : Finset V} {B : Finset ι} (hd : 0 < d) (hB : B.card = 2 * d)
    (hcount : Nat.choose (2 * d) d < 2 * k) (he : 0 ≤ e) (heb : 4 * e < b)
    (x : Fin k → Bool → V) (hx : ∀ j u, x j u ∈ M)
    (hind : ∀ j, r.info {x j false} {x j true} = 0)
    (hL : ∀ J : Finset ι, r.H (J.image L) = J.card)
    (hG : ∀ U, score r L b M U ≤ 2 * f + 2 * e)
    (hGB : 2 * f - 2 * e ≤ score r L b M B)
    (hwitness : ∀ j u, ∃ S, f ≤ score r L b {x j u} S)
    (hlarge : ∀ j u, (∀ J, score r L b {x j u} J ≤ f + 2 * e) →
      ∀ S, f - 4 * e ≤ score r L b {x j u} S → d ≤ S.card) :
    ∃ (j l : Fin k) (p q : Bool) (S T : Finset ι), j ≠ l ∧ Disjoint S T ∧
      S ∪ T = B ∧ S.card = d ∧ T.card = d ∧
      Matched r L b e M S (x j p) ∧ Matched r L b e M S (x l q) ∧
      Matched r L b e M T (x j (!p)) ∧ Matched r L b e M T (x l (!q)) := by
  let g (j : Fin k) (u : Bool) := score r L b {x j u}
  let G := score r L b M
  have hsub (j : Fin k) (u : Bool) : {x j u} ⊆ M := singleton_subset_iff.mpr (hx j u)
  have hpair (j : Fin k) (S T : Finset ι) :
      g j false S + g j true T + b * ((S ∩ T).card : ℝ) ≤ G (S ∪ T) :=
    score_pair r L b (hind j) (union_subset (hsub j false) (hsub j true)) S T
  have hclip (j : Fin k) (u : Bool) (S : Finset ι) :
      g j u S - g j u (S ∩ B) ≤ G (S ∪ B) - G B :=
    score_clip r L b hL (hsub j u) S B
  have hupper : ∀ j u S, g j u S ≤ f + 2 * e :=
    peak_score_upper (G := G) (g := g) (by linarith) hG hpair hwitness
  have hlarge' (j : Fin k) (u : Bool) (S : Finset ι) :
      f - 4 * e ≤ g j u S → d ≤ S.card := hlarge j u (hupper j u) S
  obtain ⟨j, l, p, q, S, T, hjl, hdis, hST, hScard, hTcard, hjS, hjT, hlS, hlT⟩ :=
    repeated_peak_halves (G := G) (g := g) hd hB hcount he heb hG hGB hpair hclip hwitness hlarge'
  have hdom (a : Fin k) (u : Bool) (J : Finset ι) : g a u J ≤ G J :=
    score_mono r L b (hsub a u) J
  obtain ⟨_, hGS, _, hGT⟩ :=
    peak_row_score_bounds (G := G) (g := g) hjS hjT hdom hdis
      (fun U W hUW => score_disjoint_add r L b hL M hUW) (hG (S ∪ T))
  have hmatch (U : Finset ι) (hGU : G U ≤ f + 6 * e) (a : Fin k) (u : Bool)
      (hscore : f - 4 * e ≤ g a u U) : Matched r L b e M U (x a u) := by
    refine ⟨?_, ?_⟩
    · change f - 4 * e ≤ score r L b {x a u} U at hscore
      change score r L b M U ≤ f + 6 * e at hGU
      unfold score at hGU hscore
      linarith only [hGU, hscore]
    · intro J hJU
      have hinc := score_union_increment r L b hL {x a u} hJU
      have hbound := hupper a u (J ∪ U)
      change score r L b {x a u} (J ∪ U) ≤ f + 2 * e at hbound
      change f - 4 * e ≤ score r L b {x a u} U at hscore
      linarith only [hinc, hbound, hscore]
  exact ⟨j, l, p, q, S, T, hjl, hdis, hST, hScard, hTcard,
    hmatch S hGS j p hjS, hmatch S hGS l q hlS, hmatch T hGT j (!p) hjT, hmatch T hGT l (!q) hlT⟩

private theorem central_choose_mono : Monotone (fun d : ℕ => Nat.choose (2 * d) d) := by
  intro d n hdn
  induction n, hdn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    apply ih.trans
    have h := Nat.choose_le_choose n (show 2 * n ≤ 2 * n + 1 by omega)
    change Nat.choose (2 * n) n ≤ Nat.choose (2 * (n + 1)) (n + 1)
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.choose_succ_succ]
    omega

theorem central_choose_lt_of_lt {d h k : ℕ} (hdh : d < h)
    (hcount : Nat.choose (2 * h - 2) (h - 1) < 2 * k) :
    Nat.choose (2 * d) d < 2 * k := by
  have hchoose := central_choose_mono (show d ≤ h - 1 by omega)
  change Nat.choose (2 * d) d ≤ Nat.choose (2 * (h - 1)) (h - 1) at hchoose
  rw [show 2 * (h - 1) = 2 * h - 2 by omega] at hchoose
  exact hchoose.trans_lt hcount

end Green27.M4.Trail
