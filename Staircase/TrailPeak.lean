import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! PROVED. Finite score estimates and a repeated partition at a peak. -/

namespace Green27.M4.Trail
open Finset

variable {ι : Type*} [DecidableEq ι] {k d : ℕ} {f e b : ℝ}
variable {G : Finset ι → ℝ} {g : Fin k → Bool → Finset ι → ℝ}

theorem peak_score_upper (hb : 0 ≤ b) (hG : ∀ U, G U ≤ 2 * f + 2 * e)
    (hpair : ∀ j S T, g j false S + g j true T + b * ((S ∩ T).card : ℝ) ≤ G (S ∪ T))
    (hwitness : ∀ j t, ∃ U, f ≤ g j t U) :
    ∀ j t U, g j t U ≤ f + 2 * e := by
  intro j t U
  cases t
  · obtain ⟨V, hV⟩ := hwitness j true
    have hcost : 0 ≤ b * ((U ∩ V).card : ℝ) := mul_nonneg hb (Nat.cast_nonneg _)
    linarith [hpair j U V, hG (U ∪ V)]
  · obtain ⟨V, hV⟩ := hwitness j false
    have hcost : 0 ≤ b * ((V ∩ U).card : ℝ) := mul_nonneg hb (Nat.cast_nonneg _)
    linarith [hpair j V U, hG (V ∪ U)]

private theorem repeated_halves {B : Finset ι} (hd : 0 < d) (hB : B.card = 2 * d)
    (hcount : Nat.choose (2 * d) d < 2 * k)
    (P : Fin k → Bool → Finset ι) (hsub : ∀ j t, P j t ⊆ B)
    (hcard : ∀ j t, (P j t).card = d)
    (hdisj : ∀ j, Disjoint (P j false) (P j true))
    (hunion : ∀ j, P j false ∪ P j true = B) :
    ∃ (j l : Fin k) (u v : Bool), j ≠ l ∧ P j u = P l v ∧ P j (!u) = P l (!v) := by
  classical
  have hside (j : Fin k) : P j false ≠ P j true := by
    intro he
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (P j false).card by rwa [hcard])
    have hi' : i ∈ P j true := by rwa [← he]
    exact disjoint_left.mp (hdisj j) hi hi'
  have hother (j : Fin k) (t : Bool) : P j (!t) = B \ P j t := by
    have hdj : Disjoint (P j t) (P j (!t)) := by
      cases t
      · exact hdisj j
      · exact (hdisj j).symm
    have hu : P j t ∪ P j (!t) = B := by
      cases t
      · exact hunion j
      · exact (union_comm _ _).trans (hunion j)
    ext i
    constructor
    · intro hi
      exact mem_sdiff.mpr ⟨hsub j (!t) hi, fun hi' => disjoint_left.mp hdj hi' hi⟩
    · intro hi
      obtain ⟨hiB, hin⟩ := mem_sdiff.mp hi
      rw [← hu] at hiB
      exact (mem_union.mp hiB).resolve_left hin
  let assign (z : Fin k × Bool) : ↥(B.powersetCard d) :=
    ⟨P z.1 z.2, mem_powersetCard.mpr ⟨hsub z.1 z.2, hcard z.1 z.2⟩⟩
  by_contra hne
  have hinj : Function.Injective assign := by
    rintro ⟨j, u⟩ ⟨l, v⟩ he
    have hfirst : P j u = P l v := congrArg Subtype.val he
    have hjl : j = l := by
      by_contra hn
      apply hne
      exact ⟨j, l, u, v, hn, hfirst, by rw [hother, hother, hfirst]⟩
    subst l
    cases u <;> cases v
    · rfl
    · exact False.elim (hside j hfirst)
    · exact False.elim (hside j hfirst.symm)
    · rfl
  apply (not_le_of_gt hcount)
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_coe,
    card_powersetCard, hB, Nat.mul_comm k 2] using Fintype.card_le_of_injective assign hinj

theorem repeated_peak_halves {B : Finset ι} (hd : 0 < d) (hB : B.card = 2 * d)
    (hcount : Nat.choose (2 * d) d < 2 * k) (he : 0 ≤ e) (hb : 4 * e < b)
    (hG : ∀ U, G U ≤ 2 * f + 2 * e) (hGB : 2 * f - 2 * e ≤ G B)
    (hpair : ∀ j S T, g j false S + g j true T + b * ((S ∩ T).card : ℝ) ≤ G (S ∪ T))
    (hclip : ∀ j t U, g j t U - g j t (U ∩ B) ≤ G (U ∪ B) - G B)
    (hwitness : ∀ j t, ∃ U, f ≤ g j t U)
    (hlarge : ∀ j t U, f - 4 * e ≤ g j t U → d ≤ U.card) :
    ∃ (j l : Fin k) (u v : Bool) (S T : Finset ι), j ≠ l ∧
      Disjoint S T ∧ S ∪ T = B ∧ S.card = d ∧ T.card = d ∧
      f - 4 * e ≤ g j u S ∧ f - 4 * e ≤ g j (!u) T ∧
      f - 4 * e ≤ g l v S ∧ f - 4 * e ≤ g l (!v) T := by
  classical
  choose W hW using hwitness
  have hWdisj (j : Fin k) : Disjoint (W j false) (W j true) := by
    apply disjoint_left.mpr
    intro i hi hi'
    have hc : 1 ≤ (W j false ∩ W j true).card :=
      card_pos.mpr ⟨i, mem_inter.mpr ⟨hi, hi'⟩⟩
    have hc' : (1 : ℝ) ≤ ↑(W j false ∩ W j true).card := by exact_mod_cast hc
    have hcost := mul_le_mul_of_nonneg_left hc' (show 0 ≤ b by linarith)
    rw [mul_one] at hcost
    linarith [hW j false, hW j true, hpair j (W j false) (W j true),
      hG (W j false ∪ W j true)]
  let P (j : Fin k) (t : Bool) := W j t ∩ B
  have hsub (j : Fin k) (t : Bool) : P j t ⊆ B := inter_subset_right
  have hscore (j : Fin k) (t : Bool) : f - 4 * e ≤ g j t (P j t) := by
    dsimp [P]
    linarith [hW j t, hclip j t (W j t), hG (W j t ∪ B)]
  have hsize (j : Fin k) (t : Bool) : d ≤ (P j t).card := hlarge j t _ (hscore j t)
  have hdisj (j : Fin k) : Disjoint (P j false) (P j true) :=
    (hWdisj j).mono inter_subset_left inter_subset_left
  have hunion_sub (j : Fin k) : P j false ∪ P j true ⊆ B :=
    union_subset (hsub j false) (hsub j true)
  have hunion_card (j : Fin k) :
      (P j false ∪ P j true).card = (P j false).card + (P j true).card :=
    card_union_of_disjoint (hdisj j)
  have hunion (j : Fin k) : P j false ∪ P j true = B := by
    apply eq_of_subset_of_card_le (hunion_sub j)
    rw [hunion_card, hB]
    have hf := hsize j false
    have ht := hsize j true
    omega
  have hcard (j : Fin k) (t : Bool) : (P j t).card = d := by
    have hc := hunion_card j
    rw [hunion, hB] at hc
    have hf := hsize j false
    have ht := hsize j true
    cases t <;> omega
  obtain ⟨j, l, u, v, hjl, hS, hT⟩ := repeated_halves hd hB hcount P hsub hcard hdisj hunion
  refine ⟨j, l, u, v, P j u, P j (!u), hjl, ?_, ?_, hcard j u, hcard j (!u),
    hscore j u, hscore j (!u), ?_, ?_⟩
  · cases u
    · exact hdisj j
    · exact (hdisj j).symm
  · cases u
    · exact hunion j
    · exact (union_comm _ _).trans (hunion j)
  · rw [hS]
    exact hscore l v
  · rw [hT]
    exact hscore l (!v)

theorem peak_row_score_bounds {S T : Finset ι} {j : Fin k} {u : Bool}
    (hS : f - 4 * e ≤ g j u S) (hT : f - 4 * e ≤ g j (!u) T)
    (hdominates : ∀ j t U, g j t U ≤ G U) (hdisj : Disjoint S T)
    (hadd : ∀ U V, Disjoint U V → G U + G V ≤ G (U ∪ V))
    (hG : G (S ∪ T) ≤ 2 * f + 2 * e) :
    f - 4 * e ≤ G S ∧ G S ≤ f + 6 * e ∧ f - 4 * e ≤ G T ∧ G T ≤ f + 6 * e := by
  have hSl := hS.trans (hdominates j u S)
  have hTl := hT.trans (hdominates j (!u) T)
  have hsum := (hadd S T hdisj).trans hG
  exact ⟨hSl, by linarith, hTl, by linarith⟩

private theorem one_size_arbitrarily_close {P : ℕ → ℝ → Prop}
    (hmono : ∀ {n x y}, x ≤ y → P n x → P n y) {N : ℕ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ n, n < N ∧ P n ε) :
    ∃ n, n < N ∧ ∀ ε : ℝ, 0 < ε → P n ε := by
  classical
  induction N with
  | zero =>
    obtain ⟨_, hn, _⟩ := h 1 zero_lt_one
    exact (Nat.not_lt_zero _ hn).elim
  | succ N ih =>
    by_cases hN : ∀ ε : ℝ, 0 < ε → P N ε
    · exact ⟨N, Nat.lt_succ_self N, hN⟩
    · push_neg at hN
      obtain ⟨δ, hδ, hfail⟩ := hN
      have h' (ε : ℝ) (hε : 0 < ε) : ∃ n, n < N ∧ P n ε := by
        obtain ⟨n, hn, hP⟩ := h (min ε δ) (lt_min hε hδ)
        have hne : n ≠ N := by
          intro heq
          subst n
          exact hfail (hmono (min_le_right _ _) hP)
        exact ⟨n, by omega, hmono (min_le_left _ _) hP⟩
      obtain ⟨n, hn, hclose⟩ := ih h'
      exact ⟨n, hn.trans (Nat.lt_succ_self N), hclose⟩

/-- The infimum of the expansion maxima is positive. The least size of a
subset that approaches the infimum along near-minimal records gives a
uniform lower bound on subset size at some sufficiently small error. -/
theorem near_minimal_peak_size {Index : Type*} [Nonempty Index] {τ : Index → Type*}
    {h : ℕ} {c : ℝ} (score : (i : Index) → Finset (τ i) → ℝ) (peak : Index → ℝ)
    (hc : 0 < c) (hminimum : ∀ i, c ≤ peak i)
    (hmaximum : ∀ i, ∃ S, score i S = peak i) (hempty : ∀ i, score i ∅ ≤ 0)
    (hlarge : ∀ i S, 0 < score i S → S.card < h) :
    ∃ f : ℝ, f = sInf (Set.range peak) ∧ 0 < f ∧
      ∃ d, 0 < d ∧ d < h ∧
        (∀ ε : ℝ, 0 < ε → ∃ (i : Index) (S : Finset (τ i)),
          S.card = d ∧ peak i ≤ f + ε ∧ f - ε ≤ score i S) ∧
        ∃ δ : ℝ, 0 < δ ∧ ∀ (i : Index) (S : Finset (τ i)),
          peak i ≤ f + δ → f - δ ≤ score i S → d ≤ S.card := by
  classical
  let f := sInf (Set.range peak)
  have hnon : (Set.range peak).Nonempty := Set.range_nonempty peak
  have hc' : ∀ y ∈ Set.range peak, c ≤ y := by
    rintro _ ⟨i, rfl⟩
    exact hminimum i
  have hbelow : BddBelow (Set.range peak) := ⟨c, hc'⟩
  have hf : 0 < f := hc.trans_le (le_csInf hnon hc')
  have hclose (ε : ℝ) (hε : 0 < ε) : ∃ i, peak i ≤ f + ε := by
    by_contra hn
    have hlower : ∀ y ∈ Set.range peak, f + ε ≤ y := by
      rintro _ ⟨i, rfl⟩
      exact le_of_not_ge (fun hi => hn ⟨i, hi⟩)
    have hh : f + ε ≤ f := le_csInf hnon hlower
    linarith
  let C (n : ℕ) (ε : ℝ) : Prop :=
    ∃ (i : Index) (S : Finset (τ i)), S.card = n ∧ peak i ≤ f + ε ∧ f - ε ≤ score i S
  have hmono {n : ℕ} {x y : ℝ} (hxy : x ≤ y) : C n x → C n y := by
    rintro ⟨i, S, hcard, hp, hs⟩
    exact ⟨i, S, hcard, by linarith, by linarith⟩
  have hnear (ε : ℝ) (hε : 0 < ε) : ∃ n, n < h ∧ C n ε := by
    obtain ⟨i, hp⟩ := hclose ε hε
    obtain ⟨S, hs⟩ := hmaximum i
    have hfS : f ≤ score i S := by
      rw [hs]
      exact csInf_le hbelow ⟨i, rfl⟩
    exact ⟨S.card, hlarge i S (hf.trans_le hfS), i, S, rfl, hp, by linarith⟩
  have hex := one_size_arbitrarily_close (P := C) (N := h) hmono hnear
  let d := Nat.find hex
  obtain ⟨hdh, hdclose⟩ := Nat.find_spec hex
  change d < h at hdh
  change ∀ ε : ℝ, 0 < ε → C d ε at hdclose
  have hd : 0 < d := by
    by_contra hn
    have hd0 : d = 0 := by omega
    obtain ⟨i, S, hcard, _, hs⟩ := hdclose (f / 2) (by linarith)
    have hS : S = ∅ := card_eq_zero.mp (hcard.trans hd0)
    rw [hS] at hs
    linarith [hempty i]
  refine ⟨f, rfl, hf, d, hd, hdh, hdclose, ?_⟩
  by_contra hbad
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ n, n < d ∧ C n ε := by
    by_contra hn
    apply hbad
    refine ⟨ε, hε, ?_⟩
    intro i S hi hs
    by_contra hcard
    exact hn ⟨S.card, lt_of_not_ge hcard, i, S, rfl, hi, hs⟩
  obtain ⟨n, hnd, hnclose⟩ := one_size_arbitrarily_close (P := C) (N := d) hmono hsmall
  exact Nat.find_min hex hnd ⟨hnd.trans hdh, hnclose⟩

end Green27.M4.Trail
