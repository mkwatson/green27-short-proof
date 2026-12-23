import SpotProgram.Slices
import Staircase.M4Iteration
import Staircase.TrailTables
import Staircase.CollisionFour
import Staircase.M4Merge

open Finset Real
open scoped Pointwise

namespace Green27.M4

theorem AtLeast.noUnique {G : Type*} [AddCommGroup G] {A : Finset G} {k : ℕ}
    (h : AtLeast k A) (hk : 2 ≤ k) : NoUniqueSums A := by
  intro a ha b hb
  obtain ⟨x, hx, hs, hd⟩ := h a ha b hb
  let j : Fin k := ⟨0, by omega⟩
  let l : Fin k := ⟨1, by omega⟩
  have hne : j ≠ l := by intro e; have := congrArg Fin.val e; dsimp [j, l] at this; omega
  by_contra! he
  have h' (i : Fin k) := he _ (hx i false) _ (hx i true) (hs i).symm
  apply hd j l hne
  unfold SamePair
  grind

theorem AtLeast.two_le {G : Type*} [AddCommGroup G] {A : Finset G} {k : ℕ}
    (h : AtLeast k A) (hk : 2 ≤ k) (ha : A.Nonempty) : 2 ≤ A.card := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨x, hx, y, hy, _, hne⟩ := h.noUnique hk a ha a ha
  by_contra! hn
  have hsub := card_le_one.mp (show A.card ≤ 1 by omega)
  exact hne (.inl ⟨hsub _ ha _ hx, hsub _ ha _ hy⟩)

end Green27.M4

namespace Green27.M4.Trail
noncomputable section

lemma Classes.partner {G : Type*} [AddCommGroup G] [DecidableEq G] {k N : ℕ}
    {R E : Finset G} (hc : Classes k R E N) (hk : 2 ≤ k) (x : G) (hx : x ∈ R) :
    ∃ y ∈ R, x ≠ y := by
  obtain ⟨_, _, h⟩ := hc
  obtain ⟨u, hu, _, hd⟩ := h x hx x hx
  let j : Fin k := ⟨0, by omega⟩
  let l : Fin k := ⟨1, by omega⟩
  have hne : j ≠ l := by intro e; have := congrArg Fin.val e; dsimp [j, l] at this; omega
  by_contra! hn
  exact hd j l hne (.inl ⟨(hn _ (hu j false)).symm.trans (hn _ (hu l false)),
    (hn _ (hu j true)).symm.trans (hn _ (hu l true))⟩)

private lemma minFac_small {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
    {A : Finset G} (ha : A.Nonempty) (hu : NoUniqueSums A) (hsmall : A.card < 4) :
    log (Nat.card G).minFac ≤ 12 := by
  have alt : ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a+b=u+v ∧ a ≠ u := by
    intro a ha b hb
    obtain ⟨u,hu,v,hv,e,ne⟩ := hu a ha b hb
    exact ⟨u,hu,v,hv,e,fun eq => ne (.inl ⟨eq,add_left_cancel (eq ▸ e)⟩)⟩
  have hbound : (Nat.card G).minFac ≤ A.card^(A.card+1) :=
    by simpa using pascal_order ha ha alt (k := 1) (L := A.card) (by decide) (by simp)
  have h : (Nat.card G).minFac ≤ 81 :=
    hbound.trans ((Nat.pow_le_pow_left (show A.card ≤ 3 by omega) _).trans
      (Nat.pow_le_pow_right (by decide) (show A.card+1 ≤ 4 by omega)))
  exact (log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _)) (show ((Nat.card G).minFac : ℝ) ≤ 81 by exact_mod_cast h)).trans
    (by rw [show (81:ℝ) = 3^4 by norm_num,log_pow]; norm_num; linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)])

/-- The local hypothesis for a uniform bound when the proportion of
representatives merged at a step may decrease with the original size. -/
abbrev TableLaw := ∀ (G : Type) [AddCommGroup G] [DecidableEq G], ℕ → Finset G → Finset G → Prop

def SparseFor (law : TableLaw) (α δ : ℝ) : Prop :=
  ∃ (c : ℕ) (C η : ℝ), 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
    ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (n : ℕ), 4 ≤ n →
      ∀ R E : Finset G, 0 < R.card → R.card ≤ n → 0 ∈ E → E.card ≤ n →
      law G n R E →
      ∃ D X Z : Finset G, D ⊆ R-R ∧ X ⊆ R ∧
        η / (n : ℝ)^δ * R.card ≤ X.card ∧
        (∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x-y ∈ D) ∧
        ball (n^4) D ⊆ Z + ball (n^c) E ∧
        log Z.card ≤ C * (n : ℝ)^α * log (2*n)^2

def SparseTable (k : ℕ) := SparseFor (fun _ _ _ n R E => Classes k R E (n^4))

/-- PROVED. Sparse merging pays for the digit expansion and the number
of iterations with two factors of the inverse gain. -/
theorem iterate_sparse {law : TableLaw} {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (ht : SparseFor law α δ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (G : Type) [AddCommGroup G] [DecidableEq G] (A : Finset G),
      A.Nonempty → 4 ≤ A.card → ∀ x : ℝ,
      (∀ B : Parts A, 32 * (B.H 16 + 1) * log (2*A.card) < x → law G A.card B.R B.E) →
      x ≤ C' * ((A.card : ℝ)^(α+2*δ) * log (2*A.card)^5) := by
  obtain ⟨c, C, η, hC, hη, hη1, step⟩ := ht
  let K0 : ℝ := 2 * ((c : ℝ)+3) / η
  have hK0 : 0 < K0 := by dsimp only [K0]; positivity
  let D : ℝ := (K0+19)^2 * C
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨32*(D+4), by positivity, ?_⟩
  intro G _ _ A ha hn x localLaw
  let n := A.card
  let L : ℝ := log (2*n)
  let budget : ℝ := (n : ℝ)^(α+2*δ) * L^4
  change x ≤ 32*(D+4) * ((n:ℝ)^(α+2*δ)*L^5)
  rw [show 32*(D+4) * ((n:ℝ)^(α+2*δ)*L^5) = 32*((D+4)*budget)*L by unfold budget; ring]
  have hn2 : 2 ≤ n := by unfold n; omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hL1 : 1 ≤ L := log_two_mul hn2
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hbudget : 1 ≤ budget := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hn1 (by positivity)) (one_le_pow₀ hL1)
  by_contra! hbig
  let U : ℝ := (n : ℝ)^δ
  have hU1 : 1 ≤ U := Real.one_le_rpow hn1 hδ.le
  have hU : 0 < U := zero_lt_one.trans_le hU1
  let rate : ℝ := η / U
  have hrate : 0 < rate := div_pos hη hU
  have hrate1 : rate ≤ 1 := (div_le_iff₀ hU).mpr (by simpa using hη1.trans hU1)
  let q : ℝ := 1-rate/2
  have hq : 0 < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  let K : ℝ := K0 * U
  have hK : 0 < K := mul_pos hK0 hU
  have hlogq : rate/2 ≤ -log q := by
    have he : q - 1 = -(rate/2) := by dsimp only [q]; ring
    linarith only [log_le_sub_one_of_pos hq, he]
  have hscale : ((c+2 : ℕ) : ℝ) + 1 ≤ K * -log q := calc
    _ = K * (rate/2) := by
      dsimp only [K, K0, rate]
      push_cast
      field_simp [hη.ne', hU.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlogq hK.le
  let P : ℝ := (K+19) * C * (n : ℝ)^α * L^3
  have hP : 0 < P := by dsimp only [P]; positivity
  have hKbound : K + 19 ≤ (K0+19) * U := by
    dsimp only [K]
    nlinarith only [hU1]
  have htotal : P * (scale K n : ℝ) ≤ D * budget := calc
    _ ≤ P * ((K+19) * L) := mul_le_mul_of_nonneg_left
      ((by linarith : (scale K n : ℝ) ≤ (scale K n : ℝ)+2).trans
        (scale_bound hK hn2 (by omega) le_rfl)) hP.le
    _ = (K+19)^2 * C * (n : ℝ)^α * L^4 := by dsimp only [P]; ring
    _ ≤ ((K0+19)*U)^2 * C * (n : ℝ)^α * L^4 := by gcongr
    _ = D * budget := by
      have hUpow : U^2 = (n : ℝ)^(2*δ) := by
        dsimp only [U]
        rw [pow_two, ← Real.rpow_add hn0, two_mul]
      rw [mul_pow, hUpow]
      dsimp only [D, budget]
      rw [Real.rpow_add hn0]
      ring
  let Good (B : Parts A) :=
    B.H (scale K B.R.card) + P * (scale K B.R.card : ℝ) ≤ P * (scale K n : ℝ)
  have hgood : Good (partsInit ha) := by
    unfold Good
    rw [partsInit_zero, zero_add]
    exact le_rfl
  let Fits (m : ℕ) := ∃ B : Parts A, Good B ∧ B.R.card = m
  classical
  have hex : ∃ m, Fits m := ⟨_, _, hgood, rfl⟩
  obtain ⟨B, hB, hmin⟩ := Nat.find_spec hex
  unfold Good at hB
  have hpos := B.pos ha
  have hR : B.R.card ≤ n := card_le_card B.sub
  have h16 : B.H 16 ≤ D * budget := by
    have hm := B.H_mono hn (show 16 ≤ scale K B.R.card by unfold scale; omega)
    have hp0 := mul_nonneg hP.le (Nat.cast_nonneg (scale K B.R.card))
    linarith only [hm, hp0, hB, htotal]
  have hmid : 32*(B.H 16 + 1)*L < x := by
    apply lt_of_le_of_lt _ hbig
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by norm_num)) hL.le
  obtain ⟨D', X, Z, hd, hx, hsize, htouch, hcov, hlog⟩ :=
    step G n hn B.R B.E hpos hR B.zero B.size (localLaw B hmid)
  obtain ⟨V, hv, hcard, hdom⟩ := dominate hx htouch
  obtain ⟨B', hr, he⟩ := new_parts B ha hv hdom
  have hdec : (B'.R.card : ℝ) ≤ q * B.R.card := by
    have hcard' : (V.card : ℝ)*2 + X.card ≤ (B.R.card : ℝ)*2 := by exact_mod_cast hcard
    have hsize' : rate * (B.R.card : ℝ) ≤ X.card := hsize
    have hrq : q * (B.R.card : ℝ) = B.R.card - rate * B.R.card / 2 := by
      dsimp only [q]
      ring
    rw [hr, hrq]
    linarith only [hcard', hsize']
  have hlt : B'.R.card < B.R.card := Nat.cast_lt (α := ℝ) |>.mp
    (hdec.trans_lt (mul_lt_of_lt_one_left (Nat.cast_pos.mpr hpos) hq1))
  apply Nat.find_min hex (show B'.R.card < Nat.find hex by omega)
  refine ⟨B', ?_, rfl⟩
  let a := scale K B'.R.card
  have hpos' := B'.pos ha
  have hdrop : a + (c+2) ≤ scale K B.R.card := scale_drop hK hq hscale hpos' hdec
  have hmono := B.H_mono hn hdrop
  have hd' : D'.card ≤ n^2 := by
    rw [sq]
    exact (card_le_card hd).trans (card_sub_le.trans (Nat.mul_le_mul hR hR))
  have hstep : B'.H a ≤ B.H (a+(c+2)) + ((a : ℝ)+1) * log Z.card :=
    digit_cost hn hd' hcov he a
  have ha' : (a : ℝ) + 2 ≤ (K+19) * L := scale_bound hK hn2 hpos' (card_le_card B'.sub)
  have hpay : ((a : ℝ)+1) * log Z.card ≤ P := calc
    _ ≤ ((K+19)*L) * (C * (n : ℝ)^α * L^2) := mul_le_mul
      (by linarith only [ha']) hlog (log_natCast_nonneg _) (by positivity)
    _ = _ := by dsimp only [P]; ring
  have hcastdrop : (a : ℝ) + 1 ≤ (scale K B.R.card : ℝ) := by
    exact_mod_cast (show a+1 ≤ scale K B.R.card by omega)
  have hspend := mul_le_mul_of_nonneg_left hcastdrop hP.le
  rw [mul_add, mul_one] at hspend
  change B'.H a + P * (a : ℝ) ≤ P * (scale K n : ℝ)
  linarith only [hB, hmono, hstep, hpay, hspend]

theorem group_of_sparse_table {k : ℕ} {α δ : ℝ} (hk : 2 ≤ k) (hα : 0 < α) (hδ : 0 < δ)
    (ht : SparseTable k α δ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Finite G] (A : Finset G),
      A.Nonempty → AtLeast k A →
      log (Nat.card G).minFac ≤ C' * ((A.card : ℝ)^(α+2*δ) * log (2*A.card)^5) := by
  obtain ⟨C, hC, step⟩ := iterate_sparse hα hδ ht
  refine ⟨C + 12, by positivity, ?_⟩
  intro G _ _ _ A ha hA
  have hcard := hA.two_le hk ha
  have hlog := log_two_mul hcard
  by_cases hn : 4 ≤ A.card
  · exact (step G A ha hn _ (fun B => B.classes hA hn)).trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (zero_le_one.trans hlog) _)))
  have hsmall := minFac_small ha (hA.noUnique hk) (by omega)
  have hbase : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card by omega)
  have hone : (1 : ℝ) ≤ (A.card : ℝ)^(α+2*δ) * log (2*A.card)^5 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hbase (by positivity))
      (one_le_pow₀ (log_two_mul hcard))
  exact hsmall.trans ((show (12 : ℝ) ≤ C + 12 by linarith).trans
    (le_mul_of_one_le_right (by positivity) hone))

end
end Green27.M4.Trail
