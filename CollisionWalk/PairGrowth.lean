import SpotProgram.ColorProfile

/-! The independent profile also handles disjoint rectangles. -/

open Finset Real
open scoped Pointwise
universe u

namespace Green27

variable {G : Type u} [AddCommGroup G]

def PairExits (A : Finset G) (k : ℕ) : Prop :=
  ∀ I J : Finset G, I ⊆ A → J ⊆ A → Disjoint I J →
    I.Nonempty → J.Nonempty → I.card < k → J.card < k →
    ∃ a ∈ I, ∃ b ∈ J, ∃ c ∈ A, ∃ d ∈ A, a+b = c+d ∧
      ¬ ((c ∈ I ∧ d ∈ J) ∨ (d ∈ I ∧ c ∈ J))

theorem PairExits.few {A : Finset G} {k : ℕ} (h : PairExits A k) : FewClosed A k (256*k) := by
  intro P sub ne pk I S Q dis closed
  have meet (i : I) (hi : i ∈ S) : ∃ x ∈ P, x ∈ Q i := by
    obtain ⟨subQ, neQ, small, no⟩ := closed i hi
    exact Finset.not_disjoint_iff.mp (fun d => no (h _ _ sub subQ d ne neQ pk small))
  choose! x hx hq using meet
  have card : S.card ≤ P.card :=
    card_le_card_of_injOn x hx (by
      intro i hi j hj e
      by_contra ne
      exact disjoint_left.mp (dis hi hj ne) (hq i hi) (e ▸ hq j hj))
  exact Nat.mul_le_mul_left _ (card.trans pk.le)

private theorem promoted_start [DecidableEq G] {A : Finset G} (h0 : 0 ∈ A)
    {n : ℕ} (hn : A.card ≤ n) (hn' : n ≤ A.card^2) (D : ℕ) : Net.Start A D n := by
  obtain ⟨_,_,S,⟨p⟩⟩ := Net.start_full h0 D
  refine ⟨hn',hn.trans (Nat.le_self_pow (by decide) _),S,⟨⟨p.P,p.r,p.r_pos,p.sub,
    p.fits.trans hn,p.zero,p.marked,p.span,?_,?_⟩⟩⟩
  · have hs := p.depth
    have hfac := log_natCast_nonneg (Net.factor A.card)
    have logle := log_le_log (Nat.cast_pos.mpr (card_pos.mpr ⟨0,h0⟩)) (Nat.cast_le.mpr hn)
    exact hs.trans (by gcongr)
  · exact p.budget.trans (by gcongr)

theorem pairGrowth :
    ∃ (N : ℕ) (C : ℝ), 0 < C ∧
    ∀ (G : Type u) [AddCommGroup G] [Finite G] [DecidableEq G],
      ∀ A : Finset G, 0 ∈ A → PairExits A (K A.card) → N ≤ A.card →
      ∀ s, 1 ≤ s → s ≤ K A.card → E A s ≤ C * √((s:ℝ) * K A.card) := by
  let C := Color.boundedProfileConstant
  have hC : 0 < C := by have := Color.boundedProfileConstant_ge; linarith
  refine ⟨262144, 64*C,by positivity,?_⟩
  intro G _ _ _ A h0 exits large s hs hsk
  let n := 262144*A.card
  let k := K A.card
  have hn : A.card ≤ n := by dsimp [n]; omega
  have hnn : n ≤ A.card^2 := by rw [sq]; exact Nat.mul_le_mul_right _ large
  have hpos := card_pos.mpr (show A.Nonempty from ⟨0,h0⟩)
  have hk : 0 < k := K_pos hpos
  have root : √(n:ℝ) = 512 * √(A.card:ℝ) := by
    unfold n
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 262144),
      show √(262144:ℝ) = 512 by rw [show (262144:ℝ)=512^2 by norm_num, sqrt_sq (by norm_num)]]
  have lo : 256*k ≤ K n := by
    have low : √(n:ℝ) ≤ (K n:ℝ) := Nat.le_ceil _
    have ku : (k:ℝ) ≤ 2*√(A.card:ℝ) := K_le hpos
    rw [root] at low
    exact_mod_cast (show 256*(k:ℝ) ≤ K n by linarith)
  have hi : (K n:ℝ) ≤ 1024*(k:ℝ) := by
    have high := K_le (hpos.trans_le hn)
    have le : √(A.card:ℝ) ≤ (k:ℝ) := Nat.le_ceil _
    rw [root] at high
    linarith
  have hclosed : FewClosed A k (K n) :=
    fun P sub ne pk I S Q dis cl => (exits.few P sub ne pk S Q dis cl).trans lo
  have fit : A.card ≤ K n*k :=
    (card_le_K_sq A.card).trans (by change k^2 ≤ K n*k; rw [sq]; exact Nat.mul_le_mul_right _ (by omega))
  -- The same fixed coefficient is used for every choice of ambient size.
  have hsg : s ≤ K n := hsk.trans (by omega)
  have bound := Color.bounded_cover_profile h0 (promoted_start h0 hn hnn _) hk hclosed fit s hs hsg
  have shape := Color.shape (s := (s:ℝ)) (t := (K n:ℝ)) (k := (K n:ℝ))
    (Nat.cast_pos.mpr hs) (by exact_mod_cast hsg) le_rfl
  have hk' : (0:ℝ) < K n := Nat.cast_pos.mpr (by omega)
  rw [div_self hk'.ne',log_one,add_zero] at shape
  have prod : (K n:ℝ) * √((s:ℝ)/(K n:ℝ)) = √((s:ℝ)*(K n:ℝ)) := by
    rw [sqrt_div (Nat.cast_nonneg s), sqrt_mul (Nat.cast_nonneg s)]
    have hsqrt : 0 < √(K n:ℝ) := sqrt_pos.mpr hk'
    field_simp
    rw [sq_sqrt hk'.le]
  have cmp := sqrt_le_sqrt (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) s))
  rw [show (s:ℝ)*(1024*(k:ℝ)) = 1024*((s:ℝ)*k) by ring,
    sqrt_mul (by norm_num : (0:ℝ) ≤ 1024),
    show √(1024:ℝ) = 32 by rw [show (1024:ℝ)=32^2 by norm_num, sqrt_sq (by norm_num)]] at cmp
  calc
    _ ≤ C * ((s:ℝ)*(2+log ((K n:ℝ)/s))) := bound.trans_eq (by ring)
    _ ≤ C * ((K n:ℝ)*2*√((s:ℝ)/(K n:ℝ))) := mul_le_mul_of_nonneg_left shape hC.le
    _ = (2*C)*√((s:ℝ)*(K n:ℝ)) := by rw [← prod]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left cmp (by positivity : 0 ≤ 2*C)).trans_eq (by ring)

end Green27
