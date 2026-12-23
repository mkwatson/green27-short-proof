import Nonabelian.Weighted

/-! The quadratic exponent, with absolute constants independent of class. -/
open Finset Real
open scoped Pointwise IsMulCommutative Classical
namespace Green27.Product
open Green27.Weighted.Color
noncomputable section

variable {G : Type} [Group G] [Finite G] [Group.IsNilpotent G]
  {A : Finset G} {n N L : ℕ}

private theorem at_level (ha : Near A n) (ne : A.Nonempty) (h : NUS A)
    (size : A.card ≤ N) (hl : 8 ≤ L) (hl' : exp (2*boundedProfileConstant) ≤ L)
    (big : 8^(2*Green27.Weighted.K N+5) < (Nat.card G).minFac) :
    (Nat.card G).minFac ≤ (L^(Green27.Weighted.K N))^(L+1) := by
  induction n generalizing A with
  | zero =>
    obtain ⟨a,ha'⟩ := ne
    obtain ⟨c,hc,_,_,_,d⟩ := h.repeats _ ha' _ ha'
    exact (d (ha.zero ha' hc)).elim
  | succ n ih =>
    obtain ⟨a,ha'⟩ := ne
    let f := label n a
    have keep : ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A,
        x*y = u*v → f x+f y = f u+f v :=
      fun _ hx _ hy _ hu _ hv => ha.preserve ha' hx hy hu hv
    rcases diagonal_or_fibre A f h keep with rep|⟨D,sub,nd,hd,eq⟩
    · have hz : 0 ∈ A.image f := mem_image.mpr ⟨a,ha',label_self _ _⟩
      obtain ⟨c,_,_,_,_,nz⟩ := rep _ hz _ hz
      have : Nontrivial (Section G n) := ⟨_,_,nz⟩
      let := Fintype.ofFinite (Section G n)
      have large : 1 < Nat.card (Section G n) := by
        rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
      have prime := Nat.minFac_prime large.ne'
      have le := Nat.minFac_le_of_dvd prime.two_le ((Nat.minFac_dvd _).trans (section_dvd G n))
      have fit : A.card ≤ Green27.Weighted.K N*Green27.Weighted.K N := size.trans ((Green27.Weighted.card_le_K_sq N).trans_eq (sq _))
      have corner (U V : Finset G) (nu : U.Nonempty) (nv : V.Nonempty)
          (lu : U.card < Green27.Weighted.K N) (lv : V.card < Green27.Weighted.K N) : Corner U V univ :=
        nilpotent_corner nu nv ((Nat.pow_le_pow_right (by decide : 0 < 8)
          (by omega : U.card+V.card+5 ≤ 2*Green27.Weighted.K N+5)).trans_lt big)
      exact le.trans (weighted_order hz (card_image_le.trans size)
        (mass_of_corner f h fit keep corner) rep hl hl')
    apply ih _ nd hd ((card_le_card sub).trans size)
    exact fun _ hx _ hy => ha.down ha' (sub hx) (sub hy) (eq _ hx _ hy)

/-- Finite form before taking logarithms. -/
theorem nilpotent_order (ne : A.Nonempty) (h : NUS A) (hl : 8 ≤ L)
    (hl' : exp (2*boundedProfileConstant) ≤ L) :
    (Nat.card G).minFac ≤ (L^(Green27.Weighted.K A.card))^(L+1) := by
  by_cases big : 8^(2*Green27.Weighted.K A.card+5) < (Nat.card G).minFac
  · exact at_level (near_top A) ne h le_rfl hl hl' big
  have hk := Green27.Weighted.K_pos (card_pos.mpr ne)
  apply (le_of_not_gt big).trans
  rw [← pow_mul]
  apply (Nat.pow_le_pow_left hl _).trans
  exact Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- The result is uniform over all nilpotency classes. -/
theorem nilpotent_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [Group G] [Finite G] [Group.IsNilpotent G]
      (A : Finset G), A.Nonempty → NUS A →
        c * (log (Nat.card G).minFac)^2 ≤ A.card := by
  let L := ⌈exp (2*boundedProfileConstant)⌉₊ + 8
  have hl : 8 ≤ L := by unfold L; omega
  have hl' : exp (2*boundedProfileConstant) ≤ L :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  let M := ((L+1 : ℕ) : ℝ) * log L
  have hlog : 0 < log L := log_pos (by exact_mod_cast (show 1 < L by omega))
  have hm : 0 < M := by unfold M; positivity
  refine ⟨((2*M)^2)⁻¹,by positivity,?_⟩
  intro G _ _ _ A ne h
  have bound := nilpotent_order ne h hl hl'
  let P := (Nat.card G).minFac
  have hp : (P : ℝ) ≤ ((L:ℝ)^Green27.Weighted.K A.card)^(L+1) := by exact_mod_cast bound
  have logle : log P ≤ 2*M*√(A.card:ℝ) := by
    have e := log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _)) hp
    rw [log_pow,log_pow] at e
    calc
      _ ≤ M * Green27.Weighted.K A.card := e.trans_eq (by unfold M; ring)
      _ ≤ M * (2*√(A.card:ℝ)) :=
        mul_le_mul_of_nonneg_left (Green27.Weighted.K_le (card_pos.mpr ne)) hm.le
      _ = _ := by ring
  have he := pow_le_pow_left₀ (log_natCast_nonneg P) logle 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at he
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2*M)^2)).mpr he

end
end Green27.Product
