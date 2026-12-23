module

public import SpotProgram.PairWeights.Peak
public import SpotProgram.PairWeights.GrowthDual
public import SpotProgram.PairWeights.Alternative

@[expose] public section

open Green27 (NoUniqueSums m)

/-! Eliminate the finite separating potential. All constants and the
checker are the same as in the original pair-weight certificate. -/
namespace Green27.PairWeights.Balance
open Real Finset Green27.PairWeights.Dual
open scoped Pointwise

universe u
variable {I : Type u} [Fintype I] [DecidableEq I] {T : Table I}

noncomputable def scale : ℕ := ⌈exp (2 * Color.boundedProfileConstant)⌉₊
noncomputable def base : ℕ := scale ^ (scale+1)

theorem scale_ge : 8 ≤ scale := by
  have h : exp (2*Color.boundedProfileConstant) ≤ (scale:ℝ) := Nat.le_ceil _
  have hs : (8:ℝ) ≤ scale := by
    linarith only [h,Color.boundedProfileConstant_ge,add_one_le_exp (2*Color.boundedProfileConstant)]
  exact_mod_cast hs

theorem base_gt_one : 1 < base :=
  (show 1 < scale by have := scale_ge; omega).trans_le (Nat.le_self_pow (Nat.succ_ne_zero _) _)

/-- In the absence of a small closed rectangle the peak estimate
pays for the one sumset needed in the Pascal argument. -/
private theorem pay {G : Type u} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    (hn : A.Nonempty) (he : Escapes A (K A.card)) :
    (K A.card • A).card ≤ cap scale A.card := by
  have hp : 0 < ((K A.card • A).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul hn))
  have h : ((K A.card • A).card : ℝ) ≤ (scale : ℝ) ^ K A.card := by
    calc
      _ = exp (E A (K A.card)) := (exp_log hp).symm
      _ ≤ exp (2 * Color.boundedProfileConstant * K A.card) :=
        exp_le_exp.mpr (Color.endpoint hn he)
      _ = exp (2 * Color.boundedProfileConstant) ^ K A.card :=
        by rw [mul_comm (2 * Color.boundedProfileConstant), Real.exp_nat_mul]
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _
  unfold cap
  exact_mod_cast h

theorem period {G : Type u} [AddCommGroup G] {A : Finset G} (hn : A.Nonempty)
    (ha : NoUniqueSums A) : Period A (cap base A.card) := by
  classical
  exact Green27.PairWeights.Dual.split scale_ge hn ha (fun he _ => pay hn he)

/-- A feasible lattice potential would separate all positive dilations
through the cap in a single abelian realization. -/
theorem no_potential [Nonempty I] (alt : Alternate T) :
    ¬ ∃ h, Potential T (base ^ K (Fintype.card I)) h := by
  classical
  rintro ⟨h,pot⟩
  have sep : Separates (base ^ K (Fintype.card I)) (label T) := pot.separates
  have inj := sep.inj (one_le_pow₀ base_gt_one.le)
  let A := univ.image (label T)
  have hn : A.Nonempty := univ_nonempty.image _
  have he : A.card = Fintype.card I := (card_image_of_injective _ inj).trans card_univ
  obtain ⟨x,hx,y,hy,ne,q,hq,le,hz⟩ := period hn (realized alt (respects_label T) inj)
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := mem_image.mp hy
  rw [he] at le
  rw [nsmul_sub] at hz
  exact ne (congrArg (label T) (sep q hq le (sub_eq_zero.mp hz)))

/-- The certificate theorem, including tables with no prime-field realization. -/
theorem complete [Nonempty I] (alt : Alternate T) :
    ∃ c, Accepts T (base ^ K (Fintype.card I)) c :=
  Classical.byContradiction fun no => no_potential alt ((potential_iff _ _).mpr no)

/-- The signed weighting and its polynomial encoding bound together. -/
theorem polynomial_certificate [Nonempty I] (alt : Alternate T) :
    let n := Fintype.card I
    ∃ c, Accepts T (base ^ K n) c ∧ c.q < 2 ^ width base n ∧
      (∀ e, (c.w e).natAbs < 2 ^ width base n) ∧
      width base n ≤ (Nat.log 2 base + 4 + 2*n)*n := by
  obtain ⟨c,h⟩ := complete alt
  exact ⟨c,h,h.bit_size⟩

/-- Every admissible set supplies a table and a witness accepted by
the executable checker, including the checks on the residues. -/
theorem has_verified_table {p : ℕ} {A : Finset (ZMod p)}
    (hn : A.Nonempty) (ha : NoUniqueSums A) :
    ∃ (T : Table A) (c : Certificate A), Alternate T ∧
      verify T (base ^ K (Fintype.card A)) c (fun a : A => a.val) = true := by
  obtain ⟨T,alt,hT⟩ := table_of_nus ha
  have : Nonempty ↥A := hn.to_subtype
  obtain ⟨c,hc,_⟩ := polynomial_certificate alt
  exact ⟨T,c,alt,(verify_iff _ _ _ _).mpr ⟨hc,hT,Subtype.val_injective⟩⟩

theorem certificate_lower {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)}
    (hn : A.Nonempty) (ha : NoUniqueSums A) :
    coefficient base * (Real.log p)^2 ≤ A.card := by
  obtain ⟨T,c,_,ok⟩ := has_verified_table hn ha
  obtain ⟨hc,hT,inj⟩ := (verify_iff _ _ _ _).mp ok
  simpa only [Fintype.card_coe] using hc.lower base_gt_one hp hT inj

end Green27.PairWeights.Balance
