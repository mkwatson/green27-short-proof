module

public import SpotProgram.Statement
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic

@[expose] public section

/-! Small certificates obtained by retaining supports for a basis of the induced
Freiman equations. -/

namespace Spot

variable {p : ℕ}

/-- `φ` is a Freiman 2-homomorphism on `S` (values in `ℚ`). -/
def IsFreimanHom (S : Finset (ZMod p)) (φ : ZMod p → ℚ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a + b = c + d → φ a + φ b = φ c + φ d

/-- `S` is Freiman 2-isomorphic to a subset of `ℤ`. -/
def Rectifiable (S : Finset (ZMod p)) : Prop :=
  ∃ φ : ZMod p → ℤ, Set.InjOn φ S ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, (a + b = c + d ↔ φ a + φ b = φ c + φ d)

end Spot

namespace Spot.Blueprint

open Spot

lemma isFreimanHom_mono {S T : Finset (ZMod p)} {φ : ZMod p → ℚ} (hT : IsFreimanHom T φ)
    (hST : S ⊆ T) : IsFreimanHom S φ :=
  fun a ha b hb c hc d hd h => hT a (hST ha) b (hST hb) c (hST hc) d (hST hd) h


open Finset

variable {p : ℕ}

private def HasMidpoints (C : Finset (ZMod p)) : Prop :=
  ∀ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x + x = y + z ∧ (y ≠ x ∨ z ≠ x)

private theorem hasMidpoints_of_nus {A : Finset (ZMod p)}
    (hA : Green27.NoUniqueSums A) : HasMidpoints A := by
  intro x hx
  obtain ⟨y, hy, z, hz, he, hn⟩ := hA x hx x hx
  refine ⟨y, hy, z, hz, he, ?_⟩
  by_contra! heq
  exact hn (Or.inl ⟨heq.1.symm, heq.2.symm⟩)

/-- In a nonempty NUS set two fixed distinct points agree under every rational
Freiman homomorphism. The pair is independent of the homomorphism. -/
theorem exists_identified_pair {A : Finset (ZMod p)} (hne : A.Nonempty)
    (hA : Green27.NoUniqueSums A) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ∀ f, IsFreimanHom A f → f x = f y := by
  classical
  let candidates := A.powerset.filter (fun C => C.Nonempty ∧ HasMidpoints C)
  have hcandidates : candidates.Nonempty :=
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, hne, hasMidpoints_of_nus hA⟩⟩
  obtain ⟨C, hC, hmin⟩ := exists_min_image candidates Finset.card hcandidates
  obtain ⟨hCA, hCne, hmid⟩ := mem_filter.mp hC
  have hCA' := mem_powerset.mp hCA
  obtain ⟨x, hx⟩ := hCne
  obtain ⟨u, hu, v, hv, -, hdiff⟩ := hmid x hx
  have pair : ∃ y ∈ C, x ≠ y := by
    rcases hdiff with h | h
    · exact ⟨u, hu, h.symm⟩
    · exact ⟨v, hv, h.symm⟩
  obtain ⟨y, hy, hxy⟩ := pair
  refine ⟨x, hCA' hx, y, hCA' hy, hxy, ?_⟩
  intro f hf
  obtain ⟨m, hm, hmax⟩ := exists_max_image C f ⟨x, hx⟩
  let D := C.filter (fun a => f a = f m)
  have hDC : D ⊆ C := filter_subset _ _
  have hDne : D.Nonempty := ⟨m, mem_filter.mpr ⟨hm, rfl⟩⟩
  have hDmid : HasMidpoints D := by
    intro a ha
    obtain ⟨haC, hae⟩ := mem_filter.mp ha
    obtain ⟨b, hb, c, hc, habc, hd⟩ := hmid a haC
    have h := hf a (hCA' haC) a (hCA' haC) b (hCA' hb) c (hCA' hc) habc
    have hb' := hmax b hb
    have hc' := hmax c hc
    exact ⟨b, mem_filter.mpr ⟨hb, by linarith⟩, c, mem_filter.mpr ⟨hc, by linarith⟩, habc, hd⟩
  have hD : D = C := eq_of_subset_of_card_le hDC
    (hmin D (mem_filter.mpr ⟨mem_powerset.mpr (hDC.trans hCA'), hDne, hDmid⟩))
  have hxD : x ∈ D := hD.symm ▸ hx
  have hyD : y ∈ D := hD.symm ▸ hy
  exact (mem_filter.mp hxD).2.trans (mem_filter.mp hyD).2.symm

/-- Retain supports for the prescribed points and for a basis of the collision
equations induced on the parameters. -/
theorem retain_freiman_equations {ι : Type*} [Fintype ι]
    {A G P : Finset (ZMod p)} (hGA : G ⊆ A) (hPA : P ⊆ A)
    (F : ZMod p → Module.Dual ℚ (ι → ℚ)) (param : (ZMod p → ℚ) → ι → ℚ)
    (support : ZMod p → Finset (ZMod p)) (t : ℕ)
    (hSupport : ∀ x ∈ A, support x ⊆ A ∧ (support x).card ≤ t ∧ x ∈ G ∪ support x)
    (hEval : ∀ x ∈ A, ∀ S, G ⊆ S → support x ⊆ S →
      ∀ f, IsFreimanHom S f → F x (param f) = f x) :
    ∃ S ⊆ A, G ⊆ S ∧ P ⊆ S ∧ S.card ≤ G.card + (4 * Fintype.card ι + P.card) * t ∧
      ∀ f, IsFreimanHom S f → IsFreimanHom A (fun x => F x (param f)) ∧
        ∀ x ∈ P, F x (param f) = f x := by
  classical
  let row := fun a b c d => F a + F b - F c - F d
  let rows : Set (Module.Dual ℚ (ι → ℚ)) :=
    {r | ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧ r = row a b c d}
  obtain ⟨T, hT, hTcard, hTspan, -⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ rows
  have hTbound : T.card ≤ Fintype.card ι := by
    calc
      T.card = Module.finrank ℚ (Submodule.span ℚ rows) := hTcard
      _ ≤ Module.finrank ℚ (Module.Dual ℚ (ι → ℚ)) := Submodule.finrank_le _
      _ = Fintype.card ι := by rw [Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card]
  have chooseSupport (r : T) : ∃ U : Finset (ZMod p), U ⊆ A ∧ U.card ≤ 4 * t ∧
      ∀ S, G ⊆ S → U ⊆ S → ∀ f, IsFreimanHom S f → (r : Module.Dual ℚ (ι → ℚ)) (param f) = 0 := by
    obtain ⟨a, ha, b, hb, c, hc, d, hd, he, hr⟩ := hT r.property
    obtain ⟨haA, haT, haG⟩ := hSupport a ha
    obtain ⟨hbA, hbT, hbG⟩ := hSupport b hb
    obtain ⟨hcA, hcT, hcG⟩ := hSupport c hc
    obtain ⟨hdA, hdT, hdG⟩ := hSupport d hd
    refine ⟨support a ∪ support b ∪ (support c ∪ support d),
      union_subset (union_subset haA hbA) (union_subset hcA hdA), ?_, ?_⟩
    · have h₁ := card_union_le (support a) (support b)
      have h₂ := card_union_le (support c) (support d)
      have h₃ := card_union_le (support a ∪ support b) (support c ∪ support d)
      omega
    · intro S hG hU f hf
      obtain ⟨hab, hcd⟩ := union_subset_iff.mp hU
      obtain ⟨ha', hb'⟩ := union_subset_iff.mp hab
      obtain ⟨hc', hd'⟩ := union_subset_iff.mp hcd
      have h := hf a (union_subset hG ha' haG) b (union_subset hG hb' hbG)
        c (union_subset hG hc' hcG) d (union_subset hG hd' hdG) he
      rw [hr]
      simp only [row, LinearMap.add_apply, LinearMap.sub_apply]
      rw [hEval a ha S hG ha' f hf, hEval b hb S hG hb' f hf,
        hEval c hc S hG hc' f hf, hEval d hd S hG hd' f hf]
      linarith
  choose U hUA hUcard hU using chooseSupport
  let S := G ∪ P.biUnion support ∪ T.attach.biUnion U
  have hGS : G ⊆ S := subset_union_left.trans subset_union_left
  have suppS : ∀ x ∈ P, support x ⊆ S := fun x hx y hy =>
    subset_union_left (subset_union_right (mem_biUnion.mpr ⟨x, hx, hy⟩))
  refine ⟨S, union_subset (union_subset hGA ?_) ?_, hGS,
    fun x hx => union_subset hGS (suppS x hx) (hSupport x (hPA hx)).2.2, ?_, ?_⟩
  · exact biUnion_subset.mpr fun x hx => (hSupport x (hPA hx)).1
  · exact biUnion_subset.mpr fun r _ => hUA r
  · have hp := card_biUnion_le_card_mul P support t fun x hx => (hSupport x (hPA hx)).2.1
    have ht := card_biUnion_le_card_mul T.attach U (4 * t) fun r _ => hUcard r
    rw [card_attach] at ht
    have hl := card_union_le G (P.biUnion support)
    have hr := card_union_le (G ∪ P.biUnion support) (T.attach.biUnion U)
    have hmul := Nat.mul_le_mul_right (4 * t) hTbound
    unfold S
    calc
      _ ≤ G.card + P.card * t + Fintype.card ι * (4 * t) := by omega
      _ = _ := by ring
  · intro f hf
    refine ⟨?_, fun x hx => hEval x (hPA hx) S hGS (suppS x hx) f hf⟩
    intro a ha b hb c hc d hd he
    have hrow : row a b c d ∈ Submodule.span ℚ (T : Set _) := by
      rw [hTspan]
      exact Submodule.subset_span ⟨a, ha, b, hb, c, hc, d, hd, he, rfl⟩
    have hz : ∀ r ∈ Submodule.span ℚ (T : Set (Module.Dual ℚ (ι → ℚ))),
        r (param f) = 0 := by
      intro r hr
      induction hr using Submodule.span_induction with
      | mem r hr =>
        exact hU ⟨r, hr⟩ S hGS
          (fun x hx => subset_union_right (mem_biUnion.mpr ⟨⟨r, hr⟩, mem_attach _ _, hx⟩)) f hf
      | zero => rfl
      | add r s _ _ hr hs => simp [hr, hs]
      | smul c r _ hr => simp [hr]
    have h := hz _ hrow
    simp only [row, LinearMap.add_apply, LinearMap.sub_apply] at h
    linarith

end Spot.Blueprint
