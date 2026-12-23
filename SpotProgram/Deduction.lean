module

public import SpotProgram.ShortDerivations

@[expose] public section

/-!
A determination proof can use auxiliary points with no formula of their own.
All support sizes here include the requested point and exclude any common seeds
that are not explicitly put in the support.
-/

namespace Spot.Blueprint
open Spot

open Finset

variable {p : ℕ}
variable {A G B H R : Finset (ZMod p)} {t a b c : ℕ} {x y z : ZMod p}

/-- A single linear form on the seed, certified by at most t extra points. -/
def Determines (A G : Finset (ZMod p)) (t : ℕ) (x : ZMod p) : Prop :=
  ∃ U ⊆ A, U.card ≤ t ∧ x ∈ U ∧ ∃ F : Module.Dual ℚ (G → ℚ),
    ∀ f, IsFreimanHom (G ∪ U) f → F (fun i => f i) = f x

theorem Determines.mem (h : Determines A G t x) : x ∈ A := by
  obtain ⟨_, hU, _, hx, _⟩ := h
  exact hU hx

theorem Determines.mono {t' : ℕ} (h : Determines A G t x)
    (hGB : G ⊆ B) (htt' : t ≤ t') : Determines A B t' x := by
  obtain ⟨U, hU, hc, hx, F, hF⟩ := h
  let res : (B → ℚ) →ₗ[ℚ] (G → ℚ) :=
    { toFun := fun v j => v ⟨j, hGB j.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨U, hU, hc.trans htt', hx, F.comp res, ?_⟩
  intro f hf
  exact hF f (isFreimanHom_mono hf (union_subset_union hGB subset_rfl))

theorem Determines.seed (hx : x ∈ A) (hG : x ∈ G) : Determines A G 1 x := by
  refine ⟨{x}, singleton_subset_iff.mpr hx, by simp, mem_singleton_self _,
    LinearMap.proj (⟨x,hG⟩ : G), ?_⟩
  intro f _
  rfl

theorem Determines.rule {w : ZMod p} (hx : x ∈ A)
    (hy : Determines A G a y) (hz : Determines A G b z) (hw : Determines A G c w)
    (he : x + y = z + w) : Determines A G (1 + a + b + c) x := by
  obtain ⟨Y, hY, cy, my, fy, ey⟩ := hy
  obtain ⟨Z, hZ, cz, mz, fz, ez⟩ := hz
  obtain ⟨W, hW, cw, mw, fw, ew⟩ := hw
  let U := insert x (Y ∪ Z ∪ W)
  have hYU : Y ⊆ U := fun _ ha => mem_insert_of_mem (mem_union_left _ (mem_union_left _ ha))
  have hZU : Z ⊆ U := fun _ ha => mem_insert_of_mem (mem_union_left _ (mem_union_right _ ha))
  have hWU : W ⊆ U := fun _ ha => mem_insert_of_mem (mem_union_right _ ha)
  have mx : x ∈ U := mem_insert_self _ _
  refine ⟨U, insert_subset hx (union_subset (union_subset hY hZ) hW), ?_, mx, fz + fw - fy, ?_⟩
  · have := card_insert_le x (Y ∪ Z ∪ W)
    have := card_union_le (Y ∪ Z) W
    have := card_union_le Y Z
    unfold U
    omega
  · intro f hf
    have he' := hf x (mem_union_right _ mx) y (mem_union_right _ (hYU my))
      z (mem_union_right _ (hZU mz)) w (mem_union_right _ (hWU mw)) he
    simp only [LinearMap.sub_apply, LinearMap.add_apply]
    rw [ey f (isFreimanHom_mono hf (union_subset_union subset_rfl hYU)),
        ez f (isFreimanHom_mono hf (union_subset_union subset_rfl hZU)),
        ew f (isFreimanHom_mono hf (union_subset_union subset_rfl hWU))]
    linarith

/-- One known difference allows a value to be transferred along a link. -/
def Linked (H : Finset (ZMod p)) (x y : ZMod p) : Prop :=
  ∃ u ∈ H, ∃ v ∈ H, x + u = y + v

theorem Linked.symm (h : Linked H x y) : Linked H y x := by
  obtain ⟨u, hu, v, hv, he⟩ := h
  exact ⟨v, hv, u, hu, he.symm⟩

theorem Determines.link (h : Determines A G a y) (hx : x ∈ A)
    (hH : ∀ w ∈ H, Determines A G b w) (hxy : Linked H x y) :
    Determines A G (1 + b + a + b) x := by
  obtain ⟨u, hu, v, hv, he⟩ := hxy
  exact Determines.rule hx (hH u hu) h (hH v hv) he

/-- A maximal packing can be made without a probability argument. The
neighborhoods need not be symmetric or contain their own centers. -/
theorem pack_neighborhoods {α : Type*} [DecidableEq α]
    {E V : Finset α} {L : ℕ} (N : α → Finset α)
    (hN : ∀ x ∈ E, N x ⊆ V) (hL : 0 < L) (hsize : ∀ x ∈ E, L ≤ (N x).card) :
    ∃ B ⊆ E, B.card ≤ V.card / L ∧
      ∀ x ∈ E, ∃ b ∈ B, ∃ y ∈ N x, y ∈ N b := by
  classical
  let choices := E.powerset.filter fun B : Finset α => (B : Set α).PairwiseDisjoint N
  have hne : choices.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨B,hB,hmax⟩ := choices.exists_max_image Finset.card hne
  obtain ⟨hBE,hd⟩ := mem_filter.mp hB
  have hBE' := mem_powerset.mp hBE
  refine ⟨B,hBE',?_,?_⟩
  · apply (Nat.le_div_iff_mul_le hL).2
    calc
      B.card * L ≤ ∑ x ∈ B, (N x).card := by
        simpa using (sum_le_sum (fun x hx => hsize x (hBE' hx)) :
          (∑ _x ∈ B, L) ≤ ∑ x ∈ B, (N x).card)
      _ = (B.biUnion N).card := (card_biUnion hd).symm
      _ ≤ V.card := card_le_card (biUnion_subset.mpr (fun x hx => hN x (hBE' hx)))
  · intro x hx
    by_contra! h
    obtain ⟨y,hy⟩ := card_pos.mp (hL.trans_le (hsize x hx))
    have hxB : x ∉ B := fun hx' => h x hx' y hy hy
    have hdis : ∀ c ∈ B, Disjoint (N c) (N x) := by
      intro c hc
      exact disjoint_left.mpr fun w hw hw' => h c hc w hw' hw
    have hnew : ((insert x B : Finset α) : Set α).PairwiseDisjoint N := by
      rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hd, fun i hi _ => (hdis i hi).symm⟩
    have hle := hmax (insert x B)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hBE'),hnew⟩)
    rw [card_insert_of_notMem hxB] at hle
    omega

/-- Certify many values at once by picking centers of disjoint two-step
neighborhoods. The fixed labels H need not be part of the seed. -/
theorem pack_links {E : Finset (ZMod p)} {L : ℕ} (hL : 0 < L)
    (hER : E ⊆ R) (hRA : R ⊆ A) (hH : ∀ w ∈ H, Determines A G b w)
    (N : ZMod p → Finset (ZMod p)) (hN : ∀ w ∈ E, N w ⊆ R)
    (hl : ∀ w ∈ E, ∀ v ∈ N w, Linked H w v)
    (hs : ∀ w ∈ E, L ≤ (N w).card) :
    ∃ B ⊆ R, B.card ≤ R.card / L ∧
      ∀ w ∈ E, Determines A (G ∪ B) (3 + 4*b) w := by
  obtain ⟨B, hBE, hc, hp⟩ := pack_neighborhoods N hN hL hs
  refine ⟨B, hBE.trans hER, hc, ?_⟩
  intro w hw
  obtain ⟨u,hu,v,hv,hv'⟩ := hp w hw
  have hg : ∀ i ∈ H, Determines A (G ∪ B) b i :=
    fun i hi => (hH i hi).mono subset_union_left le_rfl
  have h₁ := Determines.seed (hRA (hER (hBE hu))) (mem_union_right G hu)
  have h₂ := h₁.link (hRA (hN w hw hv)) hg (hl u (hBE hu) v hv').symm
  exact (h₂.link (hRA (hER hw)) hg (hl w hw v hv)).mono subset_rfl (by omega)

/-- Retain local supports of a basis and the forced pair. -/
theorem rank'_of_determines (hne : A.Nonempty)
    (hA : Green27.NoUniqueSums A) (hG : G ⊆ A)
    (h : ∀ w ∈ A, Determines A G t w) :
    ∃ S ⊆ A, ¬ Rectifiable S ∧ S.card ≤ G.card + (4*G.card + 2)*t := by
  classical
  obtain ⟨x,hx,y,hy,hxy,hpair⟩ := exists_identified_pair hne hA
  let P : Finset (ZMod p) := {x,y}
  have hPA : P ⊆ A := insert_subset hx (singleton_subset_iff.mpr hy)
  choose U hU hc hu F he using (fun z : A => h z z.property)
  let forms (z : ZMod p) : Module.Dual ℚ (G → ℚ) :=
    if hz : z ∈ A then F ⟨z,hz⟩ else 0
  let sets (z : ZMod p) := if hz : z ∈ A then U ⟨z,hz⟩ else ∅
  have hs : ∀ z ∈ A, sets z ⊆ A ∧ (sets z).card ≤ t ∧ z ∈ G ∪ sets z := by
    intro z hz
    simp only [sets, dite_eq_left hz]
    exact ⟨hU _, hc _, mem_union_right _ (hu ⟨z,hz⟩)⟩
  have hv : ∀ z ∈ A, ∀ S, G ⊆ S → sets z ⊆ S →
      ∀ f, IsFreimanHom S f → forms z (fun i => f i) = f z := by
    intro z hz S hGS hS f hf
    simp only [forms, sets, dite_eq_left hz] at hS ⊢
    exact he ⟨z,hz⟩ f (isFreimanHom_mono hf (union_subset hGS hS))
  obtain ⟨S,hSA,_,hPS,hcS,hExt⟩ :=
    retain_freiman_equations hG hPA forms (fun f i => f i) sets t hs hv
  refine ⟨S,hSA,?_,?_⟩
  · rintro ⟨φ, hinj, hiso⟩
    let f : ZMod p → ℚ := fun z => (φ z : ℚ)
    have hf : IsFreimanHom S f := by
      intro a ha b hb c hc' d hd he'
      change (φ a : ℚ) + φ b = φ c + φ d
      exact_mod_cast (hiso a ha b hb c hc' d hd).mp he'
    obtain ⟨hh, hEq⟩ := hExt f hf
    have hxP : x ∈ P := by simp [P]
    have hyP : y ∈ P := by simp [P]
    have e := (hEq x hxP).symm.trans ((hpair _ hh).trans (hEq y hyP))
    change (φ x : ℚ) = φ y at e
    exact hxy (hinj (hPS hxP) (hPS hyP) (by exact_mod_cast e))
  · rw [Fintype.card_coe] at hcS
    have hP : P.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    exact hcS.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left hP _)) _)

end Spot.Blueprint
