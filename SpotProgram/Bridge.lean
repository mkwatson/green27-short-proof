module

public import SpotProgram.Extension
public import SpotProgram.ColorSelect

@[expose] public section

/-!
# Passing from short displacements to long displacements

One reference pair for a shift works throughout the residual set. Once
all the points of a neighborhood can be reached at small proof cost, a
longer displacement has many choices for its last step. A small common
set of reference pairs suffices simultaneously for all these choices.
-/

namespace Spot.Blueprint
open Spot
open Finset
open scoped Pointwise Classical
noncomputable section

theorem hit_every {α ι : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {I : Finset ι} (f : ι → Finset α) {C q : ℕ}
    (hc : ∀ i ∈ I, Fintype.card α ≤ C * (f i).card) (hq : I.card < 4^q) :
    ∃ S : Finset α, S.card ≤ q * (4*C) ∧ ∀ i ∈ I, ∃ a ∈ S, a ∈ f i := by
  induction q generalizing I with
  | zero =>
    have h : I = ∅ := card_eq_zero.mp (by simpa using hq)
    exact ⟨∅,by simp,by simp [h]⟩
  | succ q ih =>
    obtain ⟨S,hs,J,hJ,hj,hh⟩ := Green27.Color.hit f hc
    have hj' : (I\J).card < 4^q := by
      have := card_sdiff_add_card_eq_card hJ
      rw [pow_succ] at hq
      omega
    obtain ⟨T,ht,ht'⟩ := ih (fun i hi => hc i (mem_sdiff.mp hi).1) hj'
    refine ⟨T ∪ S,(card_union_le _ _).trans (by rw [Nat.succ_mul]; omega),?_⟩
    intro i hi
    by_cases h : i ∈ J
    · obtain ⟨a,ha,hf⟩ := hh _ h
      exact ⟨_,mem_union_right _ ha,hf⟩
    obtain ⟨a,ha,hf⟩ := ht' i (mem_sdiff.mpr ⟨hi,h⟩)
    exact ⟨_,mem_union_left _ ha,hf⟩

variable {p : ℕ} {A R G P Q D E U : Finset (ZMod p)}
  {b t m L C q : ℕ} {x y z : ZMod p}

def vicinity (R D : Finset (ZMod p)) (x : ZMod p) :=
  R.filter fun z => z-x ∈ D

theorem mem_vicinity : z ∈ vicinity R D x ↔ z ∈ R ∧ z-x ∈ D := mem_filter

/-- A dictionary selected for all pairs. When the D-neighborhood of x
has size at least m, any E-neighbor z has a link to that neighborhood. -/
theorem bridge_pairs (hd : 0 ∈ D) (he : 0 ∈ E)
    (hc : (E-D).card ≤ C*m) (hq : R.card^2 < 4^q) :
    ∃ P ⊆ R, P.card ≤ 2*(q*(4*C)) ∧ ∀ x ∈ R, m ≤ (vicinity R D x).card →
      ∀ z ∈ vicinity R E x, ∃ y ∈ vicinity R D x, Linked P y z := by
  let V := E-D
  have h0 : 0 ∈ V := by simpa [V] using sub_mem_sub he hd
  have : Nonempty V := ⟨⟨_,h0⟩⟩
  let I := (R ×ˢ R).filter fun t => m ≤ (vicinity R D t.1).card ∧ t.2-t.1 ∈ E
  let f := fun t : ZMod p × ZMod p =>
    univ.filter (fun v : V => ∃ y ∈ vicinity R D t.1, v.val = t.2-y)
  have hi : I.card < 4^q := by
    apply (card_filter_le _ _).trans_lt
    rw [card_product,← sq]
    exact hq
  have hf (i : ZMod p × ZMod p) (h : i ∈ I) : Fintype.card V ≤ C*(f i).card := by
    obtain ⟨_,hm,he'⟩ := mem_filter.mp h
    have hu : (vicinity R D i.1).card ≤ (f i).card := by
      rw [← Fintype.card_coe,← Fintype.card_coe (f i)]
      have hin (y : vicinity R D i.1) : i.2-y.val ∈ V := by
        have hs := sub_mem_sub he' (mem_vicinity.mp y.property).2
        simpa only [sub_sub_sub_cancel_right] using hs
      let g : vicinity R D i.1 → f i := fun y =>
        ⟨⟨_,hin y⟩,mem_filter.mpr ⟨mem_univ _,y.val,y.property,rfl⟩⟩
      apply Fintype.card_le_of_injective g
      exact fun _ _ h => Subtype.ext (sub_right_inj.mp
        (congrArg (fun v : f i => v.val.val) h))
    rw [Fintype.card_coe]
    exact hc.trans (Nat.mul_le_mul_left _ (hm.trans hu))
  obtain ⟨S,hs,hh⟩ := hit_every f hf hi
  obtain ⟨P,hP,hpc,hl⟩ := mark_offsets R (S.image Subtype.val)
  refine ⟨P,hP,hpc.trans (Nat.mul_le_mul_left _ (card_image_le.trans hs)),?_⟩
  intro x hx hm z hz
  obtain ⟨hz',he'⟩ := mem_vicinity.mp hz
  have hi' : (x,z) ∈ I := mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz'⟩,hm,he'⟩
  obtain ⟨v,hv,hf'⟩ := hh _ hi'
  obtain ⟨_,y,hy,heq⟩ := mem_filter.mp hf'
  exact ⟨y,hy,hl y (mem_vicinity.mp hy).1 z hz' (mem_image.mpr ⟨v,hv,heq⟩)⟩

/-- One fixed linear form for a difference, with the stated support cost.
The endpoints are among the extra points. -/
def Compare (A P : Finset (ZMod p)) (t : ℕ) (x y : ZMod p) : Prop :=
  ∃ U ⊆ A, U.card ≤ t ∧ x ∈ U ∧ y ∈ U ∧ ∃ F : Module.Dual ℚ (P → ℚ),
    ∀ f, IsFreimanHom (P ∪ U) f → F (fun i => f i) = f x - f y

theorem Compare.of_link (hx : x ∈ A) (hy : y ∈ A)
    (hl : Linked P x y) : Compare A P 2 x y := by
  obtain ⟨u,hu,v,hv,he⟩ := hl
  refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),card_le_two,by simp,by simp,
    (LinearMap.proj (⟨v,hv⟩ : P) : Module.Dual ℚ (P → ℚ)) - LinearMap.proj (⟨u,hu⟩ : P),?_⟩
  intro f hf
  have := hf x (by simp) u (mem_union_left _ hu) y (by simp) v (mem_union_left _ hv) he
  change f v - f u = _
  linarith

theorem Compare.mono (h : Compare A P t x y) (hp : P ⊆ Q) (ht : t ≤ m) :
    Compare A Q m x y := by
  obtain ⟨U,hU,hc,hx,hy,F,hf⟩ := h
  let res : (Q → ℚ) →ₗ[ℚ] P → ℚ :=
    { toFun := fun f i => f ⟨i, hp i.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ⟨U,hU,hc.trans ht,hx,hy,F.comp res,fun f h =>
    hf f (isFreimanHom_mono h (union_subset_union hp subset_rfl))⟩

theorem Compare.symm (h : Compare A P t x y) : Compare A P t y x := by
  obtain ⟨U,hU,hc,hx,hy,F,hf⟩ := h
  refine ⟨U,hU,hc,hy,hx,-F,?_⟩
  intro f h
  rw [LinearMap.neg_apply,hf f h,neg_sub]

theorem Compare.trans (h : Compare A P t x y) (h' : Compare A P m y z) :
    Compare A P (t+m) x z := by
  obtain ⟨U,hU,hc,hx,_,F,hf⟩ := h
  obtain ⟨V,hV,hd,_,hz,H,hh⟩ := h'
  refine ⟨U ∪ V,union_subset hU hV,(card_union_le _ _).trans (by omega),mem_union_left _ hx,
    mem_union_right _ hz,F+H,?_⟩
  intro f h
  rw [LinearMap.add_apply,hf f (isFreimanHom_mono h (union_subset_union subset_rfl subset_union_left)),
    hh f (isFreimanHom_mono h (union_subset_union subset_rfl subset_union_right))]
  abel

theorem Compare.use (h : Compare A P t x y) (hd : Determines A P b y) :
    Determines A P (b+t) x := by
  obtain ⟨U,hU,hc,hx,_,F,hf⟩ := h
  obtain ⟨V,hV,hc',_,H,hh⟩ := hd
  refine ⟨U ∪ V,union_subset hU hV,(card_union_le _ _).trans (by omega),mem_union_left _ hx,
    F+H,?_⟩
  intro f h
  rw [LinearMap.add_apply,hf f (isFreimanHom_mono h (union_subset_union subset_rfl subset_union_left)),
    hh f (isFreimanHom_mono h (union_subset_union subset_rfl subset_union_right))]
  abel

variable {T : Finset (ZMod p)}

/-- No formulas for the terminals T are assumed. -/
structure Stage (A R T D : Finset (ZMod p)) (t L : ℕ) : Prop where
  anchors : ∃ P ⊆ A, P.card ≤ L ∧ ∀ x ∈ R,
    (∃ y ∈ T, Compare A P t x y) ∨ ∀ y ∈ vicinity R D x, Compare A P t x y

def Thick (R T D : Finset (ZMod p)) (m : ℕ) : Prop :=
  ∀ x ∈ R, m ≤ (vicinity R D x).card ∨ ∃ y ∈ vicinity R D x, y ∈ T

theorem stage_init (hr : R ⊆ A) (T D : Finset (ZMod p)) :
    Stage A R T D 2 (2*D.card) := by
  obtain ⟨P,hP,hc,hl⟩ := mark_offsets R D
  refine ⟨P,hP.trans hr,hc,?_⟩
  intro x hx
  right
  intro y hy
  obtain ⟨hr',hd⟩ := mem_vicinity.mp hy
  exact Compare.of_link (hr hx) (hr hr') (hl _ hx _ hr' hd)

theorem Stage.next (h : Stage A R T D t L) (hr : R ⊆ A)
    (hd : 0 ∈ D) (he : 0 ∈ E) (hth : Thick R T D m)
    (hc : (E-D).card ≤ C*m) (hq : R.card^2 < 4^q) :
    Stage A R T E (t+2) (L+2*(q*(4*C))) := by
  obtain ⟨P,hP,hp,hh⟩ := h.anchors
  obtain ⟨Q,hQ,hq',hl⟩ := bridge_pairs hd he hc hq
  refine ⟨P ∪ Q,union_subset hP (hQ.trans hr),(card_union_le _ _).trans (by omega),?_⟩
  intro x hx
  rcases hh x hx with ⟨y,hy,hu⟩|hu
  · exact .inl ⟨y,hy,hu.mono subset_union_left (by omega)⟩
  rcases hth x hx with hm|⟨y,hy,hw⟩
  · right
    intro z hz
    obtain ⟨y,hy,hw⟩ := hl x hx hm z hz
    exact ((hu y hy).mono subset_union_left le_rfl).trans ((Compare.of_link
      (hr (mem_vicinity.mp hy).1) (hr (mem_vicinity.mp hz).1) hw).mono subset_union_right le_rfl)
  · exact .inl ⟨y,hw,(hu _ hy).mono subset_union_left (by omega)⟩

theorem Stage.finish (h : Stage A R T D t L) (hr : R ⊆ A) (hm : 0 < m)
    (hth : Thick R T D m) :
    ∃ P ⊆ A, P.card ≤ L + R.card/m ∧
      ∀ x ∈ R, ∃ y ∈ T ∪ P, Compare A P (2*t) x y := by
  obtain ⟨P,hP,hp,hh⟩ := h.anchors
  let E := R.filter fun x => ¬ ∃ y ∈ T, Compare A P t x y
  have hlink (x) (hx : x ∈ E) := (hh x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
  have hsize (x) (hx : x ∈ E) : m ≤ (vicinity R D x).card := by
    rcases hth _ (mem_filter.mp hx).1 with hu|⟨y,hy,hd⟩
    · exact hu
    exact False.elim ((mem_filter.mp hx).2 ⟨y,hd,hlink x hx _ hy⟩)
  obtain ⟨M,hM,hmc,hm'⟩ := pack_neighborhoods (vicinity R D)
    (fun _ _ => filter_subset _ _) hm hsize
  have hMA : M ⊆ A := hM.trans ((filter_subset _ _).trans hr)
  refine ⟨P ∪ M,union_subset hP hMA,(card_union_le _ _).trans (by omega),?_⟩
  intro x hx
  by_cases h : ∃ y ∈ T, Compare A P t x y
  · obtain ⟨y,hy,h⟩ := h
    exact ⟨y,mem_union_left _ hy,h.mono subset_union_left (by omega)⟩
  have hxe : x ∈ E := mem_filter.mpr ⟨hx,h⟩
  obtain ⟨z,hz,y,hy,hzy⟩ := hm' x hxe
  have hu := (hlink x hxe _ hy).trans (hlink z (hM hz) _ hzy).symm
  exact ⟨z,mem_union_right _ (mem_union_right _ hz),hu.mono subset_union_left (by omega)⟩

theorem finish_comparisons (hg : G ⊆ A) (ht : ∀ x ∈ T, Determines A G b x)
    (h : ∃ P ⊆ A, P.card ≤ L ∧ ∀ x ∈ R, ∃ y ∈ T ∪ P, Compare A P t x y) :
    ∃ B ⊆ A, G ⊆ B ∧ B.card ≤ G.card+L ∧
      ∀ x ∈ R, Determines A B (b+t+1) x := by
  obtain ⟨P,hP,hc,hh⟩ := h
  refine ⟨G ∪ P,union_subset hg hP,subset_union_left,(card_union_le _ _).trans (by omega),?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hh x hx
  have hd : Determines A (G ∪ P) (b+1) y := by
    rcases mem_union.mp hy with hy|hy
    · exact (ht y hy).mono subset_union_left (by omega)
    exact (Determines.seed (hP hy) (mem_union_right _ hy)).mono subset_rfl (by omega)
  exact ((hxy.mono subset_union_right le_rfl).use hd).mono subset_rfl (by omega)


end
end Spot.Blueprint
