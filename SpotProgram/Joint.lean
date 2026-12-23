module

public import SpotProgram.Capped

@[expose] public section

/-!
# A simultaneous alternative for every bounded-support comparison

Rules already available for a whole row are considered at once. The
neighbors of a vertex of large degree have short pairwise comparisons.
After packing them, a second packing handles rows with many such vertices.
All other edges are handled by the capped selection lemma.
-/

namespace Spot.Blueprint
open Finset
open scoped Classical Pointwise
noncomputable section

variable {p : ℕ} {A G P R H : Finset (ZMod p)} {x y u v z w : ZMod p} {a b c D m L : ℕ}

theorem Rule.other (h : Rule A G b x u v) (h' : Rule A G a x u w) :
    Compare A G (b+a) v w := by
  obtain ⟨U,hU,hc,_,_,hv,F,hf⟩ := h
  obtain ⟨Y,hY,hd,_,_,hw,B,hh⟩ := h'
  refine ⟨U ∪ Y,union_subset hU hY,(card_union_le _ _).trans (by omega),
    mem_union_left _ hv,mem_union_right _ hw,B-F,?_⟩
  intro f h
  have h₁ := hf f (isFreimanHom_mono h (union_subset_union subset_rfl subset_union_left))
  have h₂ := hh f (isFreimanHom_mono h (union_subset_union subset_rfl subset_union_right))
  rw [LinearMap.sub_apply]
  linarith

theorem Rule.offset (h : Rule A G b x u v) (hd : Determines A G a v) :
    Compare A G (b+a) x u := by
  obtain ⟨U,hU,hc,hx,hu,_,F,hf⟩ := h
  obtain ⟨Y,hY,hy,_,B,hh⟩ := hd
  refine ⟨U ∪ Y,union_subset hU hY,(card_union_le _ _).trans (by omega),
    mem_union_left _ hx,mem_union_left _ hu,B+F,?_⟩
  intro f h
  rw [LinearMap.add_apply,hf f (isFreimanHom_mono h
    (union_subset_union subset_rfl subset_union_left)),
    hh f (isFreimanHom_mono h (union_subset_union subset_rfl subset_union_right))]
  abel

def comparable (A G : Finset (ZMod p)) (b : ℕ) (x : ZMod p) :=
  A.filter fun y => Compare A G b x y

theorem mem_comparable : y ∈ comparable A G b x ↔ y ∈ A ∧ Compare A G b x y :=
  mem_filter

theorem pack_comparisons (hG : G ⊆ A) (hD : 0 < D) (b : ℕ) :
    ∃ P ⊆ A, G ⊆ P ∧ P.card ≤ G.card + A.card/D ∧
      ∀ x ∈ A, D ≤ (comparable A G b x).card → Determines A P (2*b+1) x := by
  let E := A.filter fun x => D ≤ (comparable A G b x).card
  have hE : E ⊆ A := filter_subset _ _
  obtain ⟨Q,hQ,hc,hp⟩ := pack_neighborhoods (E:=E) (V:=A) (comparable A G b)
    (fun _ _ => filter_subset _ _) hD (fun _ hx => (mem_filter.mp hx).2)
  have hq := hQ.trans hE
  refine ⟨G ∪ Q,union_subset hG hq,subset_union_left,(card_union_le _ _).trans
    (Nat.add_le_add_left hc _),?_⟩
  intro x hx h
  obtain ⟨u,hu,v,hv,hv'⟩ := hp _ (mem_filter.mpr ⟨hx,h⟩)
  have hd := (mem_comparable.mp hv).2.trans (mem_comparable.mp hv').2.symm
  exact ((hd.mono subset_union_left le_rfl).use
    (Determines.seed (hq hu) (mem_union_right _ hu))).mono subset_rfl (by omega)

namespace Joint

def ng (A G : Finset (ZMod p)) (b : ℕ) (x u : ZMod p) :=
  A.filter fun v => Rule A G b x u v

theorem mem_ng : v ∈ ng A G b x u ↔ v ∈ A ∧ Rule A G b x u v := mem_filter

def hubs (A G : Finset (ZMod p)) (b D : ℕ) (x : ZMod p) :=
  A.filter fun u => D ≤ (ng A G b x u).card

theorem mem_hubs : u ∈ hubs A G b D x ↔ u ∈ A ∧ D ≤ (ng A G b x u).card := mem_filter

theorem neighbors_compare (h : Rule A G b x u v) :
    ng A G b x u ⊆ comparable A G (b+b) v := by
  intro w hw
  exact mem_comparable.mpr ⟨(mem_ng.mp hw).1,h.other (mem_ng.mp hw).2⟩

/-- At most n/D new seeds determine *every* neighbor of every hub in
all the rows at once, including rows that share no edge with each other. -/
theorem pack_hubs (hG : G ⊆ A) (hD : 0 < D) (b : ℕ) :
    ∃ P ⊆ A, G ⊆ P ∧ P.card ≤ G.card + A.card/D ∧
      (∀ x, ∀ u ∈ hubs A G b D x, ∀ v ∈ ng A G b x u, Determines A P (4*b+1) v) ∧
      (∀ x, hubs A G b D x ⊆ comparable A P (5*b+1) x) := by
  obtain ⟨P,hP,hg,hc,hp⟩ := pack_comparisons hG hD (b+b)
  have h (x) (u) (hu : u ∈ hubs A G b D x) (v) (hv : v ∈ ng A G b x u) :
      Determines A P (4*b+1) v := by
    have hc' := (mem_hubs.mp hu).2.trans (card_le_card (neighbors_compare (mem_ng.mp hv).2))
    exact (hp _ (mem_ng.mp hv).1 hc').mono subset_rfl (by omega)
  refine ⟨P,hP,hg,hc,h,?_⟩
  intro x u hu
  obtain ⟨v,hv⟩ := card_pos.mp (hD.trans_le (mem_hubs.mp hu).2)
  have hr := ((mem_ng.mp hv).2.mono hg le_rfl).offset (h _ _ hu _ hv)
  exact mem_comparable.mpr ⟨(mem_hubs.mp hu).1,hr.mono subset_rfl (by omega)⟩


def low (A G : Finset (ZMod p)) (b D : ℕ) : Capped.Rows A D where
  N x u := (ng A G b x u).filter fun v => u ∉ hubs A G b D x ∧ v ∉ hubs A G b D x
  sub _ _ _ _ := (filter_subset _ _).trans (filter_subset _ _)
  symm x _ u hu v hv := by
    obtain ⟨hv,hn,hn'⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_ng.mpr ⟨hu,(mem_ng.mp hv).2.symm⟩,hn',hn⟩
  bound x _ u hu := by
    by_cases h : u ∈ hubs A G b D x
    · simp [h]
    have hd : (ng A G b x u).card < D := lt_of_not_ge fun h' => h (mem_hubs.mpr ⟨hu,h'⟩)
    exact (card_filter_le _ _).trans hd.le

theorem low_rule (x) (_ : x ∈ A) (u) (_ : u ∈ A) (v) (hv : v ∈ (low A G b D).N x u) :
    Rule A G b x u v :=
  (mem_ng.mp (mem_filter.mp hv).1).2

theorem exceptions (h : (∑ u ∈ A, ((low A G b D).N x u).card) < m) :
    ∃ E : Finset (ZMod p), E.card < m ∧ ∀ u ∈ A, ∀ v ∈ A, Rule A G b x u v →
      u+v ∉ E → u ∈ hubs A G b D x ∨ v ∈ hubs A G b D x := by
  let f := fun u => ((low A G b D).N x u).image (fun v => u+v)
  refine ⟨A.biUnion f,lt_of_le_of_lt
    (card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)) h,?_⟩
  intro u hu v hv hr he
  by_contra! hn
  exact he (mem_biUnion.mpr ⟨u,hu,mem_image.mpr
    ⟨v,mem_filter.mpr ⟨mem_ng.mpr ⟨hv,hr⟩,hn⟩,rfl⟩⟩)

/-- Simultaneous over every proved edge in the original seed. The
exceptional budget is paid per output sum for a whole row. -/
theorem alternative (hG : G ⊆ A) (hD : 0 < D) (hL : 0 < L) (hm : 0 < m) (b : ℕ) :
    ∃ P ⊆ A, G ⊆ P ∧
      P.card ≤ G.card + A.card/D + A.card/L + 2*(A.card*(D+D))/m + A.card/D ∧
      ∀ x ∈ A, Determines A P (10*b+3) x ∨
        (hubs A G b D x).card < L ∧
        (∀ u ∈ hubs A G b D x, Compare A P (5*b+1) x u ∧ ¬ Determines A P (4*b+1) u) ∧
        ∃ E : Finset (ZMod p), E.card < m ∧
          ∀ u ∈ A, ∀ v ∈ A, Rule A G b x u v → u+v ∉ E →
            (u ∈ hubs A G b D x ∧ Determines A P (4*b+1) v) ∨
            (v ∈ hubs A G b D x ∧ Determines A P (4*b+1) u) := by
  obtain ⟨Q,hQ,hg,hc,hq,hq'⟩ := pack_hubs hG hD b
  obtain ⟨B,hB,hsub,hc',hd⟩ := pack_comparisons hQ hL (5*b+1)
  have hGB := hg.trans hsub
  obtain ⟨P,hP,hbp,hc'',hp⟩ := (low A G b D).determine_large hB hD hm
    (fun x hx u hu v hv => (low_rule x hx u hu v hv).mono hGB le_rfl)
  have hqp := hsub.trans hbp
  refine ⟨P,hP,hGB.trans hbp,by omega,?_⟩
  intro x hx
  by_cases ht : Determines A P (10*b+3) x
  · exact .inl ht
  have hl : (∑ u ∈ A, ((low A G b D).N x u).card) < m :=
    lt_of_not_ge fun h => ht ((hp x hx h).mono subset_rfl (by omega))
  obtain ⟨E,he,he'⟩ := exceptions hl
  refine .inr ⟨?_,?_,E,he,?_⟩
  · exact lt_of_not_ge fun h => ht ((hd x hx
      (h.trans (card_le_card (hq' x)))).mono hbp (by omega))
  · intro u hu
    have hh := (mem_comparable.mp (hq' x hu)).2.mono hqp le_rfl
    exact ⟨hh,fun hd => ht ((hh.use hd).mono subset_rfl (by omega))⟩
  intro u hu v hv hr hn
  rcases he' _ hu _ hv hr hn with hu'|hv'
  · exact .inl ⟨hu',(hq x u hu' v (mem_ng.mpr ⟨hv,hr⟩)).mono hqp le_rfl⟩
  exact .inr ⟨hv',(hq x v hv' u (mem_ng.mpr ⟨hu,hr.symm⟩)).mono hqp le_rfl⟩

theorem contains (hH : ∀ y ∈ H, Determines A G b y) (hD : D ≤ H.card) :
    comparable A G a x ⊆ hubs A G (a+b+2) D x := by
  intro z hz
  obtain ⟨hz,hc⟩ := mem_comparable.mp hz
  refine mem_hubs.mpr ⟨hz,hD.trans (card_le_card ?_)⟩
  intro y hy
  have hd := hH _ hy
  exact mem_ng.mpr ⟨hd.mem,hc.rule hd hz hd.mem rfl⟩

end Joint
end
end Spot.Blueprint

