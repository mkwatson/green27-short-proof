module

public import SpotProgram.ColorProfile
public import SpotProgram.InverseSeed

@[expose] public section

/-!
# A prime-field family with the full rectangle property

A minimal set with alternatives for doubles gives a square of labels.
A closed rectangle would have to use every row in both projections,
or contain an entire row on one side.
-/
namespace Green27.Square
open Finset Real Spot.Inverse
open scoped Pointwise Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime]
  {S U V : Finset (ZMod p)} {a i k : ZMod p}

def Balanced (S : Finset (ZMod p)) :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x+x = y+z ∧ y ≠ x

structure Core (S : Finset (ZMod p)) : Prop where
  nonempty : S.Nonempty
  balanced : Balanced S
  minimal : ∀ D ⊆ S, D.Nonempty → Balanced D → S.card ≤ D.card

lemma core (hp : 3 ≤ p) : ∃ S ⊆ Binary.seed p, Core S := by
  let B := Binary.seed p
  let sets := B.powerset.filter fun D => D.Nonempty ∧ Balanced D
  have hb : B ∈ sets := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),
    ⟨0,Binary.zero_mem _⟩, Binary.balanced hp⟩
  obtain ⟨C,hC,hm⟩ := sets.exists_min_image Finset.card ⟨B,hb⟩
  obtain ⟨hs,hne,h⟩ := mem_filter.mp hC
  have hCB := mem_powerset.mp hs
  exact ⟨C,hCB,hne,h,fun D hD hn h' =>
    hm D (mem_filter.mpr ⟨mem_powerset.mpr (hD.trans hCB),hn,h'⟩)⟩

lemma Core.two (h : Core S) : 2 ≤ S.card := by
  obtain ⟨i,hi⟩ := h.nonempty
  obtain ⟨j,hj,_,_,_,hne⟩ := h.balanced i hi
  exact one_lt_card.mpr ⟨_,hj,_,hi,hne⟩

def code (a : ZMod p) (z : ZMod p × ZMod p) := z.1+a*z.2
def square (S : Finset (ZMod p)) (a : ZMod p) := (S ×ˢ S).image (code a)
def row (S : Finset (ZMod p)) (a : ZMod p) (U : Finset (ZMod p)) (i : ZMod p) :=
  S.filter fun j => i+a*j ∈ U
def proj (S : Finset (ZMod p)) (a : ZMod p) (U : Finset (ZMod p)) :=
  S.filter fun i => (row S a U i).Nonempty

def Closed (S : Finset (ZMod p)) (a : ZMod p) (U V : Finset (ZMod p)) :=
  ∀ x ∈ U, ∀ y ∈ V, ∀ r ∈ square S a, ∀ s ∈ square S a, x+y = r+s →
    (r ∈ U ∧ s ∈ V) ∨ (s ∈ U ∧ r ∈ V)

lemma Closed.symm (h : Closed S a U V) : Closed S a V U := by
  intro x hx y hy r hr s hs he
  rcases h y hy x hx r hr s hs ((add_comm _ _).trans he) with h|h
  · exact .inr ⟨h.2,h.1⟩
  · exact .inl ⟨h.2,h.1⟩

lemma mem_square {j : ZMod p} (hi : i ∈ S) (hj : j ∈ S) : i+a*j ∈ square S a :=
  mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,rfl⟩

lemma mem_proj {j : ZMod p} (hi : i ∈ S) (hj : j ∈ S) (hu : i+a*j ∈ U) :
    i ∈ proj S a U := mem_filter.mpr ⟨hi,⟨j,mem_filter.mpr ⟨hj,hu⟩⟩⟩

lemma proj_nonempty (hU : U ⊆ square S a) (hu : U.Nonempty) :
    (proj S a U).Nonempty := by
  obtain ⟨x,hx⟩ := hu
  obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp (hU hx)
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  exact ⟨i,mem_proj hi hj hx⟩

/-- An index occurring only on the first side forces its row on that side
to have alternatives for all doubles. -/
lemma Closed.inclusion (h : Closed S a U V) (hc : Core S) (ha : a ≠ 0)
    (hV : V ⊆ square S a) (hv : V.Nonempty) (hu : U.card < S.card) :
    proj S a U ⊆ proj S a V := by
  intro i hi
  by_contra hn
  obtain ⟨hi,hr⟩ := mem_filter.mp hi
  obtain ⟨k,hk⟩ := proj_nonempty hV hv
  obtain ⟨hk,l,hl⟩ := mem_filter.mp hk
  obtain ⟨hl,hv'⟩ := mem_filter.mp hl
  have hb : Balanced (row S a U i) := by
    intro j hj
    obtain ⟨hj,hu'⟩ := mem_filter.mp hj
    have hkj : k+a*j ∈ V := by
      rcases h _ hu' _ hv' _ (mem_square hi hl) _ (mem_square hk hj) (by abel) with ht|ht
      · exact ht.2
      · exact (hn (mem_proj hi hl ht.2)).elim
    obtain ⟨r,hrt,s,hst,he,hn'⟩ := hc.balanced j hj
    have aux (r s) (hr' : r ∈ S) (hs : s ∈ S) (he' : j+j = r+s) :
        r ∈ row S a U i := by
      have eq : (i+a*j)+(k+a*j) = (i+a*r)+(k+a*s) := by
        rw [add_add_add_comm,add_add_add_comm i _ k (a*s),← mul_add,← mul_add,he']
      rcases h _ hu' _ hkj _ (mem_square hi hr') _ (mem_square hk hs) eq with ht|ht
      · exact mem_filter.mpr ⟨hr',ht.1⟩
      · exact (hn (mem_proj hi hr' ht.2)).elim
    exact ⟨r,aux r s hrt hst he,s,aux s r hst hrt (he.trans (add_comm _ _)),he,hn'⟩
  have hmin := hc.minimal _ (filter_subset _ _) hr hb
  have hs : (row S a U i).image (fun j => i+a*j) ⊆ U :=
    image_subset_iff.mpr fun _ hj => (mem_filter.mp hj).2
  have hm := card_le_card hs
  rw [card_image_of_injective _ (fun _ _ he => mul_left_cancel₀ ha (add_left_cancel he))] at hm
  exact hu.not_ge (hmin.trans hm)

lemma proj_card (hin : Set.InjOn (code a) ↑(S ×ˢ S))
    (U : Finset (ZMod p)) : (proj S a U).card ≤ U.card := by
  have hm (i) (hi : i ∈ proj S a U) : ∃ j ∈ S, i+a*j ∈ U := by
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    exact ⟨j,mem_filter.mp hj⟩
  choose! f hf hg using hm
  let g := fun i => i+a*f i
  have hg' : Set.InjOn g ↑(proj S a U) := by
    intro i hi j hj he
    have := hin (show (i,f i) ∈ S ×ˢ S from mem_product.mpr ⟨(mem_filter.mp hi).1,hf i hi⟩)
      (show (j,f j) ∈ S ×ˢ S from mem_product.mpr ⟨(mem_filter.mp hj).1,hf j hj⟩) he
    exact congrArg Prod.fst this
  exact (card_image_of_injOn hg').symm.le.trans (card_le_card (image_subset_iff.mpr hg))

theorem escapes (hc : Core S) (ha : a ≠ 0) (hin : Set.InjOn (code a) ↑(S ×ˢ S)) :
    Escapes (square S a) S.card := by
  intro U hU V hV hu hv hu' hv'
  by_contra! h
  have hh : Closed S a U V := h
  have h₁ := hh.inclusion hc ha hV hv hu'
  have h₂ := hh.symm.inclusion hc ha hU hu hv'
  have hb : Balanced (proj S a U) := by
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
    obtain ⟨l,hl⟩ := (mem_filter.mp (h₁ hi)).2
    obtain ⟨hj,hx⟩ := mem_filter.mp hj
    obtain ⟨hl,hy⟩ := mem_filter.mp hl
    obtain ⟨r,hr,s,hs,he,hn⟩ := hc.balanced i (mem_filter.mp hi).1
    have eq : i+a*j+(i+a*l) = r+a*j+(s+a*l) := by
      rw [add_add_add_comm,add_add_add_comm r _ s _,he]
    rcases hh _ hx _ hy _ (mem_square hr hj) _ (mem_square hs hl) eq with ht|ht
    · exact ⟨r,mem_proj hr hj ht.1,s,h₂ (mem_proj hs hl ht.2),he,hn⟩
    · exact ⟨r,h₂ (mem_proj hr hj ht.2),s,mem_proj hs hl ht.1,he,hn⟩
  exact hu'.not_ge ((hc.minimal _ (filter_subset _ _) (proj_nonempty hU hu) hb).trans
    (proj_card hin _))

end
end Green27.Square
