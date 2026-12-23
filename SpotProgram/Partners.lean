module

public import SpotProgram.Saturation

@[expose] public section

/-!
Choose one small component of H that forces an alternative inside that
component for every partner of almost every low-degree row.
-/

namespace Spot.Blueprint

open Finset
open scoped Pointwise

variable {p : ℕ}
variable {R H X D J A : Finset (ZMod p)} {s L T : ℕ} {x y : ZMod p}

/-- A value directly determined from three elements of H. -/
def FromThree (H : Finset (ZMod p)) (x : ZMod p) : Prop :=
  ∃ y ∈ H, ∃ u ∈ H, ∃ v ∈ H, x+y = u+v

/-- Move the partner y to another point of J, keeping the row in R. -/
def SplitIn (R J : Finset (ZMod p)) (x y : ZMod p) : Prop :=
  ∃ u ∈ R, ∃ v ∈ J, x+y = u+v ∧ y ≠ v

/-- Includes x itself whenever x belongs to R and H is nonempty. -/
noncomputable def neighbors (R H : Finset (ZMod p)) (x : ZMod p) : Finset (ZMod p) := by
  classical
  exact R.filter (Linked H x)

theorem mem_neighbors : y ∈ neighbors R H x ↔ y ∈ R ∧ Linked H x y := by
  classical
  exact mem_filter

noncomputable def lost (R H : Finset (ZMod p)) (x : ZMod p) : Finset (ZMod p) := by
  classical
  exact H.filter fun y => ¬SplitIn R H x y

/-- No choice of representation or ordering of the sum buckets is needed.
A missing split forces a sum in R+R, and this sum identifies its input. -/
theorem lost_bound (hA : Green27.NoUniqueSums (R ∪ H)) (hX : X ⊆ R)
    (hn : ∀ x ∈ X, ¬FromThree H x) :
    (∑ x ∈ X, (lost R H x).card) ≤ (R+R).card := by
  classical
  let E := (X ×ˢ H).filter fun e => ¬SplitIn R H e.1 e.2
  have hE : E.card = ∑ x ∈ X, (lost R H x).card := by
    simp only [E,lost,card_filter,sum_product]
  rw [← hE]
  apply card_le_card_of_injOn (fun e => e.1+e.2)
  · rintro ⟨x,y⟩ he
    obtain ⟨h,ns⟩ := mem_filter.mp he
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨u,hu,v,hv,eq,ne⟩ := hA x (mem_union_left _ (hX hx)) y (mem_union_right _ hy)
    rcases mem_union.mp hu with hu|hu <;> rcases mem_union.mp hv with hv|hv
    · exact mem_add.mpr ⟨u,hu,v,hv,eq.symm⟩
    · exact False.elim (ns ⟨u,hu,v,hv,eq,fun h' =>
        ne (.inl ⟨add_right_cancel (eq.trans (by rw [← h'])), h'⟩)⟩)
    · have eq' := eq.trans (add_comm _ _)
      exact False.elim (ns ⟨v,hv,u,hu,eq',fun h' =>
        ne (.inr ⟨add_right_cancel (eq'.trans (by rw [← h'])), h'⟩)⟩)
    · exact False.elim (hn x hx ⟨y,hy,u,hu,v,hv,eq⟩)
  · rintro ⟨x,y⟩ he ⟨u,v⟩ he' eq
    obtain ⟨_,ns⟩ := mem_filter.mp he
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp he').1
    change x+y = u+v at eq
    have ey : y = v := by
      by_contra h
      exact ns ⟨u,hX hu,v,hv,eq,h⟩
    subst v
    exact Prod.ext (add_right_cancel eq) rfl

private def FailsOn (R : Finset (ZMod p)) (x : ZMod p) (J : Finset (ZMod p)) : Prop :=
  ∃ y ∈ J, ¬SplitIn R J x y

/-- Each failing cell has a distinct witness among the missing splits
and the sources escaping by one of the row's shifts. -/
private theorem failing_cells_bound
    (hT : 0 < T) (hsat : ∀ d, (escapes H D s d).card * T ≤ H.card)
    (hdeg : (neighbors R H x).card ≤ L) :
    letI := Classical.propDecidable
    ((smallCells H D s).filter (FailsOn R x)).card ≤
      (lost R H x).card + L * (H.card / T) := by
  classical
  let E := (neighbors R H x).biUnion fun u => escapes H D s (u-x)
  have hE : E.card ≤ L * (H.card / T) := by
    apply le_trans _ (Nat.mul_le_mul_right _ hdeg)
    exact card_biUnion_le_card_mul _ _ _ fun u _ => (Nat.le_div_iff_mul_le hT).mpr (hsat _)
  have hsub : ((smallCells H D s).filter (FailsOn R x)) ⊆
      (lost R H x ∪ E).image (cell H D) := by
    intro J hJ
    obtain ⟨hm,y,hy,hn⟩ := mem_filter.mp hJ
    obtain ⟨_,hJH,hs,he⟩ := smallCells_spec hm
    refine mem_image.mpr ⟨y,?_,he y hy⟩
    by_cases h : SplitIn R H x y
    · obtain ⟨u,hu,v,hv,eq,ne⟩ := h
      have hnv : v ∉ J := fun h' => hn ⟨u,hu,v,h',eq,ne⟩
      have e : y - (u-x) = v := by
        calc
          _ = x+y-u := by abel
          _ = v := by rw [eq]; abel
      refine mem_union_right _ (mem_biUnion.mpr ⟨u,
        mem_neighbors.mpr ⟨hu,y,hJH hy,v,hv,eq⟩, mem_filter.mpr ⟨hJH hy,?_⟩⟩)
      rw [he y hy,e]
      exact ⟨hs,hv,hnv⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hJH hy,h⟩)
  exact (card_le_card hsub).trans (card_image_le.trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hE _)))

/-- One common partner component, paying just once for the globally
exceptional sums R+R. -/
theorem common_partner (hA : Green27.NoUniqueSums (R ∪ H))
    (hT : 0 < T) (hsat : ∀ d, (escapes H D s d).card * T ≤ H.card)
    (hne : (smallCells H D s).Nonempty) (L : ℕ) :
    ∃ J ∈ smallCells H D s, ∃ F ⊆ R,
      F.card * (smallCells H D s).card ≤ (R+R).card + R.card * (L * (H.card/T)) ∧
      ∀ x ∈ R, x ∈ F ∨ FromThree H x ∨ L ≤ (neighbors R H x).card ∨
        ∀ y ∈ J, SplitIn R J x y := by
  classical
  let X := R.filter fun x => ¬FromThree H x ∧ (neighbors R H x).card < L
  let C := smallCells H D s
  let bad (J : Finset (ZMod p)) := X.filter fun x => FailsOn R x J
  have hX : X ⊆ R := filter_subset _ _
  obtain ⟨J,hJ,hmin⟩ := C.exists_min_image (fun I => (bad I).card) hne
  refine ⟨J,hJ,bad J,(filter_subset _ _).trans hX,?_,?_⟩
  · calc
      _ = ∑ _I ∈ C, (bad J).card := by simp [C,mul_comm]
      _ ≤ ∑ I ∈ C, (bad I).card := sum_le_sum hmin
      _ = ∑ x ∈ X, (C.filter (FailsOn R x)).card := by
        simp only [bad,card_filter]
        rw [sum_comm]
      _ ≤ ∑ x ∈ X, ((lost R H x).card + L * (H.card/T)) :=
        sum_le_sum fun x hx => failing_cells_bound hT hsat (mem_filter.mp hx).2.2.le
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,smul_eq_mul]
        exact Nat.add_le_add (lost_bound hA hX (fun _ hx => (mem_filter.mp hx).2.1))
          (Nat.mul_le_mul_right _ (card_le_card hX))
  · intro x hx
    by_cases h : FromThree H x
    · exact .inr (.inl h)
    by_cases hd : L ≤ (neighbors R H x).card
    · exact .inr (.inr (.inl hd))
    by_cases hf : FailsOn R x J
    · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h,lt_of_not_ge hd⟩, hf⟩)
    · exact .inr (.inr (.inr fun y hy => by
        by_contra hh
        exact hf ⟨y,hy,hh⟩))

end Spot.Blueprint
