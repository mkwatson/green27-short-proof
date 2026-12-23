module

public import SpotProgram.Joint

@[expose] public section

/-!
# Partner components stable under an arbitrary small set of extra labels

One mark set is chosen before the determination hypotheses are applied.
The same components can then be tested simultaneously against each row
of the joint alternative, even if the neighboring labels differ by row.
-/

namespace Spot.Blueprint.Joint
open Finset
open scoped Pointwise Classical
noncomputable section

variable {p : ℕ} {A B C E G J H P X : Finset (ZMod p)}
    {s T L a b m D : ℕ} {x z y : ZMod p} {F : Finset (Finset (ZMod p))}

def openPoints (A B C : Finset (ZMod p)) (s : ℕ) :=
  A.filter fun y => (cell A (B-B) y).card ≤ s ∧
    ∃ v ∈ A, y-v ∈ C-C ∧ v ∉ cell A (B-B) y

theorem gain :
    cellScore A (B-B) s + (openPoints A B C s).card ≤
      cellScore A ((B ∪ C)-(B ∪ C)) s := by
  unfold cellScore openPoints
  rw [card_filter,← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  have hsub : cell A (B-B) y ⊆ cell A ((B ∪ C)-(B ∪ C)) y :=
    cell_mono (sub_subset_sub subset_union_left subset_union_left)
  have := card_le_card hsub
  have := card_pos.mpr (show (cell A (B-B) y).Nonempty from
    ⟨y,mem_cell.mpr ⟨hy,.refl _⟩⟩)
  split
  · rename_i he
    obtain ⟨hs,v,hv,hd,hn⟩ := he
    have hnew : v ∈ cell A ((B ∪ C)-(B ∪ C)) y :=
      mem_cell.mpr ⟨hv,.edge hy hv (sub_subset_sub subset_union_right subset_union_right hd)⟩
    have := card_lt_card (show cell A (B-B) y ⊂ cell A ((B ∪ C)-(B ∪ C)) y from
      ⟨hsub,fun h => hn (h hnew)⟩)
    omega
  · omega

/-- Pay for a whole set at a time. No factor involving the number of
differences in the proposed set C occurs in the escape bound. -/
theorem stable (A : Finset (ZMod p)) (hne : A.Nonempty) (s L : ℕ) (ht : 0 < T) :
    ∃ B ⊆ A, B.card ≤ s*T*L ∧ ∀ C ⊆ A, C.card ≤ L →
      (openPoints A B C s).card ≤ A.card/T := by
  let f := fun B => cellScore A (B-B) s
  let R := A.powerset.filter fun B => B.card * A.card ≤ f B * T * L
  obtain ⟨B,hB,hmax⟩ := R.exists_max_image f ⟨∅,by simp [R]⟩
  obtain ⟨hb,hc⟩ := mem_filter.mp hB
  have hBA := mem_powerset.mp hb
  refine ⟨B,hBA,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hne)
    calc
      _ ≤ _ := hc
      _ ≤ A.card * s * T * L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cellScore_le)
      _ = _ := by ring
  intro C hC hL
  by_contra! hh
  have hh' := (Nat.div_lt_iff_lt_mul ht).mp hh
  have hs : f B + (openPoints A B C s).card ≤ f (B ∪ C) := gain
  have hr : B ∪ C ∈ R := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hBA hC),?_⟩
    calc
      _ ≤ (B.card + L)*A.card := Nat.mul_le_mul_right _
        ((card_union_le _ _).trans (Nat.add_le_add_left hL _))
      _ = B.card * A.card + A.card * L := by ring
      _ ≤ f B * T * L + (openPoints A B C s).card * T * L :=
        Nat.add_le_add hc (Nat.mul_le_mul_right _ hh'.le)
      _ = (f B + (openPoints A B C s).card) * T * L := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)
  have hp : 0 < (openPoints A B C s).card := lt_of_le_of_lt (Nat.zero_le _) hh
  exact (not_lt.mpr (hmax _ hr)) ((Nat.lt_add_of_pos_right hp).trans_le hs)

/-- No translation by C-C can carry a point of J outside J and stay in A. -/
def Sealed (A C J : Finset (ZMod p)) : Prop :=
  ∀ y ∈ J, ∀ v ∈ A, y-v ∈ C-C → v ∈ J

theorem unsealed (hf : F ⊆ smallCells A (B-B) s) :
    (F.filter fun J => ¬Sealed A C J).card ≤ (openPoints A B C s).card := by
  refine le_trans ?_ (card_image_le (f:=cell A (B-B)) (s:=openPoints A B C s))
  apply card_le_card
  intro J hJ
  obtain ⟨hm,h⟩ := mem_filter.mp hJ
  obtain ⟨_,hsub,hsize,he⟩ := smallCells_spec (hf hm)
  unfold Sealed at h
  push Not at h
  obtain ⟨y,hy,v,hv,hd,hv'⟩ := h
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hsub hy,by rw [he _ hy]; exact
    ⟨hsize,v,hv,hd,hv'⟩⟩,he _ hy⟩

theorem split (ha : Green27.NoUniqueSums A) (hca : C ⊆ A) (hz : z ∈ C)
    (hJ : J ⊆ A) (hy : y ∈ J) (hs : Sealed A C J)
    (he : ∀ u ∈ A, ∀ v ∈ A, z+y = u+v → u ∈ C ∨ v ∈ C) :
    SplitIn C J z y := by
  obtain ⟨u,hu,v,hv,e,hn⟩ := ha _ (hca hz) _ (hJ hy)
  rcases he _ hu _ hv e with h|h
  · have hd : y-v = u-z := by rw [sub_eq_sub_iff_add_eq_add]; rwa [add_comm y]
    exact ⟨u,h,v,hs _ hy _ hv (hd.symm ▸ sub_mem_sub h hz),e,fun h' =>
      hn (.inl ⟨add_right_cancel (e.trans (by rw [h'])),h'⟩)⟩
  · have hd : y-u = v-z := by rw [sub_eq_sub_iff_add_eq_add]; rwa [add_comm y,add_comm v]
    exact ⟨v,h,u,hs _ hy _ hu (hd.symm ▸ sub_mem_sub h hz),e.trans (add_comm _ _),fun h' =>
      hn (.inr ⟨add_right_cancel (e.trans (by rw [h',add_comm u])),h'⟩)⟩


theorem spoil (hf : F ⊆ smallCells A (B-B) s)
    (hs : ∀ J ∈ F, Sealed A C J) (E : Finset (ZMod p)) :
    (F.filter fun J => (E ∩ (C+J)).Nonempty).card ≤ E.card := by
  let U := F.filter fun J => (E ∩ (C+J)).Nonempty
  have h (I : U) : ∃ x ∈ E, x ∈ C+I.val := by
    obtain ⟨x,hx⟩ := (mem_filter.mp I.property).2
    exact ⟨x,mem_inter.mp hx⟩
  choose f hE hu using h
  rw [← Fintype.card_coe,← Fintype.card_coe E]
  apply Fintype.card_le_of_injective (fun I : U => (⟨f I,hE I⟩ : E))
  intro I J he
  have he' : f I = f J := congrArg Subtype.val he
  obtain ⟨z,hz,y,hy,ei⟩ := mem_add.mp (hu I)
  obtain ⟨a,ha,v,hv,ej⟩ := mem_add.mp (hu J)
  have hI := (mem_filter.mp I.property).1
  have hJ := (mem_filter.mp J.property).1
  have hv' := (smallCells_spec (hf hJ)).2.1 hv
  have hd : y-v = a-z := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm y]
    exact ei.trans (he'.trans ej.symm)
  have hvi := hs _ hI _ hy _ hv' (hd.symm ▸ sub_mem_sub ha hz)
  exact Subtype.ext (((smallCells_spec (hf hI)).2.2.2 _ hvi).symm.trans
    ((smallCells_spec (hf hJ)).2.2.2 _ hv))

/-- Keep a common subfamily for the entire product of rows and partners. -/
theorem common (hf : F ⊆ smallCells A (B-B) s)
    (hopen : (openPoints A B C s).card ≤ A.card/T)
    (E : Finset (ZMod p)) :
    ∃ U ⊆ F, F.card ≤ U.card + A.card/T + E.card ∧
      ∀ J ∈ U, Sealed A C J ∧ ∀ z ∈ C, ∀ y ∈ J, z+y ∉ E := by
  let W := F.filter (Sealed A C)
  let V := W.filter fun J => (E ∩ (C+J)).Nonempty
  have hw : W ⊆ F := filter_subset _ _
  have hv : V ⊆ W := filter_subset _ _
  have hc : V.card ≤ E.card := spoil (hw.trans hf) (fun _ h => (mem_filter.mp h).2) E
  have hc' : F.card ≤ W.card + A.card/T := by
    have hh := (unsealed (C:=C) hf).trans hopen
    exact (card_filter_add_card_filter_not (s:=F) (Sealed A C)).symm.le.trans
      (Nat.add_le_add_left hh _)
  refine ⟨W \ V,sdiff_subset.trans hw,?_,?_⟩
  · have := card_sdiff_add_card_eq_card hv
    omega
  intro J hJ
  obtain ⟨hW,hV⟩ := mem_sdiff.mp hJ
  refine ⟨(mem_filter.mp hW).2,fun z hz y hy he => ?_⟩
  exact hV (mem_filter.mpr ⟨hW,_,mem_inter.mpr ⟨he,add_mem_add hz hy⟩⟩)

def cost (n g D L m : ℕ) := g + n/D + n/L + 2*(n*(D+D))/m + n/D

/-- Alternative uniform over every short comparison, with all affected
cells charged once for the entire neighborhood. -/
theorem simultaneous (ha : Green27.NoUniqueSums A) (hG : G ⊆ A)
    (hD : 0 < D) (hL : 0 < L) (hm : 0 < m)
    (hB : ∀ C ⊆ A, C.card ≤ L → (openPoints A B C s).card ≤ A.card/T)
    (hf : F ⊆ smallCells A (B-B) s) (hF : ∀ J ∈ F, J ⊆ H)
    (hH : ∀ y ∈ H, Determines A G b y) (hd : D ≤ H.card) (a : ℕ) :
    ∃ P ⊆ A, G ⊆ P ∧ P.card ≤ cost A.card G.card D L m ∧
      ∀ x ∈ A, Determines A P (10*(a+b+2)+3) x ∨
        ∃ C ⊆ A, C.card < L ∧ comparable A G a x ⊆ C ∧
          ∃ U ⊆ F, F.card ≤ U.card + A.card/T + m ∧
            ∀ J ∈ U, ∀ z ∈ comparable A G a x, ∀ y ∈ J, SplitIn C J z y := by
  obtain ⟨P,hP,hg,hc,h⟩ := alternative hG hD hL hm (a+b+2)
  refine ⟨P,hP,hg,hc,?_⟩
  intro x hx
  rcases h _ hx with hx'|⟨hc',_,E,he,he'⟩
  · exact .inl hx'
  let C := hubs A G (a+b+2) D x
  have hC : C ⊆ A := filter_subset _ _
  have hsub : comparable A G a x ⊆ C := contains hH hd
  obtain ⟨U,hU,hn,hu⟩ := common hf (hB C hC hc'.le) E
  refine .inr ⟨C,hC,hc',hsub,U,hU,hn.trans (Nat.add_le_add_left he.le _),?_⟩
  intro J hJ z hz y hy
  obtain ⟨hs,hno⟩ := hu J hJ
  refine split ha hC (hsub hz) (smallCells_spec (hf (hU hJ))).2.1 hy hs ?_
  intro u hu v hv eq
  have hr := (mem_comparable.mp hz).2.rule (hH _ (hF _ (hU hJ) hy)) hu hv eq
  exact (he' _ hu _ hv hr (eq ▸ hno _ (hsub hz) _ hy)).imp And.left And.left

end
end Spot.Blueprint.Joint

