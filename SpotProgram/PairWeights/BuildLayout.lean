module

public import SpotProgram.PairWeights.ShiftNet
public import SpotProgram.PairWeights.Residual

@[expose] public section

/-! Installing the optimized neighborhoods. The score pays for all the
selected centers at once. The roots can simply be included at every scale. -/
namespace Green27.PairWeights.Atlas
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {n t J : ℕ}

theorem layout (d : First A n) (reg : Window n t J) (hj : 10 ≤ J) :
    Nonempty (Layout d t J) := by
  let s := Ico J (top n)
  let D := density (K n) t
  have hd : 0 < D := (Nat.cast_pos.mpr (K_pos reg.positive)).trans_le reg.k_le_d
  let small (i : d.p.S) := ∀ j ∈ s,
    ((near d t j i).card : ℝ) * (D * ((2:ℝ)^j)^2) ≤ d.I.card
  have selection : ∃ C : ℕ → Finset d.p.S,
      (∑ j ∈ s, ((C j).card : ℝ) / ((2:ℝ)^j)^3) ≤ 6*D ∧
      ∀ i ∈ d.I, (∃ j ∈ s, ∃ y ∈ C j, ∃ u ∈ near d t j y, u ∈ near d t j i) ∨ small i := by
    rcases d.sizes with he|⟨hk,hm⟩
    · exact ⟨fun _ => ∅,by simpa using (show 0 ≤ 6*D by positivity),
        fun i hi => False.elim (by simp [he] at hi)⟩
    have hI : 0 < (d.I.card : ℝ) := Nat.cast_pos.mpr ((K_pos reg.positive).trans_le hk)
    have hM : (Fintype.card d.p.S : ℝ) ≤ 3*d.I.card := by
      rw [Fintype.card_coe]
      exact_mod_cast hm
    obtain ⟨C,hc,h⟩ := score_net s (near d t) hI hd hM (near_anti d t)
    exact ⟨C,hc,fun i _ => h i⟩
  obtain ⟨C,hc,h⟩ := selection
  let R := d.I.filter small
  let names (j : ℕ) := (C j ∪ d.roots).image Subtype.val
  refine ⟨⟨names,R.image Subtype.val,?_,?_,?_,⟨R,filter_subset _ _,rfl,?_⟩⟩⟩
  · exact fun _ => image_subset_iff.mpr fun i _ => d.p.sub i.property
  · intro j hj'
    have hs : ((C j).card : ℝ) / ((2:ℝ)^j)^3 ≤ 6*D :=
      (single_le_sum (f:=fun k => ((C k).card : ℝ) / ((2:ℝ)^k)^3)
        (fun _ _ => by positivity) hj').trans hc
    have hC := (div_le_iff₀ (by positivity : 0 < ((2:ℝ)^j)^3)).mp hs
    have hR : (d.roots.card:ℝ) ≤ 4*D :=
      (show (d.roots.card:ℝ) ≤ 4*K n by exact_mod_cast d.small).trans
        (mul_le_mul_of_nonneg_left reg.k_le_d (by norm_num))
    have hm : (names j).card ≤ (C j).card + d.roots.card :=
      card_image_le.trans (card_union_le _ _)
    refine (Nat.cast_le.mpr hm).trans ?_
    rw [Nat.cast_add]
    have hu : D ≤ D*((2:ℝ)^j)^3 := le_mul_of_one_le_right hd.le
      (one_le_pow₀ (one_le_pow₀ (by norm_num)))
    change _ ≤ 10*(D*((2:ℝ)^j)^3)
    linarith only [hd,hC,hR,hu]
  · intro i hi
    rcases mem_union.mp hi with hi|hi
    · rcases h _ hi with ⟨j,hj',y,hy,u,huy,hui⟩|hs
      · exact .inr ⟨j,hj',_,mem_image_of_mem _ (mem_union_left _ hy),meeting d huy hui⟩
      exact .inl (mem_image_of_mem _ (mem_filter.mpr ⟨hi,hs⟩))
    · refine .inr ⟨J,mem_Ico.mpr ⟨le_rfl,reg.j_lt⟩,_,mem_image_of_mem _ (mem_union_right _ hi),?_⟩
      rw [sub_self]
      exact zero_mem_nsmul (Color.signed_zero _)
  · intro i hi
    obtain ⟨hI,hsmall⟩ := mem_filter.mp hi
    obtain ⟨B,hB,hsources,hrow⟩ := d.exceptions i hI
    obtain ⟨Y,hy,hm,hout,hdeg⟩ := residual_count reg hj d.I i B hB
      (Net.sources d.I d.err i) hsources (fun j => near d t j i)
      (fun _ _ => sources_near d reg.tpos) hsmall
    refine ⟨Y,hy,hm,fun c u => (card_le_card ?_).trans (hdeg u)⟩
    intro y hy'
    obtain ⟨hy',hc⟩ := mem_filter.mp hy'
    have hs := hrow y (hy hy') (hout y hy') c
    rw [hc] at hs
    exact mem_inter.mpr ⟨hy',hs⟩

end
end Green27.PairWeights.Atlas
