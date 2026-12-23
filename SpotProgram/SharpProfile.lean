module

public import SpotProgram.Square

@[expose] public section

/-!
# Separating the two coordinates of a square

The excluded slopes are ratios of differences between labels.
-/
namespace Green27.Square
open Finset Real Filter
open scoped Pointwise Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {S : Finset (ZMod p)} {a : ZMod p}

lemma slope (hne : S.Nonempty) (h : S.card ^ 4 < p) :
    ∃ a : ZMod p, a ≠ 0 ∧ Set.InjOn (code a) ↑(S ×ˢ S) := by
  let B := (S-S)/(S-S)
  have hb : B.card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    apply lt_of_le_of_lt _ h
    rw [show (4:ℕ) = 2+2 by decide,pow_add,sq]
    exact card_div_le.trans (Nat.mul_le_mul card_sub_le card_sub_le)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hb
  have hz : 0 ∈ S-S := by
    obtain ⟨x,hx⟩ := hne
    simpa using sub_mem_sub hx hx
  refine ⟨a,fun he => ha (by rw [he]; simpa [B] using div_mem_div hz hz),?_⟩
  rintro ⟨i,j⟩ hij ⟨r,s⟩ hrs he
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  obtain ⟨hr,hs⟩ := mem_product.mp hrs
  change i+a*j = r+a*s at he
  by_cases hjs : j=s
  · subst s
    exact Prod.ext (add_right_cancel he) rfl
  have he' : a = (r-i)/(j-s) := by
    rw [eq_div_iff (sub_ne_zero.mpr hjs),mul_sub]
    linear_combination he
  exact (ha (he'.symm ▸ div_mem_div (sub_mem_sub hr hi) (sub_mem_sub hj hs))).elim

lemma square_noUnique (hc : Core S) (ha : a ≠ 0) (hin : Set.InjOn (code a) ↑(S ×ˢ S)) :
    NoUniqueSums (square S a) := by
  have h2 := hc.two
  have he := escapes hc ha hin
  intro x hx y hy
  obtain ⟨u,hu,v,hv,r,hr,s,hs,heq,hn⟩ := he {x} (singleton_subset_iff.mpr hx)
    {y} (singleton_subset_iff.mpr hy) (singleton_nonempty _) (singleton_nonempty _)
    (by rw [card_singleton]; omega) (by rw [card_singleton]; omega)
  obtain rfl := mem_singleton.mp hu
  obtain rfl := mem_singleton.mp hv
  refine ⟨_,hr,_,hs,heq,?_⟩
  simpa only [mem_singleton,eq_comm] using hn

end
end Green27.Square
