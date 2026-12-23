module

public import SpotProgram.PairWeights.RadiusRun

@[expose] public section

/-! A weighted packing inequality. The number of names at level i is
discounted by 256^i. The radius is charged with the reciprocal trend. -/
namespace Green27.PairWeights.Radius
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {d : Base G} {A E U P R : Finset G} {j k c r : ℕ}

def total (d : Base G) (b j : ℕ) (E P : Finset G) :=
  2 • (b^j • (E + signed P) + ∑ i ∈ range (j+1), b^i • d.Z i)

def weight (d : Base G) (j : ℕ) : ℝ :=
  ∑ i ∈ range j, ((d.F (i+1)).card : ℝ) / 256^(i+1)

lemma bottom (h : Layer d A 0 E) (b c : ℕ) :
    ∃ Q : Finset G, Q.card ≤ 1 + 2*c + excess d 0 E c ∧ A ⊆ Q + total d b 0 E ∅ := by
  obtain ⟨T,hp,ht⟩ := largest d 0 E
  have ht0 : total d b 0 E ∅ = 2 • E + 2 • d.Z 0 := by
    have hz : signed (∅ : Finset G) = 0 := by change _ = {0}; simp [signed]
    simp [total,hz]
  have hz : 0 ∈ 2 • d.Z 0 := zero_mem_nsmul (d.pad _)
  refine ⟨insert 0 T,by have := card_insert_le (0:G) T; unfold excess; omega,?_⟩
  rw [ht0]
  intro y hy
  rcases h.spans y hy with ⟨x,hx,he⟩|⟨i,hi,z,hz',hf⟩
  · by_cases hn : Near d 0 E x
    · obtain ⟨i,hi,z,hz',hf⟩ := hn.move he
      obtain rfl : i = 0 := by omega
      rw [d.bottom,mem_singleton] at hz'
      subst z
      rw [sub_zero,← two_nsmul] at hf
      exact subset_add_right _ (mem_insert_self _ _) hf
    obtain ⟨z,hz',he'⟩ := hp.net ht h.sym hx hn h.zero
    refine mem_add.mpr ⟨z,mem_insert_of_mem hz',y-z,subset_add_left _ hz ?_,add_sub_cancel _ _⟩
    rw [two_nsmul,← sub_add_sub_cancel y x z]
    exact add_mem_add he he'
  obtain rfl : i = 0 := by omega
  rw [d.bottom,mem_singleton] at hz'
  subst z
  rw [sub_zero] at hf
  refine subset_add_right _ (mem_insert_self _ _) (subset_add_right _ (zero_mem_nsmul h.zero) ?_)
  rw [two_nsmul]
  exact subset_add_left _ (d.pad _) hf

lemma push {b : ℕ}
    (h : U + signed R ⊆ b • ((E + signed (P ∪ R)) + d.Z (j+1))) :
    total d b j U R ⊆ total d b (j+1) E (P ∪ R) := by
  unfold total
  apply nsmul_subset_nsmul_left
  rw [sum_range_succ _ (j+1),add_comm _ (b^(j+1) • d.Z (j+1)),← add_assoc]
  apply add_subset_add _ (Subset.refl _)
  rw [← nsmul_add,pow_succ',mul_nsmul]
  exact nsmul_subset_nsmul_left h

lemma balance (hc : 256 * excess d j U c ≤ excess d (j+1) E c + (d.F (j+1)).card) :
    weight d j + (excess d j U c : ℝ)/256^j ≤
      weight d (j+1) + (excess d (j+1) E c : ℝ)/256^(j+1) := by
  have h : 256*(excess d j U c : ℝ) ≤ (excess d (j+1) E c : ℝ) + (d.F (j+1)).card := by
    exact_mod_cast hc
  rw [weight,weight,sum_range_succ,add_assoc,← add_div]
  refine add_le_add le_rfl ?_
  rw [add_comm,pow_succ,← div_div,le_div_iff₀ (by norm_num),div_mul_eq_mul_div,mul_comm]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- A bound in terms of a single weighted count of the original balls.
The bound also allows arbitrary additional points at the initial resolution. -/
theorem packing_bound (hk : 0 < k) (hc : A.card ≤ c*k) (ha : FewClosed A k c)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) (h : Layer d A j E) :
    ∃ P Q : Finset G, P.card ≤ j * (128*(64*r)) ∧
      (Q.card:ℝ) ≤ 1 + 2*c + (weight d j + (excess d j E c:ℝ)/256^j) ∧
      A ⊆ Q + total d (power 128) j E P := by
  induction j generalizing E with
  | zero =>
    obtain ⟨Q,hq,hs⟩ := bottom h (power 128) c
    refine ⟨∅,Q,by simp,?_,hs⟩
    simp only [weight,range_zero,sum_empty,pow_zero,div_one,zero_add]
    exact_mod_cast hq
  | succ j ih =>
    obtain ⟨P,U,hu,hp,hle,hb⟩ := compare_level hk hc ha hr hw h
    obtain ⟨R,Q,hr',hq,hs⟩ := ih hu
    refine ⟨P ∪ R,Q,?_,hq.trans (add_le_add le_rfl (balance hle)),?_⟩
    · rw [Nat.succ_mul]
      have := card_union_le P R
      omega
    exact hs.trans (add_subset_add (Subset.refl _) (push (hb R)))

end
end Green27.PairWeights.Radius
