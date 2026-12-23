module

public import SpotProgram.PairWeights.RadiusStep

@[expose] public section

/-! A fixed number of comparisons discounts the packing number by 256.
The multiplier on the radius is also an absolute constant. -/
namespace Green27.PairWeights.Radius
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {d : Base G} {A E : Finset G} {j k c r : ℕ}

lemma inflate (he : 0 ∈ E) (P T : Finset G) :
    zoom E P + signed T ⊆ 32 • (E + signed (P ∪ T)) := by
  have hzoom : zoom E P = 20 • E + 4 • signed P := by
    rw [zoom,links,← add_assoc,← succ_nsmul',nsmul_add,← mul_nsmul,← mul_nsmul,← mul_nsmul]
  rw [hzoom,add_assoc,nsmul_add]
  have hs := signed_mono (show P ⊆ P ∪ T from subset_union_left)
  have ht := signed_mono (show T ⊆ P ∪ T from subset_union_right)
  refine add_subset_add (nsmul_subset_nsmul (Subset.refl _) he (by decide)) ?_
  refine (add_subset_add (nsmul_subset_nsmul_left hs) ht).trans ?_
  rw [← succ_nsmul]
  exact nsmul_subset_nsmul (Subset.refl _) (Color.signed_zero _) (by decide)

lemma run (hk : 0 < k) (hc : A.card ≤ c*k) (ha : FewClosed A k c)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) (m : ℕ) (h : Layer d A j E) :
    ∃ P U : Finset G, Layer d A j U ∧ P.card ≤ m*(64*r) ∧
      16^m * excess d j U c ≤ 15^m * excess d j E c ∧
      ∀ T : Finset G, U + signed T ⊆ (2^(5*m)) • (E + signed (P ∪ T)) := by
  induction m generalizing E with
  | zero => exact ⟨∅,E,h,by simp,by simp,fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨P,hp,hz,hstep⟩ := step h hk hc ha hr hw
    obtain ⟨Q,U,hu,hq,hle,hb⟩ := ih hz
    refine ⟨P ∪ Q,U,hu,?_,?_,?_⟩
    · rw [Nat.succ_mul]
      have := card_union_le P Q
      omega
    · rw [pow_succ',pow_succ]
      calc
        _ = 16 * (16^m * excess d j U c) := by ring
        _ ≤ 16 * (15^m * excess d j (zoom E P) c) := Nat.mul_le_mul_left _ hle
        _ = 15^m * (16 * excess d j (zoom E P) c) := by ring
        _ ≤ 15^m * (15 * excess d j E c) := Nat.mul_le_mul_left _ hstep
        _ = _ := by ring
    · intro T
      rw [union_assoc,show 5*(m+1) = 5+5*m by omega,pow_add,
        show (2:ℕ)^5 = 32 by decide,mul_nsmul]
      exact (hb T).trans (nsmul_subset_nsmul_left (inflate h.zero P (Q ∪ T)))

def power (m : ℕ) := 2^(2+5*m)

lemma combine (m : ℕ) (P Z : Finset G) (he : 0 ∈ E) :
    (2^(5*m)) • (2 • (E + 2 • Z) + signed P) ⊆ power m • ((E + signed P) + Z) := by
  rw [power,pow_add,show (2:ℕ)^2 = 4 by decide,mul_nsmul]
  refine nsmul_subset_nsmul_left ?_
  rw [nsmul_add,← mul_nsmul,nsmul_add,nsmul_add,add_right_comm]
  refine add_subset_add (add_subset_add ?_ ?_) (Subset.refl _)
  · exact nsmul_subset_nsmul (Subset.refl _) he (by decide)
  · exact (one_nsmul _).symm.le.trans
      (nsmul_subset_nsmul (Subset.refl _) (Color.signed_zero _) (by decide))

lemma compare_level (hk : 0 < k) (hc : A.card ≤ c*k) (ha : FewClosed A k c)
    (hr : 0 < r) (hw : d.W.card ≤ r^2) (h : Layer d A (j+1) E) :
    ∃ P U : Finset G, Layer d A j U ∧ P.card ≤ 128*(64*r) ∧
      256 * excess d j U c ≤ excess d (j+1) E c + (d.F (j+1)).card ∧
      ∀ T : Finset G, U + signed T ⊆ power 128 • ((E + signed (P ∪ T)) + d.Z (j+1)) := by
  obtain ⟨hnext,hsize⟩ := change_level h
  obtain ⟨P,U,hu,hp,hcount,hbound⟩ := run hk hc ha hr hw 128 hnext
  refine ⟨P,U,hu,hp,?_,fun T => (hbound T).trans ?_⟩
  · have hshrink : 256 * 15^128 ≤ (16:ℕ)^128 := by decide
    have hle : 256 * excess d j U c ≤ excess d j (2 • (E + 2 • d.Z (j+1))) c := by
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (15:ℕ)^128)
      rw [← mul_assoc,mul_comm _ 256]
      exact (Nat.mul_le_mul_right _ hshrink).trans hcount
    exact hle.trans (by unfold excess; omega)
  · exact combine 128 (P ∪ T) (d.Z (j+1)) h.zero

end
end Green27.PairWeights.Radius
