import HFold.Normalize

open Finset Green27
open scoped Pointwise
namespace HFold
noncomputable section
variable {ι G : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {k r C L h : ℕ}
    {x : ι → G} {M : Finset ι} {E : Finset G}

lemma Links.lift {V : Finset G} {s B : ℕ} (hk : 0 < k)
    (v : Closed V) (hv : V.card ≤ 3*k) (hs : 1 ≤ s)
    (links : Links x M (s • E + V) k L) (size : L+3 ≤ B) (cost : L*(s+1) ≤ B) :
    Links x M E k B := by
  obtain ⟨U,S,u,hu,hS,ms,step⟩ := links
  let A := E ∪ (V ∪ U)
  have hz : 0 ∈ A := mem_union_right E (mem_union_left U v.1)
  have sub : (s • E + V) ∪ U ⊆ (s+1) • A := by
    apply union_subset
    · rw [add_nsmul,one_nsmul]
      exact add_subset_add (nsmul_subset_nsmul_left subset_union_left)
        (Subset.trans subset_union_left subset_union_right)
    · exact (Subset.trans subset_union_right subset_union_right).trans (one_in hz (by omega))
  have le : L ≤ B := by omega
  refine ⟨V ∪ U,S,v.union u,?_,hS,ms.trans (Nat.mul_le_mul_right _ le),?_⟩
  · apply (card_union_le ..).trans
    apply (add_le_add hv hu).trans
    rw [← add_mul,add_comm]
    exact Nat.mul_le_mul_right _ size
  · intro i hi
    obtain ⟨j,hj,e⟩ := step i hi
    refine ⟨j,hj,nsmul_subset_nsmul_right hz cost ?_⟩
    rw [mul_smul]
    exact nsmul_subset_nsmul_left sub e

/-- Uniform bounds independent of the alphabet, group and density scale. -/
def LinkBound (h C L : ℕ) : Prop :=
  ∀ (ι G : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] [AddCommGroup G] [DecidableEq G]
    (x : ι → G) (M : Finset ι) (E : Finset G) (k r : ℕ), 0 < k → Fintype.card ι ≤ k^2 →
    1 ≤ r → r ≤ h → Closed E → Rich x M E k r C → Links x M E k L

theorem link_bound (h C : ℕ) (hc : 0 < C) : ∃ L, 0 < L ∧ LinkBound h C L := by
  induction h generalizing C with
  | zero =>
    refine ⟨1,by decide,?_⟩
    intro ι G _ _ _ _ _ x M E k r hk hn hr hr'
    omega
  | succ h ih =>
    let D := C*(h+1)
    have hd : 0 < D := by unfold D; positivity
    have aux (t : ℕ) := ih (Rows.loss t D) (by unfold Rows.loss; positivity)
    choose L hL ih' using aux
    let B := (range (h+1)).sup fun t => L t + Rows.lightCost t (D*2)
    let s := (2:ℕ)^(h+1)
    refine ⟨B+3+B*(s+1),by omega,?_⟩
    intro ι G _ _ _ _ _ x M E k r hk hn hr hr' e rich
    have : NeZero k := ⟨hk.ne'⟩
    obtain ⟨t,W,ht,mass,⟨R⟩⟩ := normalize hr hk hn e rich
    have b : L t + Rows.lightCost t (D*2) ≤ B :=
      le_sup (f := fun t => L t + Rows.lightCost t (D*2)) (mem_range.mpr (by omega))
    have hmass : (k^2)^(t+1) ≤ D * Fintype.card (↥W) := by
      rw [Fintype.card_coe]
      exact mass.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C hr'))
    have hs : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
    have hle : 2^r+1 ≤ s+1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hr') _
    rcases Rows.dichotomy hn hd hmass R with hl|⟨d,U,d1,dt,hu,hR⟩
    · have z : Closed ({0} : Finset G) := ⟨by simp,by simp⟩
      refine Links.lift (s:=2^r) hk z (by simp;omega) hs ?_ (L:=Rows.lightCost t (D*2))
        (by omega) ((Nat.mul_le_mul (by omega : Rows.lightCost t (D*2) ≤ B) hle).trans
          (Nat.le_add_left ..))
      rwa [show ({0} : Finset G) = 0 from rfl,add_zero]
    · have hh := ih' t ι G x M _ k d hk hn d1 (by omega)
        ((e.mul _).add (symm_closed _)) hR
      exact Links.lift hk (symm_closed U) ((symm_card _).trans (by omega)) hs hh
        (by omega) ((Nat.mul_le_mul (by omega : L t ≤ B) hle).trans (Nat.le_add_left ..))

#print axioms link_bound
end
end HFold
