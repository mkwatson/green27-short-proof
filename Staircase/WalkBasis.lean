import Staircase.M4Cost

open Finset Green27.M4
open scoped Pointwise

namespace Green27.Walk

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Separated (B F : Finset G) (L : ℕ) : Prop :=
  ∀ P ⊆ B, ∀ N ⊆ B, (∑ d ∈ P, d) - (∑ d ∈ N, d) ∈ ball L F → P = N

lemma maximal_basis (D F : Finset G) (L : ℕ) :
    ∃ B ⊆ D, Separated B F L ∧ 0 ∉ B ∧
      D ⊆ signed (ball (B.card+B.card) B) + signed (ball L F) := by
  classical
  let S := D.powerset.filter (fun B => Separated B F L)
  have hS : S.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩⟩
    intro P hP N hN _
    exact Subset.antisymm (hP.trans (empty_subset _)) (hN.trans (empty_subset _))
  obtain ⟨B, hB, hmax⟩ := S.exists_max_image Finset.card hS
  obtain ⟨hBD, hsep⟩ := mem_filter.mp hB
  have hBD' := mem_powerset.mp hBD
  have hzero : 0 ∉ B := by
    intro hz
    have he := hsep {0} (singleton_subset_iff.mpr hz) ∅ (empty_subset _)
      (by simpa using zero_ball L F)
    exact singleton_ne_empty _ he
  have sum_mem {P : Finset G} (hP : P ⊆ B) : (∑ d ∈ P, d) ∈ ball P.card B := by
    simpa using (sum_ball (D := B) (n := 1) (I := P) (f := id)
      (fun d hd => ball_one (hP hd)))
  refine ⟨B, hBD', hsep, hzero, ?_⟩
  intro d hd
  by_cases hb : d ∈ B
  · have hcard : 0 < B.card := card_pos.mpr ⟨d, hb⟩
    exact mem_add.mpr ⟨d, mem_signed (ball_mono (by omega) (ball_one hb)),
      0, zero_signed _, add_zero _⟩
  have hfail : ¬ Separated (insert d B) F L := by
    intro hi
    have hmem : insert d B ∈ S := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hd hBD'), hi⟩
    have hc := hmax _ hmem
    rw [card_insert_of_notMem hb] at hc
    omega
  unfold Separated at hfail
  push_neg at hfail
  obtain ⟨P, hP, N, hN, herr, hne⟩ := hfail
  have erase_sub {T : Finset G} (hT : T ⊆ insert d B) : T.erase d ⊆ B := by
    intro x hx
    obtain ⟨hxd, hxT⟩ := mem_erase.mp hx
    exact (mem_insert.mp (hT hxT)).resolve_left hxd
  have omit_sub {T : Finset G} (hT : T ⊆ insert d B) (ht : d ∉ T) : T ⊆ B := by
    intro x hx
    exact (mem_insert.mp (hT hx)).resolve_left (fun he => ht (he ▸ hx))
  have represent {U V : Finset G} (hU : U ⊆ insert d B) (hV : V ⊆ insert d B)
      (hu : d ∈ U) (hv : d ∉ V) (he : (∑ x ∈ U, x) - (∑ x ∈ V, x) ∈ ball L F) :
      d ∈ signed (ball (B.card+B.card) B) + signed (ball L F) := by
    have hu' := erase_sub hU
    have hv' := omit_sub hV hv
    have hs := ball_sub (sum_mem hv') (sum_mem hu')
    have hc : V.card + (U.erase d).card ≤ B.card+B.card :=
      Nat.add_le_add (card_le_card hv') (card_le_card hu')
    refine mem_add.mpr ⟨_, mem_signed (ball_mono hc hs), _, mem_signed he, ?_⟩
    rw [← add_sum_erase _ _ hu]
    abel
  by_cases hp : d ∈ P <;> by_cases hn : d ∈ N
  · have he : (∑ x ∈ P.erase d, x) - (∑ x ∈ N.erase d, x) ∈ ball L F := by
      rw [← add_sum_erase _ _ hp, ← add_sum_erase _ _ hn, add_sub_add_left_eq_sub] at herr
      exact herr
    have h := hsep _ (erase_sub hP) _ (erase_sub hN) he
    exact (hne (by rw [← insert_erase hp, ← insert_erase hn, h])).elim
  · exact represent hP hN hp hn herr
  · apply represent hN hP hn hp
    simpa only [neg_sub] using neg_ball herr
  · exact (hne (hsep _ (omit_sub hP hp) _ (omit_sub hN hn) herr)).elim

end Green27.Walk
