import Staircase.StrictPairs

open Finset ThreeReps Real
open scoped Pointwise
namespace Green27.Coincidence
variable {G ι : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {C : Finset G} {h d k D : ℕ} {t : G}

private lemma sum_letters (f : ι → G) (hf : ∀ i, f i ∈ C) (S : Finset ι) :
    (∑ i ∈ S, f i) ∈ S.card • C := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,succ_nsmul,add_comm (f a)]
    exact add_mem_add ih (hf a)

/-- A lost block sum creates a free pair. Use the repeated position once
in the replacement block and once in a block drawn from the old complement. -/
theorem collision_count (odd : Doubles G) (rich : Rich C D)
    (hd : 0 < d) (budget : 2*k+2*h+1 ≤ D)
    (f : ι → G) (hf : ∀ i, f i ∈ C) (S : Finset ι)
    (size : S.card = d*(h+2)) (bad : ¬ Separated f S d) :
    k ≤ (strict (d • C) (h+2) (∑ i ∈ S, f i)).card := by
  unfold Separated Set.InjOn at bad
  push Not at bad
  obtain ⟨I,hi,J,hj,eq,ne⟩ := bad
  obtain ⟨si,ci⟩ := mem_powersetCard.mp hi
  obtain ⟨sj,cj⟩ := mem_powersetCard.mp hj
  obtain ⟨a,ha,hna⟩ : ∃ a ∈ I, a ∉ J := by
    by_contra! no
    exact ne (eq_of_subset_of_card_le no (by omega))
  have ha' : a ∈ S \ J := mem_sdiff.mpr ⟨si ha,hna⟩
  let T := (S \ J).erase a
  have ct : T.card = d*h+(d-1) := by
    unfold T
    rw [card_erase_of_mem ha',card_sdiff_of_subset sj,size,cj,Nat.mul_add,Nat.mul_two]
    omega
  obtain ⟨U,su,cu⟩ := exists_subset_card_eq (show d-1 ≤ T.card by omega)
  let V := T \ U
  have cv : V.card = d*h := by
    unfold V; rw [card_sdiff_of_subset su,ct,cu,Nat.add_sub_cancel]
  let u := ∑ i ∈ I.erase a, f i
  let v := ∑ i ∈ U, f i
  have hu : u ∈ (d-1) • C := by
    simpa only [card_erase_of_mem ha,ci] using sum_letters f hf (I.erase a)
  have hv : v ∈ (d-1) • C := by simpa only [cu] using sum_letters f hf U
  have hvv : (∑ i ∈ V, f i) ∈ h • (d • C) := by
    rw [← mul_smul,Nat.mul_comm]
    simpa only [cv] using sum_letters f hf V
  have many := rich.shared (hf a) hu hv
  rw [Nat.sub_add_cancel hd] at many
  have split : (∑ i ∈ V, f i) + (u+f a+(v+f a)) = ∑ i ∈ S, f i := by
    unfold u v V
    rw [sum_erase_add _ _ ha,eq,add_comm (∑ i ∈ J, f i),← add_assoc,← add_assoc,
      sum_sdiff su]
    unfold T
    rw [sum_erase_add _ _ ha',sum_sdiff sj]
  rw [← split]
  exact rich_pair_count odd (rich.sumset hd) budget hvv many

/-- Full h-ary staircase with distinct outputs, over any group with injective doubling. -/
theorem partition_staircase (odd : Doubles G) (rich : Rich C D)
    (hd : 0 < d) (hh : 2 ≤ h) (quota : k ≤ blocks d h)
    (budget : 2*k+2*h+1 ≤ D) (ht : t ∈ h • (d • C)) :
    k ≤ (strict (d • C) h t).card := by
  rw [← mul_smul,Nat.mul_comm] at ht
  obtain ⟨g,hg⟩ := mem_nsmul.mp ht
  let f : Fin (d*h) → G := fun i => g i
  have hf : ∀ i, f i ∈ C := fun i => (g i).property
  have e : ∑ i, f i = t := by rwa [Fin.sum_ofFn] at hg
  rw [← e]
  have size : (univ : Finset (Fin (d*h))).card = d*h := by simp
  by_cases sep : Separated f univ d
  · apply (quota.trans (separated_count f hd univ size sep)).trans
    apply card_le_card (strict_mono ?_)
    intro x hx
    obtain ⟨I,⟨_,ci⟩,rfl⟩ := mem_values.mp hx
    simpa only [ci] using sum_letters f hf I
  obtain ⟨m,rfl⟩ : ∃ m, h = m+2 := ⟨h-2, by omega⟩
  exact collision_count odd rich hd (by omega) f hf univ size sep

end Green27.Coincidence
