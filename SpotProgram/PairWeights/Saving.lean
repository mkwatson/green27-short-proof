module

public import SpotProgram.PairWeights.Mean

@[expose] public section

/-! A value function on sums. We count the positions that disappear,
and never record a path or an order on the positions. -/
namespace Green27.PairWeights.Color
open Finset
open scoped Pointwise Classical
noncomputable section

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {B D P : Finset G} {x : ι → G} {I S T : Finset ι} {d k : ℕ} {i : ι} {a b t u : G}

private def Feasible (D P : Finset G) (x : ι → G) (I : Finset ι) (u : G)
    (S T : Finset ι) : Prop :=
  S ⊆ I ∧ T ⊆ S ∧ ∃ y ∈ D, ∃ e ∈ S.card • P,
    ∑ j ∈ S, x j = u-y+e+2 • (∑ j ∈ T, x j)

private def choices (D P : Finset G) (x : ι → G) (I : Finset ι) (u : G) :=
  (I.powerset ×ˢ I.powerset).filter fun p => Feasible D P x I u p.1 p.2

private def saving (D P : Finset G) (x : ι → G) (I : Finset ι) (u : G) : ℕ :=
  (choices D P x I u).sup (fun p => p.1.card - p.2.card)

omit [DecidableEq ι] in
private lemma Feasible.le (h : Feasible D P x I u S T) :
    S.card - T.card ≤ saving D P x I u :=
  le_sup (f := fun p : Finset ι × Finset ι => p.1.card - p.2.card)
    (show (S,T) ∈ choices D P x I u from mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powerset.mpr h.1,mem_powerset.mpr (h.2.1.trans h.1)⟩,h⟩)

omit [DecidableEq ι] in
private lemma optimum (P : Finset G) (x : ι → G) (I : Finset ι) (hu : u ∈ D) :
    ∃ S T, Feasible D P x I u S T ∧ saving D P x I u = S.card - T.card := by
  have hn : (choices D P x I u).Nonempty := by
    refine ⟨(∅,∅),mem_filter.mpr ⟨by simp,empty_subset _,subset_rfl,u,hu,0,?_,?_⟩⟩ <;> simp
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup _ hn (fun p => p.1.card - p.2.card)
  exact ⟨p.1,p.2,(mem_filter.mp hp).2,he⟩

private lemma saving_le (P : Finset G) (x : ι → G) (I : Finset ι) (i : ι) (hu : u ∈ D) :
    saving D P x I u ≤ saving D P x (insert i I) u := by
  obtain ⟨S,T,⟨hS,hT,cert⟩,eq⟩ := optimum P x I hu
  rw [eq]
  exact Feasible.le ⟨hS.trans (subset_insert _ _),hT,cert⟩

/-- An oriented replacement gives two inequalities on values. It can
remove the new position in one direction or double it in the other. -/
private theorem two_values (hp : -P = P) (hi : i ∉ I)
    (hu : t+a ∈ D) (hv : t+b ∈ D) (e : x i - (a-b) ∈ P) :
    saving D P x I (t+a) + saving D P x I (t+b) + 1 ≤
      saving D P x (insert i I) (t+a) + saving D P x (insert i I) (t+b) := by
  have forward : saving D P x I (t+b) + 1 ≤ saving D P x (insert i I) (t+a) := by
    obtain ⟨S,T,⟨hS,hT,y,hy,f,hf,eq⟩,opt⟩ := optimum P x I hv
    have hn : i ∉ S := fun h => hi (hS h)
    have h : Feasible D P x (insert i I) (t+a) (insert i S) T := by
      refine ⟨insert_subset_insert i hS,hT.trans (subset_insert _ _),
        y,hy,f+(x i-(a-b)),?_,?_⟩
      · rw [card_insert_of_notMem hn,succ_nsmul]
        exact add_mem_add hf e
      · rw [sum_insert hn,eq]; abel
    have hle := h.le
    have := card_le_card hT
    rw [card_insert_of_notMem hn] at hle
    omega
  have back : saving D P x I (t+a) ≤ saving D P x (insert i I) (t+b) := by
    obtain ⟨S,T,⟨hS,hT,y,hy,f,hf,eq⟩,opt⟩ := optimum P x I hu
    have hn : i ∉ S := fun h => hi (hS h)
    have hn' : i ∉ T := fun h => hn (hT h)
    have h : Feasible D P x (insert i I) (t+b) (insert i S) (insert i T) := by
      refine ⟨insert_subset_insert i hS,insert_subset_insert i hT,y,hy,
        f+ -(x i-(a-b)),?_,?_⟩
      · rw [card_insert_of_notMem hn,succ_nsmul]
        exact add_mem_add hf (hp ▸ neg_mem_neg e)
      · rw [sum_insert hn,sum_insert hn',eq]; abel
    have hle := h.le
    rw [card_insert_of_notMem hn,card_insert_of_notMem hn'] at hle
    omega
  omega

private theorem total_saving (hp : -P = P) (hb : 0 ∈ B) (hk : B.card ≤ k*d)
    (hs : ∀ i ∈ I, Supply B P d (x i)) :
    B.card ^ k * I.card ≤ 4 * mass B (saving (k • B) P x I) k 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I fresh ih =>
    let V := saving (k • B) P x I
    let W := saving (k • B) P x (insert i I)
    let gain (z : G) := W z - V z
    have step : B.card^k ≤ 4 * mass B gain k 0 := by
      apply quarter (hs i (mem_insert_self _ _)) hb hk
      intro r hr v hv a ha b hb edge
      have h₁ : v+a ∈ k • B := by rw [← hr,succ_nsmul]; exact add_mem_add hv ha
      have h₂ : v+b ∈ k • B := by rw [← hr,succ_nsmul]; exact add_mem_add hv hb
      dsimp only [gain,W,V]
      rcases edge with e|e
      · have h := two_values hp fresh h₁ h₂ e
        omega
      · have h := two_values hp fresh h₂ h₁ e
        omega
    have plus : mass B W k 0 = mass B V k 0 + mass B gain k 0 := by
      apply mass_add
      intro v hv
      rw [zero_add]
      exact (Nat.add_sub_of_le (saving_le P x I i hv)).symm
    change B.card ^ k * (insert i I).card ≤ 4 * mass B W k 0
    rw [card_insert_of_notMem fresh,Nat.mul_succ,plus,Nat.mul_add]
    exact Nat.add_le_add (ih fun _ h => hs _ (mem_insert_of_mem h)) step

/-- A purely additive saving inequality. The inputs outside S and the
doubled inputs T remain active. At least a quarter are removed. -/
theorem save (hp : -P = P) (hb : 0 ∈ B) (hk : B.card ≤ k*d)
    (hs : ∀ i ∈ I, Supply B P d (x i)) :
    ∃ S ⊆ I, ∃ T ⊆ S, I.card + 4*T.card ≤ 4*S.card ∧
      ∃ b ∈ k • (B-B), ∃ e ∈ S.card • P,
        ∑ i ∈ S, x i = b+e+2 • (∑ i ∈ T, x i) := by
  let V := saving (k • B) P x I
  have h₀ : 0 ∈ k • B := zero_mem_nsmul hb
  obtain ⟨z,hz,top⟩ := exists_max_image (k • B) V ⟨0,h₀⟩
  have cost : mass B V k 0 ≤ B.card ^ k * V z := by
    apply mass_upper
    intro v hv
    rw [zero_add]
    exact top _ hv
  have bound : I.card ≤ 4 * V z := by
    have hB : 0 < B.card := card_pos.mpr ⟨0,hb⟩
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hB k)
    exact (total_saving hp hb hk hs).trans
      ((Nat.mul_le_mul_left 4 cost).trans_eq (mul_left_comm _ _ _))
  obtain ⟨S,T,⟨hS,hT,y,hy,e,he,eq⟩,opt⟩ := optimum P x I hz
  refine ⟨S,hS,T,hT,?_,z-y,by rw [nsmul_sub]; exact sub_mem_sub hz hy,e,he,eq⟩
  have := card_le_card hT
  unfold V at bound
  omega

end
end Green27.PairWeights.Color
