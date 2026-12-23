import Staircase.TrailJoin
import Staircase.TrailProjection

open Finset

namespace Green27.M4.Trail

variable {W A B C D E : Type}
  [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D] [DecidableEq E]

/-- In a fixed output fibre, choose the third word, the base word, then the second word. -/
theorem triples_multiplicity_bound (S : Finset W) (x y : W → A) (Q : W → B) (M : W → C)
    (p : W → D) (n : W → E)
    (hM : ∀ w ∈ S, ∀ z ∈ S, M w = M z → x w = x z ∧ y w = y z) :
    multiplicity (triples S (fun w => (x w, Q w)) (fun w => (y w, Q w)))
        (fun t => (M t.1, p t.2.1, n t.2.2)) ≤
      multiplicity S (fun w => (y w, n w)) * multiplicity S (fun w => (M w, Q w)) *
        multiplicity S (fun w => (x w, Q w, p w)) := by
  let U := triples S (fun w => (x w, Q w)) (fun w => (y w, Q w))
  let label (t : W × W × W) := (M t.1, p t.2.1, n t.2.2)
  change multiplicity U label ≤ _
  apply multiplicity_of_bound
  rintro ⟨t, u, v⟩ htu
  obtain ⟨ht, _, _, _, hty⟩ := mem_triples.mp htu
  let last := S.filter fun z => (y z, n z) = (y v, n v)
  let middle (j : W) := S.filter fun w => (M w, Q w) = (M t, Q j)
  let first (w : W) := S.filter fun z => (x z, Q z, p z) = (x w, Q w, p u)
  let rotate : (Σ _ : W, Σ _ : W, W) ≃ (W × W × W) :=
    { toFun := fun z => (z.2.1, z.2.2, z.1)
      invFun := fun z => ⟨z.2.2, ⟨z.1, z.2.1⟩⟩
      left_inv := by rintro ⟨b, w, a⟩; rfl
      right_inv := by rintro ⟨w, a, b⟩; rfl }
  let grid := (last.sigma fun j => (middle j).sigma first).map rotate.toEmbedding
  have hsub : U.filter (fun z => label z = label (t, u, v)) ⊆ grid := by
    rintro ⟨w, a, b⟩ hz
    obtain ⟨hzU, he⟩ := mem_filter.mp hz
    obtain ⟨hw, ha, hb, hxf, hyg⟩ := mem_triples.mp hzU
    have hbase : M w = M t := congrArg Prod.fst he
    have hp : p a = p u := congrArg (fun q : C × D × E => q.2.1) he
    have hn : n b = n v := congrArg (fun q : C × D × E => q.2.2) he
    have hy : y b = y v := (congrArg Prod.fst hyg).symm.trans
      ((hM w hw t ht hbase).2.trans (congrArg Prod.fst hty))
    have hlast : b ∈ last := mem_filter.mpr ⟨hb, Prod.ext hy hn⟩
    have hQ : Q w = Q b := congrArg Prod.snd hyg
    have hmid : w ∈ middle b := mem_filter.mpr ⟨hw, Prod.ext hbase hQ⟩
    have hfirst : a ∈ first w := mem_filter.mpr ⟨ha,
      Prod.ext (congrArg Prod.fst hxf).symm (Prod.ext (congrArg Prod.snd hxf).symm hp)⟩
    exact mem_map.mpr ⟨⟨b, ⟨w, a⟩⟩, mem_sigma.mpr ⟨hlast, mem_sigma.mpr ⟨hmid, hfirst⟩⟩, rfl⟩
  calc
    _ ≤ grid.card := card_le_card hsub
    _ = ∑ j ∈ last, ∑ w ∈ middle j, (first w).card := by simp only [grid, card_map, card_sigma]
    _ ≤ ∑ _j ∈ last, multiplicity S (fun w => (M w, Q w)) *
        multiplicity S (fun w => (x w, Q w, p w)) := by
      apply sum_le_sum
      intro j _
      calc
        _ ≤ ∑ _w ∈ middle j, multiplicity S (fun w => (x w, Q w, p w)) :=
          sum_le_sum fun w _ => fibre_le_mult S (fun w => (x w, Q w, p w)) (x w, Q w, p u)
        _ = (middle j).card * multiplicity S (fun w => (x w, Q w, p w)) := by
          simp [nsmul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (fibre_le_mult S (fun w => (M w, Q w)) (M t, Q j))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, mul_assoc]
      exact Nat.mul_le_mul_right _ (fibre_le_mult S (fun w => (y w, n w)) (y v, n v))

/-- The same fibre bound with the two fresh words exchanged. -/
theorem triples_multiplicity_swap_bound (S : Finset W) (x y : W → A) (Q : W → B) (M : W → C)
    (p : W → D) (n : W → E)
    (hM : ∀ w ∈ S, ∀ z ∈ S, M w = M z → x w = x z ∧ y w = y z) :
    multiplicity (triples S (fun w => (x w, Q w)) (fun w => (y w, Q w)))
        (fun t => (M t.1, p t.2.2, n t.2.1)) ≤
      multiplicity S (fun w => (x w, n w)) * multiplicity S (fun w => (M w, Q w)) *
        multiplicity S (fun w => (y w, Q w, p w)) := by
  let U := triples S (fun w => (x w, Q w)) (fun w => (y w, Q w))
  let V := triples S (fun w => (y w, Q w)) (fun w => (x w, Q w))
  let label (t : W × W × W) := (M t.1, p t.2.2, n t.2.1)
  let label' (t : W × W × W) := (M t.1, p t.2.1, n t.2.2)
  let swap : (W × W × W) ≃ (W × W × W) :=
    Equiv.prodCongr (Equiv.refl W) (Equiv.prodComm W W)
  have hswap (t : W × W × W) : t ∈ U ↔ swap t ∈ V := by
    rcases t with ⟨w, u, v⟩
    change (w, u, v) ∈ U ↔ (w, v, u) ∈ V
    simp only [U, V, mem_triples]
    tauto
  have hmult : multiplicity U label ≤ multiplicity V label' := by
    apply multiplicity_of_bound
    intro t ht
    have hcard : (U.filter fun z => label z = label t).card =
        (V.filter fun z => label' z = label' (swap t)).card := by
      apply card_bijective swap swap.bijective
      intro z
      simp only [mem_filter, hswap] <;> rfl
    exact hcard.le.trans (fibre_le_mult V label' (label' (swap t)))
  exact hmult.trans (triples_multiplicity_bound S y x Q M p n
    (fun w hw z hz he => (hM w hw z hz he).symm))

/-- With the first word fixed, both remaining choices belong to prescribed fibres. -/
theorem triples_first_multiplicity_le [DecidableEq W] (S : Finset W) (f : W → A) (g : W → B) :
    multiplicity (triples S f g) Prod.fst ≤ multiplicity S f * multiplicity S g := by
  apply multiplicity_of_bound
  intro t _
  let F := S.filter fun w => f w = f t.1
  let G := S.filter fun w => g w = g t.1
  have hcard : ((triples S f g).filter fun z => z.1 = t.1).card ≤ (F ×ˢ G).card := by
    refine card_le_card_of_injOn Prod.snd (fun z hz => ?_) ?_
    · rcases z with ⟨w, u, v⟩
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      obtain ⟨_, hu, hv, hf, hg⟩ := mem_triples.mp hz
      change w = t.1 at he
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hu, hf.symm.trans (congrArg f he)⟩,
        mem_filter.mpr ⟨hv, hg.symm.trans (congrArg g he)⟩⟩
    · intro z hz w hw he
      exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he
  rw [card_product] at hcard
  exact hcard.trans (Nat.mul_le_mul (fibre_le_mult S f _) (fibre_le_mult S g _))

end Green27.M4.Trail
