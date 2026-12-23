import Staircase.TrailDouble

/-! PROVED. Product ranks and rank-two output pairs give the square score
and the expansion hypotheses for every output. -/

namespace Green27.M4.Trail
open Finset

private def half {I : Type*} [DecidableEq I] (J : Finset (Bool × I)) (u : Bool) : Finset I :=
  (J.filter fun i => i.1 = u).image Prod.snd

private theorem mem_half {I : Type*} [DecidableEq I] {J : Finset (Bool × I)}
    {u : Bool} {i : I} : i ∈ half J u ↔ (u, i) ∈ J := by
  unfold half
  constructor
  · intro hi
    obtain ⟨⟨v, t⟩, hvt, he⟩ := mem_image.mp hi
    obtain ⟨hj, hv⟩ := mem_filter.mp hvt
    change v = u at hv
    change t = i at he
    simpa only [hv, he] using hj
  · intro hi
    exact mem_image.mpr ⟨(u, i), mem_filter.mpr ⟨hi, rfl⟩, rfl⟩

private theorem half_card {I : Type*} [DecidableEq I] (J : Finset (Bool × I)) :
    J.card = (half J false).card + (half J true).card := by
  have hcard (u : Bool) : (half J u).card = (J.filter fun i => i.1 = u).card := by
    unfold half
    apply card_image_of_injOn
    intro x hx y hy h
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h
  have hfilter : (J.filter fun i => i.1 = true) = J.filter fun i => ¬ i.1 = false := by
    ext i
    cases i.1 <;> simp
  rw [hcard, hcard, hfilter]
  exact (card_filter_add_card_filter_not _).symm

private theorem image_copies {I U V : Type*} [DecidableEq I] [DecidableEq U] [DecidableEq V]
    (J : Finset (Bool × I)) (a : Bool → U → V) (q : I → U) :
    J.image (fun i => a i.1 (q i.2)) =
      ((half J false).image q).image (a false) ∪ ((half J true).image q).image (a true) := by
  rw [image_image, image_image]
  ext v
  constructor
  · intro hv
    obtain ⟨⟨u, i⟩, hi, rfl⟩ := mem_image.mp hv
    cases u
    · exact mem_union_left _ (mem_image.mpr ⟨i, mem_half.mpr hi, rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨i, mem_half.mpr hi, rfl⟩)
  · intro hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨(false, i), mem_half.mp hi, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
      exact mem_image.mpr ⟨(true, i), mem_half.mp hi, rfl⟩

private theorem rank_union_le {V : Type*} [DecidableEq V] (r : Rank V) (A B : Finset V) :
    r.H (A ∪ B) ≤ r.H A + r.H B := by
  linarith only [r.submod A B, r.nonneg (A ∩ B)]

private theorem rank_le_card {V : Type*} [DecidableEq V] (r : Rank V) (A : Finset V) :
    r.H A ≤ A.card := by
  induction A using Finset.induction_on with
  | empty => simp [r.empty]
  | @insert x A hx ih =>
    rw [card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, ← singleton_union]
    linarith only [rank_union_le r {x} A, r.single x, ih]

private theorem rank_union_eq {V : Type*} [DecidableEq V] (r : Rank V)
    {A B : Finset V} (hAB : A ⊆ B) (h : r.H A = r.H B) (C : Finset V) :
    r.H (A ∪ C) = r.H (B ∪ C) := by
  have hcond := r.cond_anti C hAB
  unfold Rank.cond at hcond
  rw [union_comm C A, union_comm C B, h] at hcond
  exact le_antisymm (r.mono (union_subset_union hAB (Subset.refl _))) (by linarith only [hcond])

variable {k : ℕ} {s : Scale} {T : ℕ → GroupTable k} {E : Expansion s T}

namespace Double
variable (D : Double E)

private def rootsFin : Finset D.F.V := {D.a false E.z} ∪ {D.a true E.z}

private theorem roots_subset : D.rootsFin ⊆ D.M :=
  union_subset (singleton_subset_iff.mpr (D.roots false)) (singleton_subset_iff.mpr (D.roots true))

private theorem root_rank : E.F.r.H {E.z} = 1 := E.minus.root E.F

private theorem roots_rank : D.F.r.H D.rootsFin = 2 := by
  have h := D.paired {E.z} {E.z}
  norm_num [rootsFin, root_rank (E := E)] at h ⊢
  exact h

private theorem roots_copies_rank {I : Type*} [DecidableEq I] (q : I → E.F.V)
    (J : Finset (Bool × I)) :
    D.F.r.H (D.rootsFin ∪ J.image (fun i => D.a i.1 (q i.2))) =
      E.F.r.H ({E.z} ∪ (half J false).image q) + E.F.r.H ({E.z} ∪ (half J true).image q) := by
  rw [← D.paired, image_union, image_union, image_singleton, image_singleton, image_copies]
  simp only [rootsFin, union_assoc, union_left_comm, union_comm]

private theorem pos_full : D.F.Full (dPos E D.a) := by
  intro J
  change D.F.r.H (J.image (fun i => D.a i.1 (E.p i.2))) = (J.card : ℝ)
  rw [image_copies, D.paired, E.full (half J false), E.full (half J true)]
  exact_mod_cast (half_card J).symm

private theorem output_indep (j : Fin k) : D.F.r.info {D.x j false} {D.x j true} = 0 := by
  apply le_antisymm _ (D.F.r.info_nonneg _ _)
  unfold Rank.info
  rw [D.pair]
  linarith only [D.F.r.single (D.x j false), D.F.r.single (D.x j true)]

private theorem negative_rank (j : Fin k) (u : Bool) : D.F.Minus (D.x j u) (dNeg E D.a D.x j u) := by
  classical
  intro J
  let K := (univ : Finset (Bool × E.N)).filter (fun t => some t ∈ J)
  let N := K.image (fun i => D.a i.1 (E.n i.2))
  let A : Finset D.F.V := {D.x j u}
  let C : Finset D.F.V := {D.x j (!u)}
  have hneg : (K.image some).image (dNeg E D.a D.x j u) = N := by
    rw [image_image] <;> rfl
  have hsome : K.image some = J.erase none := by
    ext i
    cases i <;> simp [K, mem_image]
  have hsome_card : (K.image some).card = K.card :=
    card_image_of_injective _ (fun _ _ h => Option.some.inj h)
  have hNcard : (N.card : ℝ) ≤ K.card := by
    exact_mod_cast (card_image_le : N.card ≤ K.card)
  have hA : D.F.r.H A ≤ 1 := D.F.r.single _
  have hC : D.F.r.H C ≤ 1 := D.F.r.single _
  have hACsub : A ∪ C ⊆ D.M :=
    union_subset (singleton_subset_iff.mpr (D.mem j u)) (singleton_subset_iff.mpr (D.mem j (!u)))
  have hAC : D.F.r.H (A ∪ C) = 2 := by
    cases u
    · exact D.pair j
    · change D.F.r.H ({D.x j true} ∪ {D.x j false}) = 2
      rw [union_comm ({D.x j true} : Finset D.F.V)]
      exact D.pair j
  have hRootsN : D.F.r.H (D.rootsFin ∪ N) = 2 + (K.card : ℝ) := by
    dsimp [N]
    rw [D.roots_copies_rank, E.minus (half K false), E.minus (half K true)]
    have hcard : (K.card : ℝ) = ((half K false).card : ℝ) + ((half K true).card : ℝ) := by
      exact_mod_cast half_card K
    linarith only [hcard]
  have hMN : D.F.r.H (D.M ∪ N) = 2 + (K.card : ℝ) := by
    have hlo := D.F.r.mono (union_subset_union D.roots_subset (Subset.refl N))
    have hhi : D.F.r.H (D.M ∪ N) ≤ D.F.r.H D.M + (N.card : ℝ) :=
      (rank_union_le D.F.r D.M N).trans (add_le_add le_rfl (rank_le_card D.F.r N))
    rw [D.total] at hhi
    rw [hRootsN] at hlo
    exact le_antisymm (hhi.trans (add_le_add le_rfl hNcard)) hlo
  have hACN : D.F.r.H ((A ∪ C) ∪ N) = 2 + (K.card : ℝ) :=
    (rank_union_eq D.F.r hACsub (hAC.trans D.total.symm) N).trans hMN
  by_cases hn : none ∈ J
  · have hJ : insert none (K.image some) = J := by rw [hsome, insert_erase hn]
    have hnone : none ∉ K.image some := by simp
    have hcard : J.card = K.card + 1 := by
      rw [← hJ, card_insert_of_notMem hnone, hsome_card]
    rw [hcard, ← hJ, image_insert, hneg]
    change D.F.r.H (A ∪ insert (D.x j (!u)) N) = 1 + ((K.card + 1 : ℕ) : ℝ)
    rw [← singleton_union, ← union_assoc]
    change D.F.r.H ((A ∪ C) ∪ N) = _
    rw [hACN, Nat.cast_add, Nat.cast_one]
    ring
  · have hJ : K.image some = J := by rw [hsome, erase_eq_of_notMem hn]
    rw [← hJ, hneg, hsome_card]
    change D.F.r.H (A ∪ N) = 1 + (K.card : ℝ)
    have hhi := (rank_union_le D.F.r A N).trans
      (add_le_add hA ((rank_le_card D.F.r N).trans hNcard))
    have hlo := rank_union_le D.F.r (A ∪ N) C
    rw [show (A ∪ N) ∪ C = (A ∪ C) ∪ N by simp only [union_assoc, union_left_comm, union_comm],
      hACN] at hlo
    exact le_antisymm hhi (by linarith only [hlo, hC])

private theorem score_copies (b : ℝ) (J : Finset (Bool × E.P)) :
    score D.F.r (dPos E D.a) b D.M J =
      E.points b (half J false) + E.points b (half J true) := by
  let W := J.image (dPos E D.a)
  have hW : D.F.r.H W = E.F.r.H ((half J false).image E.p) + E.F.r.H ((half J true).image E.p) := by
    change D.F.r.H (J.image (fun i => D.a i.1 (E.p i.2))) = _
    rw [image_copies, D.paired]
  have hMW := rank_union_eq D.F.r D.roots_subset (D.roots_rank.trans D.total.symm) W
  have hRW := D.roots_copies_rank E.p J
  change D.F.r.H (D.rootsFin ∪ W) = _ at hRW
  have hcard : (J.card : ℝ) = ((half J false).card : ℝ) + ((half J true).card : ℝ) := by
    exact_mod_cast half_card J
  unfold Expansion.points score Rank.info
  change D.F.r.H D.M + D.F.r.H W - D.F.r.H (D.M ∪ W) - b * (J.card : ℝ) = _
  rw [D.total, ← hMW, hRW, hW, hcard, root_rank (E := E)]
  ring

theorem toSquare (D : Double E) : Nonempty (Square E) := by
  refine ⟨⟨D.F, dPos E D.a, dNeg E D.a D.x, D.x, D.M, D.mem, D.pos_full,
    D.negative_rank, D.eqn, D.output_indep, D.diff, ?_, ?_⟩⟩
  · intro b J
    rw [D.score_copies]
    linarith only [E.le_peak b (half J false), E.le_peak b (half J true)]
  · intro b J
    let B := (univ : Finset Bool) ×ˢ J
    have hB (u : Bool) : half B u = J := by
      ext i
      rw [mem_half]
      change (u, i) ∈ (univ : Finset Bool) ×ˢ J ↔ i ∈ J
      simp
    refine ⟨B, ?_, ?_⟩
    · rw [half_card, hB, hB]
      omega
    · rw [D.score_copies, hB, hB]
      ring

end Double
end Green27.M4.Trail
