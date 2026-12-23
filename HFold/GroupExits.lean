import Staircase.GroupExits
import HFold.DenseBlocks

open Finset
namespace HFold.Table
variable {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G] {h : ℕ}

private lemma separate_blocks {S : Finset G} (hh : 2 ≤ h)
    (hS : (2 * h) ^ S.card < (Nat.card G).minFac) :
    ∃ g : S → ℤ, Function.Injective g ∧ ∀ u v : Fin h → S,
      (∑ i, (u i).val) = (∑ i, (v i).val) → (∑ i, g (u i)) = ∑ i, g (v i) := by
  classical
  let preserves (w : S → ℤ) := ∀ u v : Fin h → S,
    (∑ i, (u i).val) = (∑ i, (v i).val) → (∑ i, w (u i)) = ∑ i, w (v i)
  have grow (T : Finset (S × S)) : ∃ w : S → ℤ, preserves w ∧
      ∀ q ∈ T, q.1 ≠ q.2 → w q.1 ≠ w q.2 := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp [preserves],by simp⟩
    | @insert p T _ ih =>
      obtain ⟨w,hw,sep⟩ := ih
      by_cases e : p.1 = p.2
      · exact ⟨w,hw,fun q hq => (mem_insert.mp hq).elim
          (fun eq ne => (ne (eq.symm ▸ e)).elim) (sep q)⟩
      obtain ⟨v,ne,hv⟩ := separate_pair hh hS e
      let M := (∑ q : S×S, |w q.1 - w q.2|) + 1
      let z (x : S) := w x + M*v x
      refine ⟨z,?_,?_⟩
      · intro u u' he
        simp only [z,sum_add_distrib,← mul_sum,hw _ _ he,hv _ _ he]
      · intro q hq diff equal
        have heq : w q.1 - w q.2 + M*(v q.1-v q.2) = 0 := by
          dsimp [z] at equal
          linarith only [equal]
        have dvd : M ∣ w q.1 - w q.2 := ⟨-(v q.1-v q.2),by linarith only [heq]⟩
        have small : |w q.1-w q.2| < M := by
          unfold M
          have h := single_le_sum (f := fun t : S×S => |w t.1-w t.2|)
            (fun t _ => abs_nonneg _) (mem_univ q)
          omega
        have zero := Int.eq_zero_of_abs_lt_dvd dvd small
        rcases mem_insert.mp hq with rfl | inT
        · rw [zero,zero_add] at heq
          have pos := (abs_nonneg _).trans_lt small
          exact ne (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left pos.ne'))
        · exact sep _ inT diff (sub_eq_zero.mp zero)
  obtain ⟨w,hw,sep⟩ := grow univ
  exact ⟨w,fun x y e => by_contra (fun ne => sep (x,y) (mem_univ _) ne e),hw⟩

private lemma block_max {S : Finset G} (hh : 2 ≤ h)
    (hS : (2 * h) ^ S.card < (Nat.card G).minFac)
    (B : Fin h → Finset S) (hb : ∀ i, (B i).Nonempty) :
    ∃ x : Fin h → S, (∀ i, x i ∈ B i) ∧ ∀ y : Fin h → S, (∀ i, y i ∈ B i) →
      (∑ i, (x i).val) = (∑ i, (y i).val) → x = y := by
  obtain ⟨g, hinj, hs⟩ := separate_blocks hh hS
  choose x hx hm using fun i => (B i).exists_max_image g (hb i)
  refine ⟨x, hx, fun y hy he => ?_⟩
  funext i
  apply hinj
  by_contra hne
  exact (sum_lt_sum (fun j _ => hm j _ (hy j))
    ⟨i, mem_univ _, lt_of_le_of_ne (hm i _ (hy i)) (Ne.symm hne)⟩).ne (hs x y he).symm

/-- Alternatives for inputs with distinct letters suffice for the local exits. -/
theorem exits_of_distinct {A : Finset G} {K : ℕ} (hh : 2 ≤ h)
    (hu : ∀ u : Multiset G, u.card = h → (∀ x ∈ u, x ∈ A) → u.Nodup →
      ∃ v : Multiset G, v.card = h ∧ (∀ x ∈ v, x ∈ A) ∧ v.sum = u.sum ∧ v ≠ u)
    (hp : (2 * h) ^ (h * K) < (Nat.card G).minFac) : Exits A h K := by
  classical
  intro ι _ b I hc hb small
  obtain ⟨i, hi⟩ := enumerate I hc
  have imem (j : Fin h) : i j ∈ I := by
    change i j ∈ I.val
    rw [← hi]
    exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)
  let S := I.biUnion fun j => A.filter fun a => b a = j
  have size : S.card ≤ h * K := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _j ∈ I, K := sum_le_sum fun j hj => (small j hj).le
      _ = _ := by simp [hc]
  have bound := (Nat.pow_le_pow_right (show 0 < 2 * h by omega) size).trans_lt hp
  have hS (j : Fin h) (x : G) (hx : x ∈ A) (he : b x = i j) : x ∈ S :=
    mem_biUnion.mpr ⟨i j, imem j, mem_filter.mpr ⟨hx, he⟩⟩
  let B (j : Fin h) := univ.filter fun x : S => x.val ∈ A ∧ b x.val = i j
  have hn (j : Fin h) : (B j).Nonempty := by
    obtain ⟨x, hx, he⟩ := hb _ (imem j)
    exact ⟨⟨x, hS j x hx he⟩, mem_filter.mpr ⟨mem_univ _, hx, he⟩⟩
  obtain ⟨x, hx, unique⟩ := block_max hh bound B hn
  let z (j : Fin h) := (x j).val
  let u : Multiset G := ↑(List.ofFn z)
  have huc : u.card = h := by simp [u]
  have hua : ∀ a ∈ u, a ∈ A := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
    exact (mem_filter.mp (hx j)).2.1
  have he : u.map b = I.val := by
    have eq : b ∘ z = i := funext fun j => (mem_filter.mp (hx j)).2.2
    simpa [u, List.map_ofFn, eq] using hi
  have nodup : u.Nodup := Multiset.Nodup.of_map b (he.symm ▸ I.nodup)
  obtain ⟨v, hvc, hva, hsum, hne⟩ := hu u huc hua nodup
  refine ⟨u, v, huc, hvc, hua, hva, hsum.symm, he, ?_⟩
  intro e
  obtain ⟨y, hy, rfl⟩ := reorder b i v (e.trans (he.trans hi.symm))
  have hya (j : Fin h) := hva (y j) (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
  let w (j : Fin h) : S := ⟨y j, hS j _ (hya j) (hy j)⟩
  have hw : x = w := unique w (fun j => mem_filter.mpr ⟨mem_univ _, hya j, hy j⟩)
    (by simpa [u, z, w, List.sum_ofFn] using hsum.symm)
  exact hne (by simp [u, z, hw, w])

end HFold.Table
