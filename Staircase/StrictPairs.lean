import Staircase.PartitionCount

open Finset ThreeReps
open scoped Pointwise
namespace Green27.Coincidence
variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A C R : Finset G} {k h d D : ℕ} {t w : G}

def Rich (C : Finset G) (D : ℕ) : Prop :=
  ∀ x ∈ C, D ≤ (firsts C (x+x)).card

def Doubles (G : Type) [AddCommGroup G] : Prop :=
  ∀ x y : G, x+x = y+y → x = y

/-- Exclude the remaining letters, their reflections and at most one midpoint.
Each unordered pair has at most two surviving orientations. -/
theorem fill_pair (odd : Doubles G) (sub : R ⊆ A)
    (many : 2*k + 2*R.card + 1 ≤ (firsts A w).card) :
    k ≤ (strict A (R.card+2) ((∑ x ∈ R, x) + w)).card := by
  let F := firsts A w
  let M := F.filter fun x => x = w-x
  let bad := (R ∪ R.image (w - ·)) ∪ M
  let U := F \ bad
  have cm : M.card ≤ 1 := by
    apply card_le_one_iff.mpr
    intro x y hx hy
    apply odd
    exact (eq_sub_iff_add_eq.mp (mem_filter.mp hx).2).trans
      (eq_sub_iff_add_eq.mp (mem_filter.mp hy).2).symm
  have cb : bad.card ≤ 2*R.card+1 := (card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      ((Nat.add_le_add_left (card_image_le (f := (w - ·)) (s := R)) R.card).trans_eq
        (two_mul R.card).symm)) cm)
  have big : 2*k ≤ U.card := by
    have hh := card_le_card_sdiff_add_card (s := F) (t := bad)
    change F.card ≤ U.card + bad.card at hh
    change _ ≤ F.card at many
    omega
  let p (x : G) := insert x (insert (w-x) R)
  let Y := strict A (R.card+2) ((∑ x ∈ R, x) + w)
  have valid {x} (hx : x ∈ U) : x ∉ R ∧ w-x ∉ R ∧ x ≠ w-x := by
    obtain ⟨hf,nb⟩ := mem_sdiff.mp hx
    refine ⟨fun hm => nb (mem_union_left _ (mem_union_left _ hm)),
      fun hm => nb (mem_union_left _ (mem_union_right _
        (mem_image.mpr ⟨_,hm,sub_sub_cancel _ _⟩))),
      fun he => nb (mem_union_right _ (mem_filter.mpr ⟨hf,he⟩))⟩
  have maps (x) (hx : x ∈ U) : p x ∈ Y := by
    obtain ⟨ha,hb⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    obtain ⟨nx,ny,ne⟩ := valid hx
    have nm : x ∉ insert (w-x) R := fun h => (mem_insert.mp h).elim ne nx
    refine mem_strict.mpr ⟨⟨insert_subset ha (insert_subset hb sub),?_⟩,?_⟩
    · rw [card_insert_of_notMem nm,card_insert_of_notMem ny]
    · rw [sum_insert nm,sum_insert ny]; abel
  have bound := card_le_mul_card_image_of_maps_to maps 2 fun T ht => by
    have rr : R ⊆ T ∨ (U.filter fun x => p x = T) = ∅ := by
      by_cases ne : (U.filter fun x => p x = T).Nonempty
      · obtain ⟨x,hx⟩ := ne
        rw [← (mem_filter.mp hx).2]
        exact .inl ((subset_insert _ _).trans (subset_insert _ _))
      exact .inr (not_nonempty_iff_eq_empty.mp ne)
    rcases rr with sub' | e
    · apply le_trans (card_le_card (t := T \ R) ?_)
      · rw [card_sdiff_of_subset sub',(mem_strict.mp ht).1.2]
        omega
      intro x hx
      obtain ⟨hu,he⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨he ▸ (mem_insert_self _ _ : x ∈ p x),(valid hu).1⟩
    · rw [e,card_empty]; omega
  exact Nat.le_of_mul_le_mul_left (big.trans bound) (by decide : 0 < 2)

/-- The two occurrences of an atom need not be in identical blocks. -/
lemma Rich.shared (rich : Rich C D) {x u v : G} (hx : x ∈ C)
    (hu : u ∈ d • C) (hv : v ∈ d • C) :
    D ≤ (firsts ((d+1) • C) (u+x+(v+x))).card := by
  rw [succ_nsmul]
  apply (rich x hx).trans
  apply card_le_card_of_injOn (fun y => u+y) _ (fun _ _ _ _ e => add_left_cancel e)
  intro y hy
  obtain ⟨hy,hz⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨add_mem_add hu hy,?_⟩
  rw [show u+x+(v+x)-(u+y) = v+(x+x-y) by abel]
  exact add_mem_add hv hz

lemma Rich.sumset (rich : Rich C D) (hd : 0 < d) : Rich (d • C) D := by
  obtain _|d := d
  · omega
  intro z hz
  rw [succ_nsmul] at hz
  obtain ⟨u,hu,x,hx,rfl⟩ := mem_add.mp hz
  exact rich.shared hx hu hu

/-- A repeated letter in a word can be replaced after the other inputs
have been made distinct. -/
lemma realize (odd : Doubles G) (rich : Rich A D) (hd : 2*h+1 ≤ D)
    (ht : t ∈ h • A) : (strict A h t).Nonempty := by
  induction h generalizing t with
  | zero =>
    have he : t = 0 := by simpa using ht
    exact ⟨∅,mem_strict.mpr (by simp [he])⟩
  | succ h ih =>
    rw [succ_nsmul] at ht
    obtain ⟨u,hu,x,hx,rfl⟩ := mem_add.mp ht
    obtain ⟨T,hT⟩ := ih (by omega) hu
    obtain ⟨⟨sub,size⟩,eq⟩ := mem_strict.mp hT
    by_cases hm : x ∈ T
    · have c : (T.erase x).card + 1 = h := (card_erase_add_one hm).trans size
      have enough := fill_pair (k := 1) odd ((erase_subset x T).trans sub)
        ((show 2*1+2*(T.erase x).card+1 ≤ D by omega).trans (rich x hx))
      rw [show (T.erase x).card + 2 = h+1 by omega,← add_assoc,
        sum_erase_add _ _ hm,eq] at enough
      exact card_pos.mp enough
    exact ⟨insert x T,mem_strict.mpr ⟨⟨insert_subset hx sub,
      (card_insert_of_notMem hm).trans (by rw [size])⟩,by rw [sum_insert hm,eq,add_comm]⟩⟩

theorem rich_pair_count (odd : Doubles G) (rich : Rich A D)
    (hd : 2*k + 2*h + 1 ≤ D) (ht : t ∈ h • A)
    (many : D ≤ (firsts A w).card) :
    k ≤ (strict A (h+2) (t+w)).card := by
  obtain ⟨R,hr⟩ := realize odd rich (by omega) ht
  obtain ⟨⟨sub,size⟩,eq⟩ := mem_strict.mp hr
  have key := fill_pair (k := k) odd sub ((show 2*k+2*R.card+1 ≤ D by omega).trans many)
  rwa [size,eq] at key

end Green27.Coincidence
