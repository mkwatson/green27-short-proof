module

public import SpotProgram.ScoreNet
public import SpotProgram.ColorBatch

@[expose] public section

/-!
# A deterministic choice common to many rows

Pay for the selected letters out of the total score. A row may
appear any number of times in the indexing set, implementing weights.
-/
namespace Green27.Color
open Finset
open scoped Pointwise Classical
noncomputable section

variable {L ι : Type*} [Fintype L] [DecidableEq L] [DecidableEq ι]
  {I : Finset ι} {C b H d : ℕ}

omit [DecidableEq ι] in
theorem select [Nonempty L] (score : ι → Finset L → ℕ) (good : ι → Finset L → Prop)
    (hs : ∀ i ∈ I, ∀ S, score i S ≤ b)
    (hm : ∀ i ∈ I, ∀ S v, score i S ≤ score i (insert v S))
    (hg : ∀ i ∈ I, ∀ S, ¬good i S →
      Fintype.card L ≤ C * ∑ v, (score i (insert v S) - score i S)) :
    ∃ S : Finset L, S.card ≤ 4*C*b ∧
      ∃ J ⊆ I, 3*I.card ≤ 4*J.card ∧ ∀ i ∈ J, good i S := by
  by_cases hi : I.Nonempty
  case neg => exact ⟨∅,by simp,∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp hi]⟩
  let n := Fintype.card L
  let val := fun S => ∑ i ∈ I, score i S
  obtain ⟨S,_,hS,budget⟩ := select_budget univ val I.card (4*C)
  refine ⟨S,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hi)
    calc
      _ ≤ 4*C*val S := hS
      _ ≤ 4*C*(I.card*b) := Nat.mul_le_mul_left _ (by
        simpa [smul_eq_mul] using sum_le_card_nsmul I (fun i => score i S) b (fun i hi => hs i hi S))
      _ = _ := by ring
  let inc := fun i v => score i (insert v S) - score i S
  have hstep (v : L) : 4*C*(∑ i ∈ I, inc i v) ≤ I.card := by
    have he : ∑ i ∈ I, inc i v = val (insert v S) - val S :=
      sum_tsub_distrib I (fun i hi => hm i hi S v)
    have hh := budget {v} (subset_univ _)
    have hu : S ∪ {v} = insert v S := by ext; simp
    rw [hu,card_singleton,Nat.mul_one] at hh
    rw [he]
    exact hh
  let F := I.filter fun i => ¬good i S
  have hh : (4*F.card)*n ≤ I.card*n := by
    calc
      _ = 4 * ∑ _i ∈ F, n := by simp [mul_assoc]
      _ ≤ 4 * ∑ i ∈ F, C * ∑ v, inc i v := by
        exact Nat.mul_le_mul_left _ (sum_le_sum fun i hi =>
          hg i (mem_filter.mp hi).1 S (mem_filter.mp hi).2)
      _ ≤ 4 * ∑ i ∈ I, C * ∑ v, inc i v :=
        Nat.mul_le_mul_left _ (sum_le_sum_of_subset (filter_subset _ _))
      _ = ∑ v, 4*C*∑ i ∈ I, inc i v := by
        rw [← mul_sum,← mul_assoc,sum_comm,← mul_sum]
      _ ≤ ∑ _v : L, I.card := sum_le_sum (fun v _ => hstep v)
      _ = _ := by simp [n,mul_comm]
  have hh' : 4*F.card ≤ I.card := Nat.le_of_mul_le_mul_right hh Fintype.card_pos
  have := card_filter_add_card_filter_not (s:=I) fun i => good i S
  refine ⟨I.filter (fun i => good i S),filter_subset _ _,?_,fun i h => (mem_filter.mp h).2⟩
  unfold F at hh'
  omega

/-- A row with labels in L. For a chosen first output, collect all
second outputs it can reach. -/
structure Row (L : Type*) where
  Y : Finset L
  u : L → L
  v : L → L

namespace Row

def reached (r : Row L) (S : Finset L) : Finset L :=
  (r.Y.filter (fun y => r.u y ∈ S)).image r.v

omit [Fintype L] in
theorem mem_reached {r : Row L} {S : Finset L} {v : L} :
    v ∈ r.reached S ↔ ∃ y ∈ r.Y, r.u y ∈ S ∧ r.v y = v := by
  simp [reached,and_assoc]

omit [Fintype L] in
theorem grow (r : Row L) (S : Finset L) (u : L) :
    r.reached S ⊆ r.reached (insert u S) := by
  intro _ h
  obtain ⟨y,hy,ha,hb⟩ := mem_reached.mp h
  exact mem_reached.mpr ⟨y,hy,mem_insert_of_mem ha,hb⟩

/-- The loss budget is stated directly at the desired threshold d. -/
structure Regular (r : Row L) (H d C : ℕ) : Prop where
  first : ∀ u, (r.Y.filter fun y => r.u y = u).card ≤ H
  pair : ∀ u v, (r.Y.filter fun y => r.u y = u ∧ r.v y = v).card ≤ 1
  outside : ∀ V : Finset L, V.card < d → Fintype.card L ≤ C * (r.Y.filter fun y => r.v y ∉ V).card

variable {r : Row L}

private theorem step_bound (h : Regular r H d C) (S : Finset L) (u : L) :
    (r.reached (insert u S)).card ≤ (r.reached S).card + H := by
  have hs : r.reached (insert u S) ⊆ r.reached S ∪
      (r.Y.filter (fun y => r.u y = u)).image r.v := by
    intro v hv
    obtain ⟨y,hy,ha,hb⟩ := mem_reached.mp hv
    rcases mem_insert.mp ha with h'|h'
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h'⟩,hb⟩)
    · exact mem_union_left _ (mem_reached.mpr ⟨y,hy,h',hb⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (h.first u)) _))

private theorem step_score (h : Regular r H d C) (S : Finset L)
    (hn : (r.reached S).card < d) :
    Fintype.card L ≤ C*∑ u, (min (d+H) (r.reached (insert u S)).card -
      min (d+H) (r.reached S).card) := by
  let V := r.reached S
  let Y := r.Y.filter fun y => r.v y ∉ V
  have hsum : ∑ u, (Y.filter fun y => r.u y = u).card = Y.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hout : Fintype.card L ≤ C * Y.card := h.outside V hn
  apply hout.trans
  apply Nat.mul_le_mul_left C
  rw [← hsum]
  apply sum_le_sum
  intro u _
  have hu := step_bound h S u
  have hm : (Y.filter fun y => r.u y = u).card ≤
      (r.reached (insert u S) \ V).card := by
    apply card_le_card_of_injOn r.v
    · intro y hy
      obtain ⟨hY,he⟩ := mem_filter.mp hy
      obtain ⟨hr,hn'⟩ := mem_filter.mp hY
      exact mem_sdiff.mpr ⟨mem_reached.mpr ⟨y,hr,mem_insert.mpr (.inl he),rfl⟩,hn'⟩
    · intro y hy z hz he
      obtain ⟨hy,hyu⟩ := mem_filter.mp hy
      obtain ⟨hz,hzu⟩ := mem_filter.mp hz
      exact (card_le_one.mp (h.pair u (r.v z)))
        y (mem_filter.mpr ⟨(mem_filter.mp hy).1,hyu,he⟩)
        z (mem_filter.mpr ⟨(mem_filter.mp hz).1,hzu,rfl⟩)
  rw [card_sdiff_of_subset (r.grow S u)] at hm
  rwa [min_eq_right (by omega : (r.reached (insert u S)).card ≤ d+H),
    min_eq_right (by omega : (r.reached S).card ≤ d+H)]

omit [DecidableEq ι] in
theorem choose_first [Nonempty L] {rows : ι → Row L}
    (h : ∀ i ∈ I, Regular (rows i) H d C) :
    ∃ S : Finset L, S.card ≤ 4*C*(d+H) ∧
      ∃ J ⊆ I, 3*I.card ≤ 4*J.card ∧ ∀ i ∈ J, d ≤ ((rows i).reached S).card := by
  apply select (I:=I) (fun i S => min (d+H) ((rows i).reached S).card)
    (fun i S => d ≤ ((rows i).reached S).card)
  · exact fun _ _ _ => min_le_left _ _
  · exact fun i _ S v => min_le_min le_rfl (card_le_card ((rows i).grow S v))
  · exact fun i hi S hn => step_score (h i hi) S (lt_of_not_ge hn)


end Row

omit [DecidableEq ι] in
theorem hit [Nonempty L] (f : ι → Finset L)
    (h : ∀ i ∈ I, Fintype.card L ≤ C * (f i).card) :
    ∃ S : Finset L, S.card ≤ 4*C ∧
      ∃ J ⊆ I, 3*I.card ≤ 4*J.card ∧ ∀ i ∈ J, ∃ v ∈ S, v ∈ f i := by
  let good := fun i (S : Finset L) => ∃ v ∈ S, v ∈ f i
  let score := fun i S => if good i S then 1 else 0
  rw [← Nat.mul_one (4*C)]
  refine select score good (fun _ _ _ => by unfold score; split <;> omega) ?_ ?_
  · intro i _ S v
    by_cases hh : good i S
    · obtain ⟨u,hu,hf⟩ := hh
      have hh' : good i (insert v S) := ⟨u,mem_insert_of_mem hu,hf⟩
      simp [score,hh',show good i S from ⟨u,hu,hf⟩]
    · simp [score,hh]
  · intro i hi S hn
    apply (h i hi).trans
    apply Nat.mul_le_mul_left _
    rw [show (f i).card = ∑ v, if v ∈ f i then 1 else 0 by simp]
    apply sum_le_sum
    intro v _
    split
    · rename_i hv
      have hh : good i (insert v S) := ⟨v,mem_insert_self _ _,hv⟩
      simp [score,hh,hn]
    · exact Nat.zero_le _

end

noncomputable section

variable {L ι : Type*} [Fintype L] [DecidableEq L] [DecidableEq ι]
  {I : Finset ι} {C H d : ℕ}

/-- The first and second letters can come from different alphabets.
In §6 the first letter is a partner and the second is an exit label. -/
structure ExitRow (L M : Type*) where
  Y : Finset L
  u : L → L
  v : L → M

namespace ExitRow

variable {M : Type*} [DecidableEq M]

def reached (r : ExitRow L M) (S : Finset L) : Finset M :=
  (r.Y.filter (fun y => r.u y ∈ S)).image r.v

omit [Fintype L] in
theorem mem_reached {r : ExitRow L M} {S : Finset L} {v : M} :
    v ∈ r.reached S ↔ ∃ y ∈ r.Y, r.u y ∈ S ∧ r.v y = v := by
  simp [reached,and_assoc]

omit [Fintype L] in
theorem grow (r : ExitRow L M) (S : Finset L) (u : L) :
    r.reached S ⊆ r.reached (insert u S) := by
  intro _ h
  obtain ⟨y,hy,ha,hb⟩ := mem_reached.mp h
  exact mem_reached.mpr ⟨y,hy,mem_insert_of_mem ha,hb⟩

/-- The loss budget is stated directly at the desired threshold d. -/
structure Regular (r : ExitRow L M) (H d C : ℕ) : Prop where
  first : ∀ u, (r.Y.filter fun y => r.u y = u).card ≤ H
  pair : ∀ u v, (r.Y.filter fun y => r.u y = u ∧ r.v y = v).card ≤ 1
  outside : ∀ V : Finset M, V.card < d → Fintype.card L ≤ C * (r.Y.filter fun y => r.v y ∉ V).card

variable {r : ExitRow L M}

private theorem step_bound (h : Regular r H d C) (S : Finset L) (u : L) :
    (r.reached (insert u S)).card ≤ (r.reached S).card + H := by
  have hs : r.reached (insert u S) ⊆ r.reached S ∪
      (r.Y.filter (fun y => r.u y = u)).image r.v := by
    intro v hv
    obtain ⟨y,hy,ha,hb⟩ := mem_reached.mp hv
    rcases mem_insert.mp ha with h'|h'
    · exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,h'⟩,hb⟩)
    · exact mem_union_left _ (mem_reached.mpr ⟨y,hy,h',hb⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_image_le.trans (h.first u)) _))

private theorem step_score (h : Regular r H d C) (S : Finset L)
    (hn : (r.reached S).card < d) :
    Fintype.card L ≤ C*∑ u, (min (d+H) (r.reached (insert u S)).card -
      min (d+H) (r.reached S).card) := by
  let V := r.reached S
  let Y := r.Y.filter fun y => r.v y ∉ V
  have hsum : ∑ u, (Y.filter fun y => r.u y = u).card = Y.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hout : Fintype.card L ≤ C * Y.card := h.outside V hn
  apply hout.trans
  apply Nat.mul_le_mul_left C
  rw [← hsum]
  apply sum_le_sum
  intro u _
  have hu := step_bound h S u
  have hm : (Y.filter fun y => r.u y = u).card ≤
      (r.reached (insert u S) \ V).card := by
    apply card_le_card_of_injOn r.v
    · intro y hy
      obtain ⟨hY,he⟩ := mem_filter.mp hy
      obtain ⟨hr,hn'⟩ := mem_filter.mp hY
      exact mem_sdiff.mpr ⟨mem_reached.mpr ⟨y,hr,mem_insert.mpr (.inl he),rfl⟩,hn'⟩
    · intro y hy z hz he
      obtain ⟨hy,hyu⟩ := mem_filter.mp hy
      obtain ⟨hz,hzu⟩ := mem_filter.mp hz
      exact (card_le_one.mp (h.pair u (r.v z)))
        y (mem_filter.mpr ⟨(mem_filter.mp hy).1,hyu,he⟩)
        z (mem_filter.mpr ⟨(mem_filter.mp hz).1,hzu,rfl⟩)
  rw [card_sdiff_of_subset (r.grow S u)] at hm
  rwa [min_eq_right (by omega : (r.reached (insert u S)).card ≤ d+H),
    min_eq_right (by omega : (r.reached S).card ≤ d+H)]

omit [DecidableEq ι] in
theorem choose_first [Nonempty L] {rows : ι → ExitRow L M}
    (h : ∀ i ∈ I, Regular (rows i) H d C) :
    ∃ S : Finset L, S.card ≤ 4*C*(d+H) ∧
      ∃ J ⊆ I, 3*I.card ≤ 4*J.card ∧ ∀ i ∈ J, d ≤ ((rows i).reached S).card := by
  apply select (I:=I) (fun i S => min (d+H) ((rows i).reached S).card)
    (fun i S => d ≤ ((rows i).reached S).card)
  · exact fun _ _ _ => min_le_left _ _
  · exact fun i _ S v => min_le_min le_rfl (card_le_card ((rows i).grow S v))
  · exact fun i hi S hn => step_score (h i hi) S (lt_of_not_ge hn)


end ExitRow

end
end Green27.Color
