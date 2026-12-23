module

public import SpotProgram.ShortProof.Potential
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Green27.ShortProof
open Finset

variable {L : Type*} [DecidableEq L]

/-- Pay for a finite subset with its own score. No extension can earn
more than the price of the elements added. -/
theorem select_budget (W : Finset L) (value : Finset L → ℕ) (a b : ℕ) :
    ∃ P ⊆ W, a*P.card ≤ b*value P ∧
      ∀ T ⊆ W, b*(value (P ∪ T) - value P) ≤ a*T.card := by
  let F := W.powerset.filter fun P => a*P.card ≤ b*value P
  have mem (P : Finset L) : P ∈ F ↔ P ⊆ W ∧ a*P.card ≤ b*value P := by simp [F]
  obtain ⟨P,hP,hmax⟩ := F.exists_max_image value ⟨∅,(mem _).mpr ⟨empty_subset _,by simp⟩⟩
  obtain ⟨hsub,hcost⟩ := (mem P).mp hP
  refine ⟨P,hsub,hcost,fun T hT => ?_⟩
  by_contra! h
  have hu := Nat.mul_le_mul_left a (card_union_le P T)
  rw [Nat.mul_add] at hu
  rw [Nat.mul_sub] at h
  have bound : a*(P ∪ T).card ≤ b*value (P ∪ T) := by omega
  have hle := hmax _ ((mem _).mpr ⟨union_subset hsub hT,bound⟩)
  have := Nat.mul_le_mul_left b hle
  omega

/-- Optimize separately at each scale. The cost of the centers uses only
their cardinality, so there is no need to coordinate different scales. -/
theorem score_net [Fintype L] (N : L → Finset L)
    {m D : ℝ} (hm : 0 < m) (hd : 0 < D) (hc : (Fintype.card L : ℝ) ≤ 3 * m) :
    ∃ C : Finset L, (C.card : ℝ) ≤ 3 * D ∧ ∀ i,
      (∃ y ∈ C, ∃ u ∈ N y, u ∈ N i) ∨ ((N i).card : ℝ) * D ≤ m := by
  let score (C : Finset L) := ((C.biUnion N).card : ℝ)*D - C.card*m
  obtain ⟨C,_,opt⟩ := Finset.exists_max_image univ.powerset score
    ⟨∅,mem_powerset.mpr (subset_univ _)⟩
  refine ⟨C,?_,fun i => ?_⟩
  · have paid : 0 ≤ score C := by simpa [score] using opt ∅ (mem_powerset.mpr (subset_univ _))
    have hu : ((C.biUnion N).card:ℝ) ≤ 3*m :=
      (Nat.cast_le.mpr (card_le_univ _)).trans hc
    apply le_of_mul_le_mul_right _ hm
    unfold score at paid
    linarith only [paid,mul_le_mul_of_nonneg_right hu hd.le]
  · by_cases h : ∃ y ∈ C, ∃ u ∈ N y, u ∈ N i
    · exact Or.inl h
    have dis : Disjoint (N i) (C.biUnion N) := by
      apply disjoint_left.mpr
      intro u hu hu'
      obtain ⟨y,hy,hy'⟩ := mem_biUnion.mp hu'
      exact h ⟨y,hy,u,hy',hu⟩
    have hh := opt (insert i C) (mem_powerset.mpr (subset_univ _))
    unfold score at hh
    rw [biUnion_insert,card_union_of_disjoint dis,Nat.cast_add] at hh
    have hi : ((insert i C).card:ℝ) ≤ C.card+1 := by exact_mod_cast card_insert_le i C
    exact Or.inr (by linarith only [hh,mul_le_mul_of_nonneg_right hi hm.le])

end Green27.ShortProof

/-!
# A deterministic choice common to many rows

Pay for the selected letters out of the total score. A row may
appear any number of times in the indexing set, implementing weights.
-/
namespace Green27.ShortProof.Color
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

/-- The first and second letters can come from different alphabets.
In the packing step the first letter is a partner and the second is an exit label. -/
structure Row (L M : Type*) where
  Y : Finset L
  u : L → L
  v : L → M

namespace Row

variable {M : Type*} [DecidableEq M]

def reached (r : Row L M) (S : Finset L) : Finset M :=
  (r.Y.filter (fun y => r.u y ∈ S)).image r.v

omit [Fintype L] in
theorem mem_reached {r : Row L M} {S : Finset L} {v : M} :
    v ∈ r.reached S ↔ ∃ y ∈ r.Y, r.u y ∈ S ∧ r.v y = v := by
  simp [reached,and_assoc]

omit [Fintype L] in
theorem grow (r : Row L M) (S : Finset L) (u : L) :
    r.reached S ⊆ r.reached (insert u S) := by
  intro _ h
  obtain ⟨y,hy,ha,hb⟩ := mem_reached.mp h
  exact mem_reached.mpr ⟨y,hy,mem_insert_of_mem ha,hb⟩

/-- The loss budget is stated directly at the desired threshold d. -/
structure Regular (r : Row L M) (H d C : ℕ) : Prop where
  first : ∀ u, (r.Y.filter fun y => r.u y = u).card ≤ H
  pair : ∀ u v, (r.Y.filter fun y => r.u y = u ∧ r.v y = v).card ≤ 1
  outside : ∀ V : Finset M, V.card < d → Fintype.card L ≤ C * (r.Y.filter fun y => r.v y ∉ V).card

variable {r : Row L M}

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
theorem choose_first [Nonempty L] {rows : ι → Row L M}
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
end Green27.ShortProof.Color

namespace Green27.ShortProof
open Finset

/-- Label each available partner once. A few labels covering many partners
in one row let us pay those partners. Otherwise select partners and
then labels to hit the rows themselves. -/
theorem score_pins {G : Type*} [DecidableEq G] (W B : Finset G) (r : ℕ)
    (hr : 0 < r) (hW : W.card ≤ r^2) (hB : B ⊆ W)
    (paid : Finset G → G → Prop)
    (hpair : ∀ i ∈ B, ∀ j ∈ B, ∃ v ∈ W,
      ∀ P : Finset G, v ∈ P → (i ∈ P → paid P j) ∧ (j ∈ P → paid P i)) :
    ∃ P ⊆ W, P.card ≤ 36*r ∧ ∃ X ⊆ B, B.card ≤ 4*X.card ∧ ∀ i ∈ X, paid P i := by
  classical
  by_cases h : B.Nonempty
  case neg => exact ⟨∅,by simp,by simp,∅,by simp,by simp [not_nonempty_iff_eq_empty.mp h],by simp⟩
  obtain ⟨x,hx⟩ := h
  have : Nonempty B := ⟨⟨x,hx⟩⟩
  have : Nonempty W := ⟨⟨x,hB hx⟩⟩
  have inside {A : Finset G} (T : Finset A) : T.image Subtype.val ⊆ A :=
    image_subset_iff.mpr fun t _ => t.property
  have labels (i : G) (hi : i ∈ B) (j : B) :
      ∃ v : W, ∀ P : Finset G, v.val ∈ P → (i ∈ P → paid P j) ∧ (j.val ∈ P → paid P i) := by
    obtain ⟨v,hv,h⟩ := hpair i hi j j.property
    exact ⟨⟨v,hv⟩,h⟩
  choose! v hv using labels
  let R (i : G) : Color.Row B W := ⟨univ, id, v i⟩
  let covered (i : G) (V : Finset W) := univ.filter fun j => v i j ∈ V
  by_cases dense : ∃ i ∈ B, ∃ V : Finset W, V.card < r ∧ B.card ≤ 4*(covered i V).card
  · -- Mark the row and the labels covering a quarter of the partners.
    obtain ⟨i,hi,V,hV,hcover⟩ := dense
    refine ⟨insert i (V.image Subtype.val),insert_subset (hB hi) (inside V),?_,
      (covered i V).image Subtype.val,inside _,?_,?_⟩
    · have := (card_insert_le i (V.image Subtype.val)).trans (Nat.add_le_add_right card_image_le 1)
      omega
    · rwa [card_image_of_injective _ Subtype.val_injective]
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    obtain ⟨_,hjV⟩ := mem_filter.mp hj
    exact (hv i hi j _ (mem_insert_of_mem (mem_image_of_mem _ hjV))).1 (mem_insert_self _ _)
  -- Each partner occurs just once. Choose partners first, then hit the reached labels.
  push Not at dense
  have regular (i : G) (hi : i ∈ B) : (R i).Regular 1 r 4 := by
    refine ⟨fun u => card_le_one.mpr ?_,fun u w => card_le_one.mpr ?_,?_⟩
    · exact fun y hy z hz => (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    · exact fun y hy z hz => (mem_filter.mp hy).2.1.trans (mem_filter.mp hz).2.1.symm
    · intro V hV
      rw [Fintype.card_coe]
      change B.card ≤ 4*(univ.filter fun j => v i j ∉ V).card
      have part := card_filter_add_card_filter_not (s:=(univ : Finset B)) fun j => v i j ∈ V
      rw [card_univ,Fintype.card_coe] at part
      have few := dense i hi V hV
      unfold covered at few
      omega
  obtain ⟨P,hP,A,hA,ha,reach⟩ := Color.Row.choose_first regular
  have large (i : G) (hi : i ∈ A) : Fintype.card W ≤ r*((R i).reached P).card := by
    rw [Fintype.card_coe]
    exact hW.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (reach i hi))
  obtain ⟨Q,hQ,X,hX,hx,hit⟩ := Color.hit (fun i => (R i).reached P) large
  refine ⟨P.image Subtype.val ∪ Q.image Subtype.val,union_subset ((inside P).trans hB) (inside Q),
    ?_,X,hX.trans hA,by omega,?_⟩
  · have := (card_union_le (P.image Subtype.val) (Q.image Subtype.val)).trans
      (Nat.add_le_add card_image_le card_image_le)
    omega
  intro i hi
  obtain ⟨w,hw,hw'⟩ := hit i hi
  obtain ⟨j,_,hPj,rfl⟩ := Color.Row.mem_reached.mp hw'
  exact (hv i (hA (hX hi)) j _ (mem_union_right _ (mem_image_of_mem _ hw))).2
    (mem_union_left _ (mem_image_of_mem _ hPj))

end Green27.ShortProof
