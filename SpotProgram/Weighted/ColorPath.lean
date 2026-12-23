module

public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push

@[expose] public section

/-!
# A cancellation lemma for colored differences

The vertices are the alphabet B. An occurrence of a summand is a color.
Each color has a large minimum vertex-cover weight. Peeling vertices of low color
degree gives a trail of fresh colors. We only keep its endpoints and the
set of colors traversed against their orientation.
-/

namespace Green27.Weighted.Color
open Finset
open scoped Pointwise Classical

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {B P : Finset G} {x : ι → G} {I : Finset ι} {r d k m : ℕ}

/-- An undirected edge with an allowable signed error at one orientation. -/
def Edge (P : Finset G) (z a b : G) : Prop :=
  z - (a-b) ∈ P ∨ z - (b-a) ∈ P

omit [DecidableEq G] in
theorem Edge.flip {z a b : G} (h : Edge P z a b) : Edge P z b a := h.symm

/-- Every set hitting all the edges of this color has at least d members. -/
def Supply (B P : Finset G) (d : ℕ) (z : G) : Prop :=
  ∀ S : Finset G, (∀ a ∈ B, ∀ b ∈ B, Edge P z a b → a ∈ S ∨ b ∈ S) → d ≤ S.card

omit [DecidableEq G] in
theorem Supply.mono {Q : Finset G} {z : G} (h : Supply B P d z)
    (hs : P ⊆ Q) : Supply B Q d z :=
  fun S ht => h S (fun _ ha _ hb he => ht _ ha _ hb (Or.imp (fun h => hs h) (fun h => hs h) he))

/-- One common choice of nonnegative integer weights works for all the
colors in a list. Rational weights can be scaled by a common denominator. -/
def WeightedSupply (B P : Finset G) (μ : G → ℕ) (d : ℕ) (z : G) : Prop :=
  ∀ S : Finset G, (∀ a ∈ B, ∀ b ∈ B, Edge P z a b → a ∈ S ∨ b ∈ S) →
    d ≤ ∑ a ∈ S, μ a

omit [DecidableEq G] in
theorem Supply.weighted {z : G} (h : Supply B P d z) :
    WeightedSupply B P (fun _ => 1) d z := fun S hs => by simpa using h S hs

variable {μ : G → ℕ}

private noncomputable def incident (B P : Finset G) (x : ι → G) (I : Finset ι) (a : G) :=
  I.filter fun i => ∃ b ∈ B, Edge P (x i) a b

/-- The induction also returns a certificate when the peeling deletes
everything. A deleted vertex is charged its weight at most r times. -/
private theorem peel (μ : G → ℕ) (B P : Finset G) (x : ι → G) (I : Finset ι) (r : ℕ) :
    (∃ U ⊆ B, U.Nonempty ∧ ∀ a ∈ U, r < (incident U P x I a).card) ∨
      ∃ f : ι → Finset G, (∑ i ∈ I, ∑ a ∈ f i, μ a) ≤ r*(∑ a ∈ B, μ a) ∧
        ∀ i ∈ I, ∀ a ∈ B, ∀ b ∈ B, Edge P (x i) a b → a ∈ f i ∨ b ∈ f i := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hn : B.Nonempty
    · by_cases hh : ∀ a ∈ B, r < (incident B P x I a).card
      · exact .inl ⟨B,subset_rfl,hn,hh⟩
      push Not at hh
      obtain ⟨v,hv,hdeg⟩ := hh
      rcases ih (B.erase v) (erase_ssubset hv) with ⟨U,hU,h⟩|⟨f,hf,ht⟩
      · exact .inl ⟨U,hU.trans (erase_subset _ _),h⟩
      let D := incident B P x I v
      let g := fun i => if i ∈ D then insert v (f i) else f i
      have hs (i) : f i ⊆ g i := by unfold g; split <;> simp
      refine .inr ⟨g,?_,?_⟩
      · have hd : D ⊆ I := filter_subset _ _
        have hd' : ∑ i ∈ I, (if i ∈ D then μ v else 0) = D.card*μ v := by
          rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hd]
          simp
        calc
          _ ≤ ∑ i ∈ I, ((∑ a ∈ f i, μ a) + if i ∈ D then μ v else 0) := by
            apply sum_le_sum
            intro i _
            unfold g
            split
            · by_cases hi : v ∈ f i
              · rw [insert_eq_of_mem hi]; omega
              · rw [sum_insert hi,add_comm]
            · omega
          _ ≤ r*(∑ a ∈ B.erase v, μ a) + r*μ v := by
            rw [sum_add_distrib,hd']
            exact Nat.add_le_add hf (Nat.mul_le_mul_right _ hdeg)
          _ = _ := by rw [← Nat.left_distrib,sum_erase_add _ _ hv]
      · intro i hi a ha b hb h
        by_cases he : a = v
        · subst a
          have hD : i ∈ D := mem_filter.mpr ⟨hi,b,hb,h⟩
          exact .inl (by simp [g,hD])
        by_cases he' : b = v
        · subst b
          have hD : i ∈ D := mem_filter.mpr ⟨hi,a,ha,h.flip⟩
          exact .inr (by simp [g,hD])
        exact (ht i hi a (mem_erase.mpr ⟨he,ha⟩) b (mem_erase.mpr ⟨he',hb⟩) h).imp
          (fun h => hs _ h) (fun h => hs _ h)
    · right
      rw [not_nonempty_iff_eq_empty.mp hn]
      exact ⟨fun _ => ∅,by simp,by simp⟩

private theorem core (hs : ∀ i ∈ I, WeightedSupply B P μ d (x i)) (h : r*(∑ a ∈ B, μ a) < I.card*d) :
    ∃ U ⊆ B, U.Nonempty ∧ ∀ a ∈ U, r < (incident U P x I a).card := by
  rcases peel μ B P x I r with hc|⟨f,hf,ht⟩
  · exact hc
  have h' : (∑ _i ∈ I, d) ≤ ∑ i ∈ I, ∑ a ∈ f i, μ a :=
    sum_le_sum (fun i hi => hs i hi _ (ht i hi))
  simp only [sum_const,smul_eq_mul] at h'
  omega

/-- A color never repeats, although vertices may repeat. -/
private theorem trail {U : Finset G} {L : Finset ι}
    (hs : -P = P) (hc : ∀ a ∈ U, r < (incident U P x I a).card)
    (hm : L.card + m ≤ r+1) {a : G} (ha : a ∈ U) :
    ∃ S ⊆ I \ L, S.card = m ∧ ∃ T ⊆ S, ∃ b ∈ U, ∃ e ∈ m • P,
      ∑ i ∈ S, x i = a-b+e+2 • (∑ i ∈ T, x i) := by
  induction m generalizing a L with
  | zero =>
    exact ⟨∅,empty_subset _,rfl,∅,subset_rfl,a,ha,0,by simp,by simp⟩
  | succ m ih =>
    have hn : ¬incident U P x I a ⊆ L := fun h => by
      have := card_le_card h
      have := hc a ha
      omega
    obtain ⟨i,hi,hL⟩ := not_subset.mp hn
    obtain ⟨hi,b,hb,h⟩ := mem_filter.mp hi
    have hh : (insert i L).card + m ≤ r+1 := by rw [card_insert_of_notMem hL]; omega
    obtain ⟨S,hS,hcS,T,hT,c,hc',e,he,heq⟩ := ih hh hb
    have hn : i ∉ S := fun h => (mem_sdiff.mp (hS h)).2 (mem_insert_self _ _)
    have ht : i ∉ T := fun h => hn (hT h)
    have hsub : S ⊆ I \ L := hS.trans (fun _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
      fun h' => (mem_sdiff.mp h).2 (mem_insert_of_mem h')⟩)
    refine ⟨insert i S,insert_subset (mem_sdiff.mpr ⟨hi,hL⟩) hsub,by
      rw [card_insert_of_notMem hn,hcS],?_⟩
    rw [succ_nsmul,sum_insert hn,heq]
    rcases h with h|h
    · exact ⟨T,hT.trans (subset_insert _ _),c,hc',_,add_mem_add he h,by abel⟩
    · have h' : -(x i - (b-a)) ∈ P := hs ▸ neg_mem_neg h
      exact ⟨insert i T,insert_subset_insert i hT,c,hc',_,add_mem_add he h',
        by rw [sum_insert ht]; abel⟩


/-- A weighted cover forces a trail whose colors are distinct. -/
theorem one_trail (hp : -P = P) (hs : ∀ i ∈ I, WeightedSupply B P μ d (x i))
    (h : r*(∑ a ∈ B, μ a) < I.card*d) :
    ∃ S ⊆ I, S.card = r+1 ∧ ∃ T ⊆ S, 2*T.card ≤ S.card ∧
      ∃ b ∈ B-B, ∃ e ∈ S.card • P, ∑ i ∈ S, x i = b+e+2 • (∑ i ∈ T, x i) := by
  obtain ⟨U,hU,⟨a,ha⟩,hc⟩ := core hs h
  obtain ⟨S,hS,hcS,T,hT,b,hb,e,he,heq⟩ :=
    trail (L := ∅) (m := r+1) hp hc (by simp) ha
  refine ⟨S,hS.trans sdiff_subset,hcS,?_⟩
  rw [hcS]
  by_cases hle : 2*T.card ≤ r+1
  · exact ⟨T,hT,hle,_,sub_mem_sub (hU ha) (hU hb),e,he,heq⟩
  have hr := card_sdiff_add_card_eq_card hT
  have he' : -e ∈ (r+1) • P := by rw [← hp,neg_nsmul]; exact neg_mem_neg he
  refine ⟨S\T,sdiff_subset,by omega,_,sub_mem_sub (hU hb) (hU ha),-e,he',?_⟩
  rw [sum_sdiff_eq_sub hT,heq]
  abel

private theorem gather (hp : -P = P) (hb : 0 ∈ B) (hd : 0 < d)
    (hk : (∑ a ∈ B, μ a) ≤ k*d) (hs : ∀ i ∈ I, WeightedSupply B P μ d (x i)) (r c : ℕ) :
    ∃ S ⊆ I, ((I\S).card ≤ r*k ∨ c*(r+1) ≤ S.card) ∧
      ∃ T ⊆ S, 2*T.card ≤ S.card ∧
        ∃ b ∈ c • (B-B), ∃ e ∈ S.card • P,
          ∑ i ∈ S, x i = b+e+2 • (∑ i ∈ T, x i) := by
  induction c generalizing I with
  | zero =>
    exact ⟨∅,empty_subset _,Or.inr (by simp),∅,subset_rfl,by simp,0,by simp,0,by simp,by simp⟩
  | succ c ih =>
    by_cases ht : I.card ≤ r*k
    · have h0 : 0 ∈ B-B := by simpa using sub_mem_sub hb hb
      exact ⟨∅,empty_subset _,Or.inl (by simpa),∅,subset_rfl,by simp,0,zero_mem_nsmul h0,
        0,by simp,by simp⟩
    have h : r*(∑ a ∈ B, μ a) < I.card*d := by
      apply (Nat.mul_le_mul_left r hk).trans_lt
      rw [← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hd
    obtain ⟨S,hS,hcS,T,hT,htc,b,hb',e,he,heq⟩ := one_trail hp hs h
    obtain ⟨V,hV,hcv,W,hW,hwc,u,hu,f,hf,hf'⟩ :=
      ih (I:=I\S) (fun i hi => hs i (mem_sdiff.mp hi).1)
    have hdis : Disjoint V S := disjoint_left.mpr fun _ hi => (mem_sdiff.mp (hV hi)).2
    have hd' := hdis.mono hW hT
    refine ⟨V ∪ S,union_subset (hV.trans sdiff_subset) hS,?_,W ∪ T,union_subset_union hW hT,
      ?_,u+b,by rw [succ_nsmul]; exact add_mem_add hu hb',f+e,?_,?_⟩
    · rcases hcv with hcv|hcv
      · left
        rwa [show I \ (V ∪ S) = (I\S)\V by ext; simp; tauto]
      · right
        rw [card_union_of_disjoint hdis,Nat.succ_mul]
        omega
    · rw [card_union_of_disjoint hd',card_union_of_disjoint hdis]
      omega
    · rw [card_union_of_disjoint hdis,add_nsmul]
      exact add_mem_add hf he
    · rw [sum_union hdis,sum_union hd',hf',heq]
      abel

/-- At most k pairs of endpoints suffice. The colors of T are
traversed backwards, and those of I minus S have not been used. -/
theorem weighted_cancel (hk0 : 0 < k) (hp : -P = P) (hb : 0 ∈ B) (hd : 0 < d)
    (hk : (∑ a ∈ B, μ a) ≤ k*d) (hs : ∀ i ∈ I, WeightedSupply B P μ d (x i)) :
    ∃ S ⊆ I, I.card ≤ 2*S.card ∧
      ∃ T ⊆ S, 2*T.card ≤ S.card ∧
        ∃ b ∈ k • (B-B), ∃ e ∈ S.card • P,
          ∑ i ∈ S, x i = b+e+2 • (∑ i ∈ T, x i) := by
  have hk' : 0 < 2*k := by omega
  let r := I.card / (2*k)
  obtain ⟨S,hS,hn,w⟩ := gather hp hb hd hk hs r k
  refine ⟨S,hS,?_,w⟩
  rcases hn with hn|hn
  · have hh : r*(2*k) ≤ I.card := Nat.div_mul_le_self _ _
    rw [show r*(2*k)=2*(r*k) by ring] at hh
    have := card_sdiff_add_card_eq_card hS
    omega
  · have hh : I.card < (r+1)*(2*k) := (Nat.div_lt_iff_lt_mul hk').mp (by unfold r; omega)
    rw [show (r+1)*(2*k) = 2*(k*(r+1)) by ring] at hh
    omega

/-- The ordinary cardinality version used for the main theorem. -/
theorem cancel (hp : -P = P) (hb : 0 ∈ B) (hd : 0 < d)
    (hk : B.card ≤ k*d) (hs : ∀ i ∈ I, Supply B P d (x i)) :
    ∃ S ⊆ I, I.card ≤ 2*S.card ∧
      ∃ T ⊆ S, 2*T.card ≤ S.card ∧
        ∃ b ∈ k • (B-B), ∃ e ∈ S.card • P,
          ∑ i ∈ S, x i = b+e+2 • (∑ i ∈ T, x i) := by
  have hk0 : 0 < k := by
    have := card_pos.mpr (show B.Nonempty from ⟨0,hb⟩)
    by_contra! hn
    rw [show k=0 by omega,zero_mul] at hk
    omega
  exact weighted_cancel hk0 hp hb hd (by simpa using hk) (fun i hi => (hs i hi).weighted)

end Green27.Weighted.Color
