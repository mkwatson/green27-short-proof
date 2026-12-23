module

public import SpotProgram.Constant.ColorPath
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

@[expose] public section

/-! Simultaneous cancellation in the different powers of two. -/

namespace Green27.Constant.Color
open Finset
open scoped Pointwise Classical
noncomputable section

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {A B P : Finset G} {x : ι → G} {I J : Finset ι} {w : ι → ℕ} {l d k : ℕ}

def boxes (B : Finset G) : ℕ → Finset G
  | 0 => {0}
  | l+1 => boxes B l + B.image (fun x => (2^l : ℕ) • x)

theorem boxes_card (B : Finset G) (l : ℕ) : (boxes B l).card ≤ B.card^l := by
  induction l with
  | zero => simp [boxes]
  | succ l ih =>
    rw [boxes,pow_succ]
    exact card_add_le.trans (Nat.mul_le_mul ih card_image_le)

theorem boxes_mono (h : 0 ∈ B) : boxes B l ⊆ boxes B (l+1) := by
  intro a ha
  rw [boxes]
  simpa using add_mem_add ha (mem_image_of_mem (fun x => (2^l : ℕ) • x) h)

def value (x : ι → G) (w : ι → ℕ) (I : Finset ι) : G := ∑ i ∈ I, (2^(w i) : ℕ) • x i

omit [DecidableEq G] [DecidableEq ι] in
theorem value_const (h : ∀ i ∈ I, w i = l) :
    value x w I = (2^l : ℕ) • ∑ i ∈ I, x i := by
  rw [value,smul_sum]
  exact sum_congr rfl (fun i hi => by rw [h i hi])

omit [DecidableEq G] in
theorem value_union (h : Disjoint I J) :
    value x w (I ∪ J) = value x w I + value x w J := sum_union h

omit [DecidableEq G] in
theorem value_sdiff (h : J ⊆ I) :
    value x w (I\J) + value x w J = value x w I := sum_sdiff h

omit [DecidableEq ι] in
theorem total_mem (h : ∀ i ∈ I, x i ∈ A) : ∑ i ∈ I, x i ∈ I.card • A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    rw [card_insert_of_notMem hn,succ_nsmul,sum_insert hn,add_comm (x i)]
    exact add_mem_add (ih (fun _ h' => h _ (mem_insert_of_mem h'))) (h _ (mem_insert_self _ _))

theorem finish_value (hb : 0 ∈ B) (hs : ∀ i ∈ I, x i ∈ B) (hk : I.card ≤ k)
    (hw : ∀ i ∈ I, w i < l) : value x w I ∈ boxes (k • B) l := by
  induction l generalizing I with
  | zero =>
    have he : I = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero _) (hw i hi)
    simp [he,value,boxes]
  | succ l ih =>
    let T := I.filter fun i => w i = l
    have hT : T ⊆ I := filter_subset _ _
    have hr : I\T ⊆ I := sdiff_subset
    have hl (i) (hi : i ∈ I\T) : w i < l := by
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hw _ hm)) fun e =>
        hn (mem_filter.mpr ⟨hm,e⟩)
    rw [← value_sdiff hT,boxes]
    refine add_mem_add (ih (fun i hi => hs i (hr hi)) ((card_le_card hr).trans hk) hl) ?_
    rw [value_const (l:=l) (fun _ h => (mem_filter.mp h).2)]
    exact mem_image_of_mem _ (nsmul_subset_nsmul (Subset.refl B) hb
      ((card_le_card hT).trans hk) (total_mem (fun _ hi => hs _ (hT hi))))

/-- Tag a letter by its coefficient class, keeping just one occurrence. -/
def tags (l : ℕ) (P : Finset G) : Finset G :=
  insert 0 ((range l).biUnion fun j => P.image fun a => (2^j : ℕ) • a)

lemma tags_zero (l : ℕ) (P : Finset G) : 0 ∈ tags l P := mem_insert_self _ _

lemma tags_mono {m : ℕ} (hl : l ≤ m) (hp : P ⊆ B) : tags l P ⊆ tags m B := by
  apply insert_subset_insert
  intro x hx
  obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j,range_mono hl hj,image_mono _ hp hx⟩

lemma tags_card (l : ℕ) (P : Finset G) : (tags l P).card ≤ l*P.card + 1 := by
  apply (card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply card_biUnion_le.trans
  simpa using (sum_le_sum (s:=range l) (fun j _ =>
    (card_image_le (s:=P) (f:=fun a => (2^j : ℕ) • a))))

lemma tags_mem {a : G} {j : ℕ} (hj : j < l) (ha : a ∈ P) :
    (2^j : ℕ) • a ∈ tags l P :=
  mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image_of_mem _ ha⟩)

lemma tags_sum {a : G} {j m : ℕ} (hj : j < l) (ha : a ∈ m • P) :
    (2^j : ℕ) • a ∈ m • tags l P := by
  obtain ⟨f,hf⟩ := mem_nsmul.mp ha
  have he : ∑ i, (f i).val = a := by simpa only [List.sum_ofFn] using hf
  rw [← he,smul_sum]
  simpa using total_mem (I:=univ) (x:=fun i => (2^j : ℕ) • (f i).val)
    (fun i _ => tags_mem hj (f i).property)

variable {μ : G → ℕ}

/-- Apply the weighted path lemma in all occupied classes of coefficients. -/
private theorem classes (hk0 : 0 < k) (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B) (hd : 0 < d)
    (hk : (∑ a ∈ B, μ a) ≤ k*d) (hs : ∀ i ∈ J, WeightedSupply B P μ d (x i)) (hw : ∀ i ∈ J, w i < l) :
    ∃ S ⊆ J, J.card ≤ 2*S.card ∧ ∃ T ⊆ S, 2*T.card ≤ S.card ∧
      ∃ b ∈ boxes (k • (B-B)) l, ∃ e ∈ (2^l*J.card) • P,
        e ∈ S.card • tags l P ∧ value x w S = b+e+2 • value x w T := by
  induction l generalizing J with
  | zero =>
    have he : J = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => (Nat.not_lt_zero _) (hw i hi)
    subst J
    exact ⟨∅,subset_rfl,by simp,∅,subset_rfl,by simp,0,by simp [boxes],0,by simp,by simp,by simp [value]⟩
  | succ l ih =>
    let H := J.filter fun i => w i = l
    have hH : H ⊆ J := filter_subset _ _
    have hR : J\H ⊆ J := sdiff_subset
    have hl (i) (hi : i ∈ J\H) : w i < l := by
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (hw _ hm)) fun e =>
        hn (mem_filter.mpr ⟨hm,e⟩)
    obtain ⟨S,hS,hc,T,hT,ht,b,hb',e,he,htag,eq⟩ := ih (fun i hi => hs i (hR hi)) hl
    obtain ⟨V,hV,hc',W,hW,ht',a,ha,f,hf,eq'⟩ :=
      weighted_cancel hk0 hp hb hd hk (fun i hi => hs i (hH hi))
    have hs' : Disjoint S V := disjoint_left.mpr fun _ hi hv => (mem_sdiff.mp (hS hi)).2 (hV hv)
    have ht'' := hs'.mono hT hW
    have hsize := card_sdiff_add_card_eq_card hH
    refine ⟨S ∪ V, union_subset (hS.trans hR) (hV.trans hH),?_,T ∪ W,union_subset_union hT hW,
      ?_,b + (2^l:ℕ) • a,?_,e + (2^l:ℕ) • f,?_,?_,?_⟩
    · rw [card_union_of_disjoint hs']
      omega
    · rw [card_union_of_disjoint ht'',card_union_of_disjoint hs']
      omega
    · rw [boxes]
      exact add_mem_add hb' (mem_image_of_mem _ ha)
    · have hf' := nsmul_mem_nsmul (n:=2^l) hf
      rw [← mul_nsmul] at hf'
      have hm := add_mem_add he hf'
      rw [← add_nsmul,Nat.mul_comm V.card,← Nat.mul_add] at hm
      apply nsmul_subset_nsmul (Subset.refl P) hP _ hm
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (by have := card_le_card hV; omega)
    · rw [card_union_of_disjoint hs',add_nsmul]
      exact add_mem_add (nsmul_subset_nsmul_left (tags_mono (Nat.le_succ _) (Subset.refl _)) htag)
        (tags_sum (Nat.lt_succ_self _) hf)
    · have hwl (i) (hi : i ∈ V) : w i = l := (mem_filter.mp (hV hi)).2
      rw [value_union hs',value_union ht'',value_const hwl,
        value_const (l:=l) (fun i hi => hwl i (hW hi)),eq,eq',smul_add (2^l:ℕ),
        smul_add (2^l:ℕ),smul_comm (2^l:ℕ) (2:ℕ)]
      abel


/-- On doubling the backwards terms the same array of inputs can be
retained. Only its active indices and their exponents change. -/
theorem weighted_list (hk0 : 0 < k) (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B) (hd : 0 < d)
    (hk : (∑ a ∈ B, μ a) ≤ k*d) (hs : ∀ i ∈ J, WeightedSupply B P μ d (x i))
    (hJ : J ⊆ I) (hw : ∀ i ∈ I, w i < l) :
    ∃ R ⊆ I, 4*R.card+J.card ≤ 4*I.card ∧ ∃ w' : ι → ℕ, (∀ i ∈ R, w' i < l+1) ∧
      ∃ b ∈ boxes (k • (B-B)) l, ∃ e ∈ (2^l*I.card) • P,
        e ∈ (2*(I.card - R.card)) • tags l P ∧
        value x w I = value x w' R + b + e := by
  obtain ⟨S,hS,hc,T,hT,ht,b,hb',e,he,htag,eq⟩ :=
    classes hk0 hp hP hb hd hk hs (fun i hi => hw i (hJ hi))
  have hI := hS.trans hJ
  have hsub := hT.trans hI
  have hdis : Disjoint (I\S) T := disjoint_left.mpr fun _ hi ht' => (mem_sdiff.mp hi).2 (hT ht')
  let w' := fun i => if i ∈ T then w i + 1 else w i
  have hi : (I\S) ∪ T ⊆ I := union_subset sdiff_subset hsub
  refine ⟨(I\S) ∪ T,hi,?_,w',?_,b,hb',e,
    nsmul_subset_nsmul (Subset.refl P) hP (Nat.mul_le_mul_left _ (card_le_card hJ)) he,?_,?_⟩
  · rw [card_union_of_disjoint hdis]
    have := card_sdiff_add_card_eq_card hI
    omega
  · intro i h
    have := hw i (hi h)
    unfold w'
    split <;> omega
  · apply nsmul_subset_nsmul (Subset.refl _) (tags_zero _ _) _ htag
    rw [card_union_of_disjoint hdis]
    have := card_sdiff_add_card_eq_card hI
    omega
  · have h1 : value x w' (I\S) = value x w (I\S) := by
      apply sum_congr rfl
      intro i hh
      simp [w',disjoint_left.mp hdis hh]
    have h2 : value x w' T = 2 • value x w T := by
      rw [value,value,smul_sum]
      apply sum_congr rfl
      intro i hi'
      simp only [w',hi',ite_true,pow_succ,mul_nsmul]
    rw [← value_sdiff hI,eq,value_union hdis,h1,h2]
    abel

theorem one_list (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B) (hd : 0 < d)
    (hk : B.card ≤ k*d) (hs : ∀ i ∈ J, Supply B P d (x i))
    (hJ : J ⊆ I) (hw : ∀ i ∈ I, w i < l) :
    ∃ R ⊆ I, 4*R.card+J.card ≤ 4*I.card ∧ ∃ w' : ι → ℕ, (∀ i ∈ R, w' i < l+1) ∧
      ∃ b ∈ boxes (k • (B-B)) l, ∃ e ∈ (2^l*I.card) • P,
        e ∈ (2*(I.card - R.card)) • tags l P ∧
        value x w I = value x w' R + b + e := by
  have hk0 : 0 < k := by
    have := card_pos.mpr (show B.Nonempty from ⟨0,hb⟩)
    by_contra! hn
    rw [show k=0 by omega,zero_mul] at hk
    omega
  exact weighted_list hk0 hp hP hb hd (by simpa using hk)
    (fun i hi => (hs i hi).weighted) hJ hw

end
end Green27.Constant.Color
