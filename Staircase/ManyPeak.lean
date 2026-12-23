import Staircase.ManyRank

/-! A high-scoring collection of h independent letters spends a penalty b
for each extra use of a position. This detects every overlap at once. -/
open Finset
namespace Green27.M4.Trail.ManyFold
noncomputable section
variable {V I : Type} [DecidableEq V] [DecidableEq I] {h d : ℕ}
  {b f a e : ℝ} (r : Rank V) (L : I → V)

private lemma information (y : Fin h → V)
    (ind : ∀ J : Finset (Fin h), r.H (J.image y) = J.card)
    (S : Fin h → Finset I) (J : Finset (Fin h)) :
    ∑ t ∈ J, r.info {y t} ((S t).image L) ≤
      r.info (J.image y) ((J.biUnion S).image L) := by
  induction J using Finset.induction_on with
  | empty => simpa using r.info_nonneg ∅ ∅
  | @insert t J ht ih =>
    have hu : r.info {y t} (J.image y) = 0 := by
      have h1 := ind {t}
      rw [image_singleton,card_singleton,Nat.cast_one] at h1
      unfold Rank.info
      rw [h1,ind, singleton_union,← image_insert,ind,card_insert_of_notMem ht]
      push_cast
      ring
    rw [sum_insert ht,image_insert,← singleton_union,biUnion_insert,image_union]
    exact (add_le_add le_rfl ih).trans (r.info_overlap _ _ _ _ hu)

private lemma penalty {M : Finset V} (y : Fin h → V) (hy : ∀ t, y t ∈ M)
    (ind : ∀ J : Finset (Fin h), r.H (J.image y) = J.card)
    (S : Fin h → Finset I) (b : ℝ) :
    (∑ t, score r L b {y t} (S t)) +
      b * (((∑ t, (S t).card : ℕ):ℝ) - (univ.biUnion S).card) ≤
      score r L b M (univ.biUnion S) := by
  have sub : univ.image y ⊆ M := image_subset_iff.mpr fun _ _ => hy _
  have inf := (information r L y ind S univ).trans (r.info_left sub _)
  unfold score
  rw [sum_sub_distrib,← mul_sum,Nat.cast_sum,mul_sub]
  linarith only [inf]

private lemma joint_score (full : ∀ U : Finset I, r.H (U.image L) = U.card)
    (S : Fin h → Finset I) (M : Finset V) (b : ℝ)
    (sz : ∑ t, (S t).card = (univ.biUnion S).card) :
    ∑ t, score r L b M (S t) ≤ score r L b M (univ.biUnion S) := by
  have step (J : Finset (Fin h)) :
      r.cond ((J.biUnion S).image L) M ≤ ∑ t ∈ J, r.cond ((S t).image L) M := by
    induction J using Finset.induction_on with
    | empty => simp [Rank.cond]
    | @insert t J ht ih =>
      rw [biUnion_insert,image_union,r.chain,sum_insert ht]
      exact add_le_add le_rfl ((r.cond_anti _ subset_union_right).trans ih)
  have expr (U) : score r L b M U = (1-b) * U.card - r.cond (U.image L) M := by
    unfold score
    rw [r.info_symm,r.info_eq,full]
    ring
  simp_rw [expr]
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,sz]
  exact sub_le_sub_left (step univ) _

private lemma uniform_sum (h : ℕ) (f : ℝ) : ∑ _t : Fin h, f = h*f := by
  simp [nsmul_eq_mul]

/-- Clip one maximizing set for each output. The multiset of the clipped
blocks has exactly the prescribed join, with no loss of multiplicity. -/
theorem peak_partition {M : Finset V} (y : Fin h → V) (hy : ∀ t, y t ∈ M)
    (ind : ∀ J : Finset (Fin h), r.H (J.image y) = J.card)
    (full : ∀ U : Finset I, r.H (U.image L) = U.card)
    (ha : 0 ≤ a) (hb : e < b) (he : a + h*(2*a) ≤ e)
    (high : ∀ U, score r L b M U ≤ h*f+a)
    {B : Finset I} (sz : B.card = h*d) (low : h*f-a ≤ score r L b M B)
    (witness : ∀ t, ∃ W, f ≤ score r L b {y t} W ∧
      ∀ U, score r L b {y t} U ≤ score r L b {y t} W)
    (large : ∀ t, (∀ U, score r L b {y t} U ≤ f+a) →
      ∀ U, f-2*a ≤ score r L b {y t} U → d ≤ U.card) :
    ∃ S : Fin h → Finset I, (∀ t, (S t).card = d) ∧
      (univ.val.map (fun t => (S t).val)).join = B.val ∧
      ∀ t, Matched r L b e M (S t) (y t) := by
  choose W hw best using witness
  let g (t : Fin h) := score r L b {y t}
  let G := score r L b M
  have ea : a ≤ e := (le_add_of_nonneg_right (by positivity)).trans he
  have ep : 0 ≤ e := ha.trans ea
  have bp : 0 < b := ep.trans_lt hb
  have cost := (penalty r L y hy ind W b).trans (high _)
  have gap : ((univ.biUnion W).card:ℝ) ≤ ↑(∑ t, (W t).card) :=
    Nat.cast_le.mpr card_biUnion_le
  have total : ∑ t, g t (W t) ≤ h*f+a :=
    (le_add_of_nonneg_right (mul_nonneg bp.le (sub_nonneg.mpr gap))).trans cost
  have upper (t) (U) : g t U ≤ f+a := by
    have le := single_le_sum (f := fun u => g u (W u) - f)
      (fun u _ => sub_nonneg.mpr (hw u)) (mem_univ t)
    rw [sum_sub_distrib,uniform_sum] at le
    exact (best t U).trans (by change g t (W t) ≤ _; linarith only [le,total])
  let S (t) := W t ∩ B
  have sub (t) : {y t} ⊆ M := singleton_subset_iff.mpr (hy t)
  have near (t) : f-2*a ≤ g t (S t) := by
    have clip := score_clip r L b full (sub t) (W t) B
    unfold g S
    linarith only [clip,low,high (W t ∪ B),hw t]
  have sizes (t) : d ≤ (S t).card := large t (upper t) _ (near t)
  have sumlow : h*(f-2*a) ≤ ∑ t, g t (S t) := by
    rw [← uniform_sum]
    exact sum_le_sum fun t _ => near t
  have nodup : ∑ t, (S t).card = (univ.biUnion S).card := by
    apply le_antisymm _ card_biUnion_le
    by_contra! bad
    have diff : ((univ.biUnion S).card:ℝ) + 1 ≤ ↑(∑ t, (S t).card) := by exact_mod_cast bad
    have pay := mul_le_mul_of_nonneg_left diff bp.le
    rw [mul_add,mul_one] at pay
    have p := (penalty r L y hy ind S b).trans (high _)
    rw [mul_sub] at p sumlow
    unfold g at sumlow
    linarith only [p,pay,he,hb,sumlow]
  have cover : univ.biUnion S = B := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨t,_,ht⟩ := mem_biUnion.mp hi
      exact (mem_inter.mp ht).2
    rw [← nodup,sz]
    simpa using (sum_le_sum (s:=univ) (f:=fun _ => d) (g:=fun t => (S t).card)
      fun t _ => sizes t)
  have card (t) : (S t).card = d := by
    have tot : ∑ _ : Fin h, d = ∑ u, (S u).card := by rw [nodup,cover,sz]; simp
    exact ((sum_eq_sum_iff_of_le (fun u _ => sizes u)).mp tot t (mem_univ _)).symm
  refine ⟨S,card,?_,?_⟩
  · rw [← cover,biUnion_val]
    symm
    apply Multiset.eq_of_le_of_card_le (Multiset.dedup_le _)
    change (univ.val.map (fun t => (S t).val)).join.card ≤ (univ.biUnion S).card
    have eq : (univ.val.map (fun t => (S t).val)).map Multiset.card =
        (univ : Finset (Fin h)).val.map (fun _ => d) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun t _ => card t
    rw [Multiset.card_join,eq,Multiset.map_const',Multiset.sum_replicate,cover,sz]
    simp
  intro t
  have dom (u) : g u (S u) ≤ G (S u) := score_mono r L b (sub u) _
  have imp := single_le_sum (f:=fun u => G (S u) - g u (S u))
    (fun u _ => sub_nonneg.mpr (dom u)) (mem_univ t)
  rw [sum_sub_distrib] at imp
  have up : ∑ u, G (S u) ≤ h*f+a := (joint_score r L full S M b nodup).trans (high _)
  have loss : G (S t) - g t (S t) ≤ e := by
    rw [mul_sub] at sumlow
    linarith only [up,sumlow,he,imp]
  constructor
  · unfold G g score at loss
    linarith only [loss,ep]
  intro J hj
  have inc := score_union_increment r L b full {y t} hj
  have u := upper t (J ∪ S t)
  have v := near t
  unfold g at u v
  linarith only [inc,u,v,ea,ep]

end
end Green27.M4.Trail.ManyFold
