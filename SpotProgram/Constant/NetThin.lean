module

public import SpotProgram.Constant.ScoreNet
public import SpotProgram.Constant.NetCover

@[expose] public section

/-! A set of exceptional partners is fixed without consulting the table.
Outside it, every particular displacement has at most D sources. -/

namespace Green27.Constant.Net
open Finset Real Tableaux
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S M : Finset G}
  {D N : ℕ} {p : Cover A S D N} {I J : Finset S} {T : Table S}

theorem many_centers (hp : Stable p)
    (hc : ∀ i : S, ∃ j ∈ J, i.val-j.val ∈ sep A.card • errors p.P p.r) :
    39*S.card < 40*J.card := by
  have h := hp ∅ (empty_subset _) (J.image Subtype.val)
    (image_subset_iff.mpr fun j _ => j.property) (by
      simp only [card_empty,mul_zero,zero_add]
      exact Nat.mul_le_mul_left _ (card_le_card (image_subset_iff.mpr fun j _ => j.property))) (by
      intro a ha
      obtain ⟨j,hj,he⟩ := hc ⟨a,ha⟩
      refine ⟨j.val,mem_image_of_mem _ hj,?_⟩
      simpa only [Cover.cost,union_empty] using separate_sub _ _ p.zero he)
  rwa [card_image_of_injective _ Subtype.val_injective] at h

theorem Stable.small (hp : Stable p) (hm : M ⊆ A) (hc : D*M.card ≤ 2*I.card)
    (h : ∀ i ∈ I, ∃ j : S, j ≠ i ∧ i.val-j.val ∈ p.cost M) :
    20*I.card < S.card := by
  let R := p.cost M
  have h0 : 0 ∈ R := p.zero_cost M
  have hn : -R = R := by
    unfold R Cover.cost
    rw [neg_add,← neg_nsmul,errors_symm,neg_sub]
  obtain ⟨J,hsep,hcover⟩ := separated_net S (2 • R) (zero_mem_nsmul h0)
    (by rw [← neg_nsmul,hn])
  let f (i : S) := univ.filter fun j : S => i.val-j.val ∈ R
  have hd : (J : Set S).PairwiseDisjoint f := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro k hik hjk
    apply hij (hsep _ hi _ hj ?_)
    have hk : -(j.val-k.val) ∈ R := hn ▸ neg_mem_neg (mem_filter.mp hjk).2
    rw [two_nsmul,show i.val-j.val = (i.val-k.val) + -(j.val-k.val) by abel]
    exact add_mem_add (mem_filter.mp hik).2 hk
  have hcount : 2*J.card + I.card ≤ 2*(univ : Finset S).card := by
    apply cluster_count f hd (fun _ _ => subset_univ _) (subset_univ _)
    intro i _
    have hi : i ∈ f i := mem_filter.mpr ⟨mem_univ _,by simpa using h0⟩
    by_cases hiI : i ∈ I
    · obtain ⟨j,hj,hij⟩ := h i hiI
      have htwo : 1 < (f i).card := one_lt_card.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩,i,hi,hj⟩
      omega
    have h1 := card_pos.mpr (show (f i).Nonempty from ⟨_,hi⟩)
    have h2 := card_pos.mpr (show (f i \ I).Nonempty from ⟨_,mem_sdiff.mpr ⟨hi,hiI⟩⟩)
    omega
  rw [card_univ,Fintype.card_coe] at hcount
  have hh := hp M hm (J.image Subtype.val)
    (image_subset_iff.mpr fun j _ => j.property) (by
      rw [card_image_of_injective _ Subtype.val_injective]
      omega) (by
      intro a ha
      obtain ⟨j,hj,he⟩ := hcover ⟨a,ha⟩
      exact ⟨j.val,mem_image_of_mem _ hj,he⟩)
  rw [card_image_of_injective _ Subtype.val_injective] at hh
  omega

def incident (p : Cover A S D N) (M : Finset G) : Finset S :=
  univ.filter fun y => ∃ v : S, v ≠ y ∧ y.val-v.val ∈ p.cost M

/-- Simultaneous control after adjoining any two names. -/
theorem Stable.expose (hp : Stable p) :
    ∃ M, 20*(incident p M).card < S.card ∧ ∀ i u : S,
      (incident p (insert u.val (insert i.val M)) \ incident p M).card ≤ D := by
  let H := incident p
  have hmono {M₁ M₂ : Finset G} (h : M₁ ⊆ M₂) : H M₁ ⊆ H M₂ := by
    have hmarks : p.P ∪ M₁ ⊆ p.P ∪ M₂ := union_subset_union_right h
    have hcost : p.cost M₁ ⊆ p.cost M₂ :=
      add_subset_add (Subset.refl _) (sub_subset_sub hmarks hmarks)
    intro y hy
    obtain ⟨v,hv,he⟩ := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨mem_univ _,v,hv,hcost he⟩
  obtain ⟨M,hMsub,hpaid,budget⟩ := select_budget A (fun M => (H M).card) D 2
  have hsmall : 20*(H M).card < S.card := by
    refine hp.small hMsub hpaid ?_
    · exact fun _ hy => (mem_filter.mp hy).2
  -- This choice of marks controls every pair of additional centers.
  have hnew (i u : S) : (H (insert u.val (insert i.val M)) \ H M).card ≤ D := by
    have heq : M ∪ {u.val,i.val} = insert u.val (insert i.val M) := by
      ext
      simp [or_left_comm]
    have hcost := (budget {u.val,i.val}
      (insert_subset (p.sub u.property) (singleton_subset_iff.mpr (p.sub i.property)))).trans
        (Nat.mul_le_mul_left D card_le_two)
    rw [heq] at hcost
    rw [card_sdiff_of_subset (hmono (fun _ hy => mem_insert_of_mem (mem_insert_of_mem hy)))]
    omega
  exact ⟨M,hsmall,hnew⟩

def sources (I : Finset S) (E : Finset G) (i u : S) : Finset S :=
  (I.erase i).filter fun y => ∃ v : S, v ≠ y ∧ i.val-u.val-(v.val-y.val) ∈ E

theorem sparse {c : ℕ} (hp : Stable p) (hc : 15*c ≤ I.card) (hm : 10*S.card ≤ 11*I.card)
    (ht : TableBounds I Subtype.val T (reach A.card • errors p.P p.r))
    (hne : ∀ i ∈ I, ∃ Z : Finset S, 256*Z.card ≤ c ∧
      ∀ j ∈ I.erase i, j ∉ Z → T i j true ≠ j ∧ T i j false ≠ j) :
    ∀ i ∈ I, ∃ X : Finset S, 18*X.card ≤ I.card ∧
      (∀ u, (sources I (reach A.card • errors p.P p.r) i u \ X).card ≤ D) ∧
      (∀ y ∈ I.erase i, y ∉ X → ∀ b, y ∈ sources I (reach A.card • errors p.P p.r) i (T i y b)) := by
  let H := incident p
  obtain ⟨M,hsmall,hnew⟩ := hp.expose
  change 20*(H M).card < S.card at hsmall
  intro i hi
  obtain ⟨Z,hz,hrow⟩ := hne i hi
  let X := Z ∪ H M
  have hX : X.card ≤ Z.card + (H M).card := card_union_le _ _
  refine ⟨X,by omega,?_,?_⟩
  · intro u
    let M' := insert u.val (insert i.val M)
    have hsub : sources I (reach A.card • errors p.P p.r) i u \ X ⊆ H M' \ H M := by
      intro j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      obtain ⟨v,hv,he⟩ := (mem_filter.mp hj).2
      have hu' : u.val ∈ p.P ∪ M' := mem_union_right _ (mem_insert_self _ _)
      have hi' : i.val ∈ p.P ∪ M' := mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))
      have hd : j.val-v.val ∈ p.cost M' :=
        mem_add.mpr ⟨_,he,_,sub_mem_sub hu' hi',by abel⟩
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,v,hv,hd⟩,fun h => hn (mem_union_right _ h)⟩
    exact (card_le_card hsub).trans (hnew i u)
  · intro y hy hnot b
    have hne' := hrow y hy (fun h => hnot (mem_union_left _ h))
    have hv : T i y (!b) ≠ y := by
      cases b
      · exact hne'.1
      · exact hne'.2
    have hsum : (T i y b).val + (T i y (!b)).val = (T i y true).val + (T i y false).val := by
      cases b
      · exact add_comm _ _
      · rfl
    refine mem_filter.mpr ⟨hy,T i y (!b),hv,?_⟩
    rw [show i.val-(T i y b).val-((T i y (!b)).val-y.val) =
      i.val+y.val-((T i y b).val+(T i y (!b)).val) by abel, hsum]
    exact ht.equation i hi y hy

end
end Green27.Constant.Net
