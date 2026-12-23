import Staircase.Support

namespace HFold.Table
open Finset

/-- Rotate each non-singleton fibre. A fixed point certifies uniqueness. -/
theorem successor {α β : Type*} [Finite α] (f : α → β) :
    ∃ σ : α → α, Function.Injective σ ∧ (∀ x, f (σ x) = f x) ∧
      ∀ x, σ x = x → ∀ y, f y = f x → y = x := by
  classical
  have rot (b : β) : ∃ g : {x // f x = b} → {x // f x = b},
      Function.Injective g ∧ ∀ x, g x = x → ∀ y, y = x := by
    let X := {x // f x = b}
    let := Fintype.ofFinite X
    by_cases hs : 1 < Fintype.card X
    · let : NeZero (Fintype.card X) := ⟨by omega⟩
      let e : X ≃ ZMod (Fintype.card X) := Fintype.equivOfCardEq (ZMod.card _).symm
      refine ⟨fun x => e.symm (e x + 1),fun _ _ h =>
        e.injective (add_right_cancel (e.symm.injective h)),?_⟩
      intro x hx y
      have he := congrArg e hx
      simp only [Equiv.apply_symm_apply, add_eq_left] at he
      have hd := (ZMod.natCast_eq_zero_iff 1 (Fintype.card X)).mp (by simpa using he)
      exact False.elim (hs.not_ge (Nat.le_of_dvd Nat.one_pos hd))
    · have : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (le_of_not_gt hs)
      exact ⟨id,Function.injective_id,fun _ _ _ => Subsingleton.elim _ _⟩
  choose g hi hu using rot
  let σ (x : α) := (g (f x) ⟨x,rfl⟩).val
  have he (x) : f (σ x) = f x := (g (f x) ⟨x,rfl⟩).property
  have aux (b : β) (x : α) (hx : f x = b) : σ x = (g b ⟨x,hx⟩).val := by subst b; rfl
  refine ⟨σ, ?_,he,?_⟩
  · intro x y eq
    have h : f y = f x := by rw [← he y, ← he x, eq]
    rw [aux (f x) y h] at eq
    exact congrArg Subtype.val (hi (f x) (Subtype.ext eq : g (f x) ⟨x,rfl⟩ = g (f x) ⟨y,h⟩))
  · intro x hx y hy
    exact congrArg Subtype.val (hu (f x) ⟨x,rfl⟩ (Subtype.ext hx) ⟨y,hy⟩)

variable {ι G : Type*} [AddCommGroup G]

def total (x : ι → G) (u : Multiset ι) := (u.map x).sum

/-- err r is the budget before processing length r. Subtraction doubles
the error, which fits in the budget at length r-1. -/
def Raw (x : ι → G) (err : ℕ → Set G) (I : Finset ι) (u : Multiset ι) : Prop :=
  u.card = I.card ∧ u ≠ I.val ∧ total x I.val - total x u ∈ err I.card

def Minimal (x : ι → G) (err : ℕ → Set G) (I : Finset ι) : Prop :=
  (∃ u, Raw x err I u) ∧ ∀ J : Finset ι, J ⊂ I → ∀ v, ¬ Raw x err J v

lemma no_overlap (x : ι → G) (err : ℕ → Set G)
    {I : Finset ι} (hm : Minimal x err I) (u : Multiset ι)
    (hc : u.card = I.card) (hne : u ≠ I.val)
    (he : total x I.val - total x u ∈ err (I.card - 1)) :
    ∀ a ∈ I, a ∉ u := by
  classical
  intro a ha hu
  apply hm.2 (I.erase a) (erase_ssubset ha) (u.erase a)
  have cancel (s : Multiset ι) (h : a ∈ s) : total x s = x a + total x (s.erase a) := by
    conv_lhs => rw [← Multiset.cons_erase h]
    simp [total]
  rw [cancel I.val ha, cancel u hu, add_sub_add_left_eq_sub] at he
  refine ⟨by rw [Multiset.card_erase_of_mem hu,hc,card_erase_of_mem ha]; rfl,?_,?_⟩
  · rw [erase_val]
    intro eq
    apply hne
    exact (Multiset.cons_erase hu).symm.trans
      ((congrArg (Multiset.cons a) eq).trans (Multiset.cons_erase ha))
  · rwa [erase_val,card_erase_of_mem ha]

/-- Coverage plus controlled multiplicity. Each h-set contains an
inclusion-minimal input. An overlap after cycling would contradict
minimality, so these inputs can all be processed simultaneously. -/
theorem make_partial (h : ℕ) (x : ι → G) (err : ℕ → Set G)
    (zero : ∀ r, (0 : G) ∈ err r)
    (dbl : ∀ r, 1 ≤ r → r ≤ h → ∀ a ∈ err r, ∀ b ∈ err r, a - b ∈ err (r - 1))
    (M : Finset ι)
    :
    ∃ (T : Finset (Finset ι)) (out : T → Multiset ι),
      (∀ I ⊆ M, I.card = h → (∃ u, Raw x err I u) → ∃ J ∈ T, J ⊆ I) ∧
      (∀ i : T, i.val ⊆ M ∧ 1 ≤ i.val.card ∧ i.val.card ≤ h ∧
        (out i).card = i.val.card ∧ (∀ a ∈ i.val, a ∉ out i) ∧
        total x i.val.val - total x (out i) ∈ err (i.val.card - 1)) ∧
      (∀ i j k, out i = out j → out i = out k → i = j ∨ i = k ∨ j = k) := by
  classical
  let T := M.powerset.filter fun I => I.card ≤ h ∧ Minimal x err I
  have specs (i : T) := mem_filter.mp i.property
  choose u hu using fun i : T => (specs i).2.2.1
  obtain ⟨σ,hi,hs,hf⟩ := successor u
  let out (i : T) := if σ i = i then u i else (σ i).val.val
  refine ⟨T,out,?_,?_,?_⟩
  · intro I hI hc raw
    let candidates := I.powerset.filter fun J => ∃ v, Raw x err J v
    have hm : I ∈ candidates := mem_filter.mpr ⟨mem_powerset.mpr (by rfl),raw⟩
    obtain ⟨J,hJ,hmin⟩ := candidates.exists_min_image Finset.card ⟨I,hm⟩
    obtain ⟨hj,hv⟩ := mem_filter.mp hJ
    have sub := mem_powerset.mp hj
    refine ⟨J,mem_filter.mpr ⟨mem_powerset.mpr (sub.trans hI),
      (card_le_card sub).trans_eq hc,hv,?_⟩,sub⟩
    intro K hK v hv
    exact (card_lt_card hK).not_ge (hmin K
      (mem_filter.mpr ⟨mem_powerset.mpr (hK.1.trans sub),v,hv⟩))
  · intro i
    have pos : 1 ≤ i.val.card := by
      by_contra! hn
      have he : i.val = ∅ := card_eq_zero.mp (by omega)
      have hz : (u i).card = 0 := by rw [(hu i).1,he]; simp
      exact (hu i).2.1 (by rw [Multiset.card_eq_zero.mp hz,he]; rfl)
    have row : (out i).card = i.val.card ∧ out i ≠ i.val.val ∧
        total x i.val.val - total x (out i) ∈ err (i.val.card - 1) := by
      unfold out
      split
      · refine ⟨(hu i).1,(hu i).2.1,?_⟩
        simpa using dbl _ pos (specs i).2.1 _ (hu i).2.2 _ (zero _)
      · rename_i ne
        have hc : (σ i).val.card = i.val.card := by rw [← (hu _).1,hs,(hu i).1]
        refine ⟨hc,fun e => ne (Subtype.ext (val_inj.mp e)),?_⟩
        have he := (hu (σ i)).2.2
        rw [hc,hs] at he
        simpa using dbl _ pos (specs i).2.1 _ (hu i).2.2 _ he
    exact ⟨mem_powerset.mp (specs i).1,pos,(specs i).2.1,row.1,
      no_overlap x err (specs i).2.2 _ row.1 row.2.1 row.2.2,row.2.2⟩
  · have unique (i j : T) (e : out i = out j) (same : σ i = i ↔ σ j = j) : i = j := by
      by_cases hi' : σ i = i
      · exact hf j (same.mp hi') i (by simpa [out,hi',same.mp hi'] using e)
      · have hj' := mt same.mpr hi'
        simp only [out, ite_eq_right hi', ite_eq_right hj'] at e
        exact hi (Subtype.ext (val_inj.mp e))
    intro i j k hij hik
    have a := unique i j hij
    have b := unique i k hik
    have c := unique j k (hij.symm.trans hik)
    tauto

theorem make_table (h : ℕ) (x : ι → G) (err : ℕ → Set G)
    (zero : ∀ r, (0 : G) ∈ err r)
    (dbl : ∀ r, 1 ≤ r → r ≤ h → ∀ a ∈ err r, ∀ b ∈ err r, a - b ∈ err (r - 1))
    (M : Finset ι)
    (start : ∀ I ⊆ M, I.card = h → ∃ u, Raw x err I u) :
    ∃ (T : Finset (Finset ι)) (out : T → Multiset ι),
      (∀ I ⊆ M, I.card = h → ∃ J ∈ T, J ⊆ I) ∧
      (∀ i : T, i.val ⊆ M ∧ 1 ≤ i.val.card ∧ i.val.card ≤ h ∧
        (out i).card = i.val.card ∧ (∀ a ∈ i.val, a ∉ out i) ∧
        total x i.val.val - total x (out i) ∈ err (i.val.card - 1)) ∧
      (∀ i j k, out i = out j → out i = out k → i = j ∨ i = k ∨ j = k) := by
  obtain ⟨T,o,cov,rows,mult⟩ := make_partial h x err zero dbl M
  exact ⟨T,o,fun I hI hc => cov I hI hc (start I hI hc),rows,mult⟩

end HFold.Table
