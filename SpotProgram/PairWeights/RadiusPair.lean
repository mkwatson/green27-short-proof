module

public import SpotProgram.PairWeights.Radius

@[expose] public section

/-! A rectangle exit provides a mark that works with either endpoint.
A marked name either approaches the excluded region or another packing point. -/
namespace Green27.PairWeights.Radius
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {d : Base G} {A E T P Q : Finset G} {j : ℕ} {x y z w u v : G}

def links (E P : Finset G) := 4 • E + 2 • signed P

lemma links_sym (he : -E = E) (P : Finset G) : -links E P = links E P := by
  rw [links,neg_add,← neg_nsmul,← neg_nsmul,he,Color.symm]

lemma links_zero (he : 0 ∈ E) (P : Finset G) : 0 ∈ links E P := by
  simpa [links] using add_mem_add (zero_mem_nsmul (n:=4) he)
    (zero_mem_nsmul (n:=2) (Color.signed_zero P))

lemma links_basic (h : x ∈ 4 • E) (P : Finset G) : x ∈ links E P :=
  subset_add_left _ (zero_mem_nsmul (Color.signed_zero P)) h

def Hit (d : Base G) (j : ℕ) (E T P : Finset G) (x : G) :=
  Near d j (E + links E P) x ∨ ∃ y ∈ T, y ≠ x ∧ x-y ∈ links E P

lemma signed_mono (h : P ⊆ Q) : signed P ⊆ signed Q :=
  insert_subset_insert _ (union_subset_union h (neg_subset_neg h))

lemma Hit.mono (h : Hit d j E T P x) (hp : P ⊆ Q) : Hit d j E T Q x := by
  have hl : links E P ⊆ links E Q :=
    add_subset_add (Subset.refl _) (nsmul_subset_nsmul_left (signed_mono hp))
  exact h.imp (fun hf => hf.mono (add_subset_add (Subset.refl _) hl))
    fun ⟨y,hy,hn,he⟩ => ⟨y,hy,hn,hl he⟩

lemma hit (hz : Center d j E T z) (hne : z ≠ u)
    (he : u-z ∈ links E P) : Hit d j E T P u := by
  rcases hz.2 with ht|hn
  · exact .inr ⟨z,ht,hne,he⟩
  left
  rw [add_comm]
  exact hn.move he

def Offer (d : Base G) (j : ℕ) (E T : Finset G) (u v : G) :=
  ∃ w ∈ d.W, ∀ P : Finset G, w ∈ P →
    (u ∈ P → Hit d j E T P v) ∧ (v ∈ P → Hit d j E T P u)

lemma marked (hx : x ∈ P) (hy : y ∈ P) : x-y ∈ 2 • signed P := by
  rw [two_nsmul,sub_eq_add_neg]
  exact add_mem_add (Color.mem_signed hx) (Color.symm P ▸ neg_mem_neg (Color.mem_signed hy))

lemma ordinary (h : View d A j E T) (hu : ¬Hit d j E T ∅ u)
    (hv : ¬Hit d j E T ∅ v) (hx : x ∈ ball A E u) (hy : y ∈ ball A E v)
    (hz : z ∈ A) (hw : w ∈ A) (hs : x+y = z+w)
    (hout : ¬((z ∈ ball A E u ∧ w ∈ ball A E v) ∨ (w ∈ ball A E u ∧ z ∈ ball A E v)))
    {a b : G} (ha : Center d j E T a) (he : z-a ∈ E)
    (hb : Center d j E T b) (hf : w-b ∈ E) : Offer d j E T u v := by
  have hl : u+v-(a+b) ∈ 4 • E := by
    rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul]
    convert add_mem_add (add_mem_add he hf)
      (add_mem_add (h.sym ▸ neg_mem_neg (mem_filter.mp hx).2)
        (h.sym ▸ neg_mem_neg (mem_filter.mp hy).2) : -(x-u) + -(y-v) ∈ E+E) using 1
    calc
      _ = u+v-(a+b)-(x+y)+(z+w) := by rw [hs]; abel
      _ = _ := by abel
  have hu' : a ≠ u := by
    rintro rfl
    have hn : b ≠ v := fun h' => hout (.inl
      ⟨mem_filter.mpr ⟨hz,he⟩,mem_filter.mpr ⟨hw,h' ▸ hf⟩⟩)
    rw [add_sub_add_left_eq_sub] at hl
    exact hv (hit hb hn (links_basic hl ∅))
  have hv' : a ≠ v := by
    rintro rfl
    have hn : b ≠ u := fun h' => hout (.inr
      ⟨mem_filter.mpr ⟨hw,h' ▸ hf⟩,mem_filter.mpr ⟨hz,he⟩⟩)
    rw [add_comm u a,add_sub_add_left_eq_sub] at hl
    exact hu (hit hb hn (links_basic hl ∅))
  refine ⟨b,hb.1,fun P hp => ⟨fun hm => hit ha hv' ?_,fun hm => hit ha hu' ?_⟩⟩
  · unfold links
    convert add_mem_add hl (marked hp hm) using 1
    abel
  · unfold links
    convert add_mem_add hl (marked hp hm) using 1
    abel

lemma lower (h : View d A j E T) (hx : x ∈ ball A E u) (hy : y ∈ ball A E v)
    (hs : x+y = z+w) {i : ℕ} (hi : i ≤ j)
    {a b : G} (ha : a ∈ d.F i) (he : z-a ∈ d.Z i)
    (hb : b ∈ d.W) (hf : w-b ∈ E + d.Z i) : Offer d j E T u v := by
  obtain ⟨m,hm,n,hn,heq⟩ := mem_add.mp hf
  have hl : u+v-(a+b) ∈ 4 • E + 2 • d.Z i := by
    rw [show (4:ℕ) = 2+2 by decide,add_nsmul,two_nsmul,two_nsmul]
    have h₁ : -(x-u) ∈ E := h.sym ▸ neg_mem_neg (mem_filter.mp hx).2
    have h₂ : -(y-v) ∈ E := h.sym ▸ neg_mem_neg (mem_filter.mp hy).2
    convert add_mem_add (add_mem_add (add_mem_add hm h.zero) (add_mem_add h₁ h₂))
      (add_mem_add he hn) using 1
    calc
      _ = u+v-(a+b)-(x+y)+(z+w) := by rw [hs]; abel
      _ = _ := by rw [sub_eq_iff_eq_add.mp heq.symm]; abel
  refine ⟨b,hb,fun P hp => ⟨fun hm' => .inl ⟨i,hi,a,ha,?_⟩,fun hm' => .inl ⟨i,hi,a,ha,?_⟩⟩⟩
  all_goals
    refine add_subset_add (subset_add_right _ h.zero) (Subset.refl _) ?_
    rw [links,add_right_comm]
    convert add_mem_add hl (marked hp hm') using 1
    abel

lemma pair (h : View d A j E T) (ha : HasExit A (ball A E u) (ball A E v))
    (hu : ¬Hit d j E T ∅ u) (hv : ¬Hit d j E T ∅ v) :
    Offer d j E T u v := by
  obtain ⟨x,hx,y,hy,z,hz,w,hw,he,hout⟩ := ha
  rcases h.spans z hz with ⟨a,ha',hz'⟩|⟨i,hi,a,ha',hz'⟩ <;>
    rcases h.spans w hw with ⟨b,hb',hw'⟩|⟨l,hl,b,hb',hw'⟩
  · exact ordinary h hu hv hx hy hz hw he hout ha' hz' hb' hw'
  · exact lower h hx hy (he.trans (add_comm _ _)) hl hb' hw' ha'.1
      (subset_add_left _ (d.pad l) hz')
  · exact lower h hx hy he hi ha' hz' hb'.1 (subset_add_left _ (d.pad i) hw')
  · rcases le_total i l with hil|hli
    · exact lower h hx hy he hi ha' hz' (d.names _ hb')
        (subset_add_right _ h.zero (d.anti hil hw'))
    · exact lower h hx hy (he.trans (add_comm _ _)) hl hb' hw' (d.names _ ha')
        (subset_add_right _ h.zero (d.anti hli hz'))

end
end Green27.PairWeights.Radius
