import HFold.Projection
import HFold.Box

open Finset
open scoped Pointwise
namespace HFold
noncomputable section

variable {W ι G : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] [DecidableEq G] {k r C : ℕ}

/-- A positive-density family of initial relations. No bound on output multiplicities. -/
def Rich (x : ι → G) (M : Finset ι) (E : Finset G) (k r C : ℕ) : Prop :=
  ∃ D : Finset (Finset ι), (k^2)^r ≤ C * D.card ∧ ∀ I ∈ D,
    I ⊆ M ∧ I.card = r ∧ ∃ v : Multiset ι, v.card = r ∧ v ≠ I.val ∧
      Table.total x I.val - Table.total x v ∈ E

def symmSet (U : Finset G) := insert 0 (U ∪ U.image Neg.neg)

lemma symm_mem {U : Finset G} {x : G} (hx : x ∈ U) : x ∈ symmSet U :=
  mem_insert_of_mem (mem_union_left _ hx)

lemma symm_zero (U : Finset G) : 0 ∈ symmSet U := mem_insert_self ..

lemma symm_neg (U : Finset G) : ∀ g ∈ symmSet U, -g ∈ symmSet U := by
  intro g hg
  rcases mem_insert.mp hg with rfl|h
  · simp [symmSet]
  rcases mem_union.mp h with h|h
  · exact mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h))
  obtain ⟨a,ha,rfl⟩ := mem_image.mp h
  simpa using symm_mem ha

lemma symm_card (U : Finset G) : (symmSet U).card ≤ 2*U.card+1 := by
  apply (card_insert_le ..).trans
  have := card_union_le U (U.image Neg.neg)
  have := card_image_le (s := U) (f := Neg.neg)
  omega

lemma peel (x : ι → G) (M : Finset ι) (E : Finset G)
    (I Y A B : W → Multiset ι)
    (inj : Function.Injective I) (nd : ∀ w, (I w).Nodup) (sub : ∀ w, ∀ i ∈ I w, i ∈ M)
    (away : ∀ w, ∀ i ∈ I w, i ∉ Y w)
    (hi : ∀ w, (I w).card = r) (hy : ∀ w, (Y w).card = r)
    (he : ∀ w, Table.total x (I w) - Table.total x (Y w) ∈ E)
    {d : ℕ} (hd : d < r) (ha : ∀ w, (A w).card = d) (hb : ∀ w, (B w).card = d)
    (la : ∀ w, A w ≤ I w) (lb : ∀ w, B w ≤ Y w)
    (R : Finset W) (a : Multiset ι) (fixA : ∀ w ∈ R, A w = a)
    (small : (R.image B).card ≤ k) (mass : (k^2)^(r-d) ≤ C * R.card) :
    ∃ U : Finset G, U.card ≤ k ∧ Rich x M (E + symmSet U) k (r-d) C := by
  classical
  let U := (R.image B).image fun b => Table.total x b - Table.total x a
  let f (w) : Finset ι := ⟨I w - A w,Multiset.nodup_of_le (Multiset.sub_le_self _ _) (nd w)⟩
  have ei (w) : (f w).val + A w = I w := tsub_add_cancel_of_le (la w)
  have ey (w) : Y w - B w + B w = Y w := tsub_add_cancel_of_le (lb w)
  have hf : Set.InjOn f (R : Set W) := by
    intro w hw v hv e
    apply inj
    exact (ei w).symm.trans ((congrArg₂ (· + ·) (congrArg Finset.val e)
      ((fixA w hw).trans (fixA v hv).symm)).trans (ei v))
  refine ⟨U,card_image_le.trans small,R.image f,by rwa [card_image_of_injOn hf],?_⟩
  intro J hj
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
  have hmem (i) (hi : i ∈ f w) : i ∈ I w :=
    Multiset.mem_of_le (Multiset.sub_le_self _ _) hi
  have hcard : (f w).card = r-d := by
    have h := congrArg Multiset.card (ei w)
    rw [Multiset.card_add,card_val,ha,hi] at h
    omega
  refine ⟨fun i h => sub w i (hmem i h),hcard,Y w - B w,?_,?_,?_⟩
  · have h := congrArg Multiset.card (ey w)
    rw [Multiset.card_add,hb,hy] at h
    omega
  · intro e
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (f w).card by omega)
    exact away w i (hmem i hi) (Multiset.mem_of_le (Multiset.sub_le_self _ _)
      (show i ∈ Y w - B w by rw [e]; exact hi))
  · have h := he w
    rw [← ei w,← ey w] at h
    have u : Table.total x (B w) - Table.total x a ∈ U :=
      mem_image_of_mem _ (mem_image_of_mem B hw)
    convert add_mem_add h (symm_mem u) using 1
    rw [fixA w hw]
    simp only [Table.total,Multiset.map_add,Multiset.sum_add]
    abel

end
end HFold
