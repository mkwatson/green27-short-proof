module

public import SpotProgram.PairWeights.Incidence
public import SpotProgram.PairWeights.SumCounts
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import SpotProgram.PairWeights.Exit
public import SpotProgram.PairWeights.Clusters

@[expose] public section

/-!
# Separated representatives and a rectangle with two radii

Cover the set by translates of one error set. A much more separated
subcollection supplies inputs. Around the first input take a ball which is
closed under twice the error. Around the partner take just its error ball.
No output of an escaping pair can have the partner as its representative.
-/

namespace Green27.PairWeights.Net
open Finset Real Tableaux
open scoped Pointwise Classical
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A E S : Finset G}
  {x y u v : G} {l m n k : ℕ}

def ball (A E : Finset G) (x : G) (r : ℕ) :=
  A.filter fun a => a - x ∈ r • E

theorem center (hE : 0 ∈ E) (hx : x ∈ A) (r : ℕ) : x ∈ ball A E x r :=
  mem_filter.mpr ⟨hx,by simpa using zero_mem_nsmul (n:=r) hE⟩

theorem enlarge (hE : 0 ∈ E) (hle : l ≤ m) : ball A E x l ⊆ ball A E x m :=
  fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,nsmul_subset_nsmul (Subset.refl E) hE hle
      (mem_filter.mp h).2⟩

theorem add_error (hu : u ∈ l • E) (hv : v ∈ m • E) : u+v ∈ (l+m) • E := by
  rw [add_nsmul]
  exact add_mem_add hu hv

theorem sub_error (hn : -E = E) (hu : u ∈ l • E) (hv : v ∈ m • E) :
    u-v ∈ (l+m) • E := by
  have he := neg_mem_neg hv
  rw [← neg_nsmul,hn] at he
  rw [sub_eq_add_neg]
  exact add_error hu he

theorem closed (hE : 0 ∈ E) (hx : x ∈ A) :
    ∃ r ≤ 2*A.card, ball A E x (r+2) ⊆ ball A E x r := by
  by_contra! hn
  have hf (i : ℕ) (hi : i ≤ A.card) : i+1 ≤ (ball A E x (2*i)).card := by
    induction i with
    | zero => exact card_pos.mpr ⟨_,center hE hx _⟩
    | succ i ih =>
      rw [Nat.mul_succ]
      have hh : ball A E x (2*i) ⊂ ball A E x (2*i+2) :=
        ⟨enlarge hE (by omega),hn _ (by omega)⟩
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (card_lt_card hh))
  have := (hf _ le_rfl).trans (card_le_card (filter_subset _ _))
  omega

def reach (n : ℕ) := 2*n + 3
def sep (n : ℕ) := reach n + reach n

theorem escape (hn : -E = E)
    (hr : ball A E x (l+2) ⊆ ball A E x l) {a b c d : G}
    (ha : a ∈ ball A E x l) (hb : b ∈ ball A E y 1) (hc : c ∈ A) (hd : d ∈ A)
    (he : a+b = c+d) (ho : ¬ (c ∈ ball A E x l ∧ d ∈ ball A E y 1)) :
    d-y ∉ E := by
  intro h
  have hy : d-y ∈ 1 • E := by simpa using h
  refine ho ⟨hr (mem_filter.mpr ⟨hc,?_⟩),mem_filter.mpr ⟨hd,hy⟩⟩
  have h' := add_error (mem_filter.mp ha).2 (sub_error hn (mem_filter.mp hb).2 hy)
  convert h' using 1
  rw [show c = a+b-d by rw [he,add_sub_cancel_right]]
  abel

theorem row (hE : 0 ∈ E) (hn : -E = E)
    (hs : ∀ a ∈ A, ∃ b ∈ S, a-b ∈ E)
    {r : ℕ} (hr : r ≤ 2*A.card)
    (hclosed : ball A E x (r+2) ⊆ ball A E x r)
    (ha : HasExit A (ball A E x r) (ball A E y 1)) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ y ∧ v ≠ y ∧ x+y-(u+v) ∈ reach A.card • E := by
  obtain ⟨a,ha',b,hb,c,hc,d,hd,he,h⟩ := ha
  obtain ⟨u,hu,hu'⟩ := hs _ hc
  obtain ⟨v,hv,hv'⟩ := hs _ hd
  refine ⟨u,hu,v,hv,?_,?_,?_⟩
  · rintro rfl
    exact escape hn hclosed ha' hb hd hc (he.trans (add_comm c d))
      (fun h' => h (.inr h')) hu'
  · rintro rfl
    exact escape hn hclosed ha' hb hc hd he (fun h' => h (.inl h')) hv'
  have hh := sub_error hn (add_error (show c-u ∈ 1 • E by simpa using hu')
    (show d-v ∈ 1 • E by simpa using hv')) (add_error (mem_filter.mp ha').2 (mem_filter.mp hb).2)
  apply nsmul_subset_nsmul (Subset.refl E) hE
    (show 1+1+(r+1) ≤ reach A.card by unfold reach; omega)
  convert hh using 1
  rw [show d = a+b-c by rw [he,add_sub_cancel_left]]
  abel


variable {I J : Finset S}

def Apart (J : Finset S) (E : Finset G) (n : ℕ) : Prop :=
  ∀ i ∈ J, ∀ j ∈ J, i.val-j.val ∈ sep n • E → i=j

theorem pack (S E : Finset G) (h0 : 0 ∈ E) (hn : -E = E) (n : ℕ) :
    ∃ J : Finset S, Apart J E n ∧ ∀ i : S, ∃ j ∈ J, i.val-j.val ∈ sep n • E := by
  simpa only [Apart] using separated_net S (sep n • E) (zero_mem_nsmul h0)
    (by rw [← neg_nsmul,hn])

def inputs (A E : Finset G) (J : Finset S) (k : ℕ) :=
  J.filter fun i => (ball A E i.val (reach A.card)).card < k

theorem few_roots {c : ℕ} (hn : -E = E) (hd : Apart J E A.card) (hk : 0 < k) (hc : A.card ≤ c*k) :
    (J \ inputs A E J k).card ≤ c := by
  let f (i : S) := ball A E i.val (reach A.card)
  let R := J \ inputs A E J k
  have hD : (R : Set S).PairwiseDisjoint f := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro z hzi hzj
    apply hij (hd i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).1 ?_)
    rw [show i.val-j.val = (z-j.val)-(z-i.val) by abel]
    exact sub_error hn (mem_filter.mp hzj).2 (mem_filter.mp hzi).2
  have hsub : R.biUnion f ⊆ A := biUnion_subset.mpr fun _ _ => filter_subset _ _
  apply Nat.le_of_mul_le_mul_right _ hk
  calc
    _ = ∑ _ ∈ R, k := by simp [R]
    _ ≤ ∑ i ∈ R, (f i).card := sum_le_sum fun i hi =>
      le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    _ ≤ c*k := by rw [← card_biUnion hD]; exact (card_le_card hsub).trans hc

/-- Strong separation makes the outputs in each row injective as unordered pairs. -/
theorem make {c : ℕ} (hE : 0 ∈ E) (hn : -E = E) (ha : FewClosed A k c)
    (hs : ∀ a ∈ A, ∃ b ∈ S, a-b ∈ E) (hS : S ⊆ A)
    (hd : Apart J E A.card) (eq : I = inputs A E J k) :
    ∃ T : Table S, TableBounds I Subtype.val T (reach A.card • E) ∧
      ∀ i ∈ I, ∃ Z : Finset S, 256*Z.card ≤ c ∧
        ∀ j ∈ I.erase i, j ∉ Z → T i j true ≠ j ∧ T i j false ≠ j := by
  have hI (i : S) (hi : i ∈ I) : i ∈ J ∧ (ball A E i.val (reach A.card)).card < k := by
    rw [eq,inputs] at hi
    exact mem_filter.mp hi
  let Q (j : S) := ball A E j.val 1
  have hQ : (I : Set S).PairwiseDisjoint Q := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro z hzi hzj
    apply hij (hd i (hI i hi).1 j (hI j hj).1 ?_)
    rw [show i.val-j.val = (z-j.val)-(z-i.val) by abel]
    apply nsmul_subset_nsmul (Subset.refl E) hE (show 1+1 ≤ sep A.card by unfold sep reach; omega)
    exact sub_error hn (mem_filter.mp hzj).2 (mem_filter.mp hzi).2
  have hsmall (j : S) (hj : j ∈ I) : Q j ⊆ A ∧ (Q j).Nonempty ∧ (Q j).card < k :=
    ⟨filter_subset _ _,⟨_,center hE (hS j.property) 1⟩,
      (card_le_card (enlarge hE (show 1 ≤ reach A.card by unfold reach; omega))).trans_lt
        (hI j hj).2⟩
  have rows (i : S) (hi : i ∈ I) :
      ∃ Z : Finset S, 256*Z.card ≤ c ∧ ∀ j ∈ I, j ∉ Z →
        ∃ u v : S, u ≠ j ∧ v ≠ j ∧ i.val+j.val-(u.val+v.val) ∈ reach A.card • E := by
    obtain ⟨r,hr,hclosed⟩ := closed hE (hS i.property)
    have hl := (card_le_card (enlarge (A:=A) (x:=i.val) hE
      (show r ≤ reach A.card by unfold reach; omega))).trans_lt (hI i hi).2
    obtain ⟨Z,hZ,h⟩ := ha.partners (filter_subset _ _) ⟨_,center hE (hS i.property) r⟩
      hl I Q hQ hsmall
    refine ⟨Z,hZ,fun j hj hn' => ?_⟩
    obtain ⟨a,ha,b,hb,h₁,h₂,he⟩ := row hE hn hs hr hclosed (h j hj hn')
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,fun e => h₁ (congrArg Subtype.val e),
      fun e => h₂ (congrArg Subtype.val e),he⟩
  choose! Z hZ hh using rows
  have h (i j : S) : ∃ u v : S, i ∈ I → j ∈ I.erase i →
      i.val+j.val-(u.val+v.val) ∈ reach A.card • E ∧ (j ∉ Z i → u ≠ j ∧ v ≠ j) := by
    by_cases h' : i ∈ I ∧ j ∈ I.erase i ∧ j ∉ Z i
    · obtain ⟨a,b,h₁,h₂,he⟩ := hh _ h'.1 _ (mem_erase.mp h'.2.1).2 h'.2.2
      exact ⟨a,b,fun _ _ => ⟨he,fun _ => ⟨h₁,h₂⟩⟩⟩
    exact ⟨i,j,fun hi hj => ⟨by rw [sub_self]; exact zero_mem_nsmul hE,
      fun hj' => (h' ⟨hi,hj,hj'⟩).elim⟩⟩
  choose u v h using h
  let T : Table S := fun i j b => if b then u i j else v i j
  refine ⟨T,⟨fun i hi j hj => (h i j hi hj).1,?_⟩,fun i hi =>
    ⟨Z i,hZ i hi,fun j hj => (h i j hi hj).2⟩⟩
  intro i hi j hj l hl he
  have ej : i.val+j.val-output Subtype.val T i j ∈ reach A.card • E := (h i j hi hj).1
  have el : i.val+l.val-output Subtype.val T i l ∈ reach A.card • E := (h i l hi hl).1
  rw [he] at ej
  apply hd _ (hI _ (mem_erase.mp hj).2).1 _ (hI _ (mem_erase.mp hl).2).1
  rw [show j.val-l.val = (i.val+j.val-output Subtype.val T i l) -
      (i.val+l.val-output Subtype.val T i l) by abel]
  exact sub_error hn ej el

end
end Green27.PairWeights.Net
