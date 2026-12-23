import ThreeReps.StaircaseCore

/-! Count unordered representations with no repeated summands. -/
open Finset
open scoped Pointwise
namespace Green27.Coincidence

/-- Pick the companions of the first position, then remove its block. -/
def blocks (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => (d*(h+1)-1).choose (d-1) * blocks d h

lemma blocks_pos {d : ℕ} (hd : 0 < d) (h : ℕ) : 0 < blocks d h := by
  induction h with
  | zero => exact Nat.one_pos
  | succ h ih =>
    rw [blocks, Nat.mul_succ]
    exact Nat.mul_pos (Nat.choose_pos (by omega)) ih

variable {G ι : Type} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {A B : Finset G} {t : G} {h d : ℕ}

/-- Every member is an unordered h-subset of the letters. -/
def strict (A : Finset G) (h : ℕ) (t : G) : Finset (Finset G) :=
  (A.powersetCard h).filter fun s => ∑ x ∈ s, x = t

lemma mem_strict {s : Finset G} :
    s ∈ strict A h t ↔ (s ⊆ A ∧ s.card = h) ∧ (∑ x ∈ s, x) = t := by
  simp only [strict, mem_filter, mem_powersetCard]

lemma strict_mono (hab : A ⊆ B) : strict A h t ⊆ strict B h t := by
  intro s hs
  obtain ⟨⟨ha,hc⟩,he⟩ := mem_strict.mp hs
  exact mem_strict.mpr ⟨⟨ha.trans hab,hc⟩,he⟩

def values (f : ι → G) (S : Finset ι) (d : ℕ) : Finset G :=
  (S.powersetCard d).image fun I => ∑ i ∈ I, f i

omit [DecidableEq ι] in
lemma mem_values {f : ι → G} {S : Finset ι} {x : G} :
    x ∈ values f S d ↔ ∃ I, (I ⊆ S ∧ I.card = d) ∧ ∑ i ∈ I, f i = x := by
  simp only [values, mem_image, mem_powersetCard]

omit [DecidableEq ι] in
lemma values_mono {S T : Finset ι} (f : ι → G) (sub : S ⊆ T) :
    values f S d ⊆ values f T d := by
  intro x hx
  obtain ⟨I,⟨hi,hc⟩,rfl⟩ := mem_values.mp hx
  exact mem_values.mpr ⟨I,⟨hi.trans sub,hc⟩,rfl⟩

/-- No two blocks of positions of size d have the same value. -/
def Separated (f : ι → G) (S : Finset ι) (d : ℕ) : Prop :=
  Set.InjOn (fun I => ∑ i ∈ I, f i) (S.powersetCard d : Set (Finset ι))

/-- In the separated case a representation remembers the block containing the
distinguished position. This is why the recursion counts unordered outputs. -/
theorem separated_count (f : ι → G) (hd : 0 < d) (S : Finset ι)
    (size : S.card = d*h) (sep : Separated f S d) :
    blocks d h ≤ (strict (values f S d) h (∑ i ∈ S, f i)).card := by
  induction h generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by simpa using size)
    exact card_pos.mpr ⟨∅, mem_strict.mpr (by simp [he])⟩
  | succ h ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < S.card by rw [size]; positivity)
    let P := (S.erase a).powersetCard (d-1)
    let I (J : Finset ι) := insert a J
    let T (J : Finset ι) := S \ I J
    let b (J : Finset ι) := ∑ i ∈ I J, f i
    let R (J : Finset ι) := strict (values f (T J) d) h (∑ i ∈ T J, f i)
    let F (J : Finset ι) := (R J).image (insert (b J))
    have avoid {J} (hj : J ∈ P) : a ∉ J := fun h => notMem_erase _ _
      ((mem_powersetCard.mp hj).1 h)
    have valid {J} (hj : J ∈ P) : I J ⊆ S ∧ (I J).card = d := by
      obtain ⟨sub,hc⟩ := mem_powersetCard.mp hj
      refine ⟨insert_subset ha (sub.trans (erase_subset _ _)),?_⟩
      rw [show I J = insert a J from rfl,card_insert_of_notMem (avoid hj),hc]
      omega
    have sm (J) : T J ⊆ S := sdiff_subset
    have miss {J L} (hj : J ∈ P) : b J ∉ values f (T L) d := by
      intro hm
      obtain ⟨K,⟨sub,hc⟩,he⟩ := mem_values.mp hm
      have eq : K = I J := sep (mem_powersetCard.mpr ⟨sub.trans (sm L),hc⟩)
        (mem_powersetCard.mpr (valid hj)) he
      exact (mem_sdiff.mp (sub (eq.symm ▸ (mem_insert_self a J : a ∈ I J)))).2
        (mem_insert_self a L)
    have lower (J) (hj : J ∈ P) : blocks d h ≤ (F J).card := by
      have st : (T J).card = d*h := by
        unfold T
        rw [card_sdiff_of_subset (valid hj).1, size, (valid hj).2, Nat.mul_succ]
        omega
      have se : Separated f (T J) d := by
        intro U hu V hv
        have sub {W} (hw : W ∈ (T J).powersetCard d) : W ∈ S.powersetCard d :=
          mem_powersetCard.mpr ⟨(mem_powersetCard.mp hw).1.trans (sm _),(mem_powersetCard.mp hw).2⟩
        exact sep (sub hu) (sub hv)
      apply (ih (T J) st se).trans
      unfold F R
      apply le_of_eq
      symm
      apply card_image_iff.mpr
      intro U hu V hv he
      have del {W} (hw : W ∈ R J) : (insert (b J) W).erase (b J) = W :=
        erase_insert (fun hn => miss hj ((mem_strict.mp hw).1.1 hn))
      exact (del hu).symm.trans ((congrArg (fun w : Finset G => w.erase (b J)) he).trans (del hv))
    have dis : (P : Set (Finset ι)).PairwiseDisjoint F := by
      intro J hj L hl ne
      refine disjoint_left.mpr ?_
      intro w hw hw'
      obtain ⟨U,_,rfl⟩ := mem_image.mp hw
      obtain ⟨V,hv,e⟩ := mem_image.mp hw'
      have mem : b J ∈ insert (b L) V := e.symm ▸ mem_insert_self _ _
      rcases mem_insert.mp mem with eq | hin
      · have same : I J = I L := sep (mem_powersetCard.mpr (valid hj))
          (mem_powersetCard.mpr (valid hl)) eq
        apply ne
        simpa only [I,erase_insert (avoid hj),erase_insert (avoid hl)] using
          congrArg (fun w : Finset ι => w.erase a) same
      exact miss hj ((mem_strict.mp hv).1.1 hin)
    have sub : P.biUnion F ⊆ strict (values f S d) (h+1) (∑ i ∈ S, f i) := by
      intro w hw
      obtain ⟨J,hj,u⟩ := mem_biUnion.mp hw
      obtain ⟨U,hu,rfl⟩ := mem_image.mp u
      obtain ⟨⟨su,cu⟩,eu⟩ := mem_strict.mp hu
      have fresh : b J ∉ U := fun hn => miss hj (su hn)
      refine mem_strict.mpr ⟨⟨insert_subset (mem_values.mpr ⟨I J,valid hj,rfl⟩)
        (su.trans (values_mono f (sm J))),by rw [card_insert_of_notMem fresh,cu]⟩,?_⟩
      rw [sum_insert fresh,eu,add_comm]
      exact sum_sdiff (valid hj).1
    apply le_trans _ (card_le_card sub)
    rw [card_biUnion dis,blocks]
    have cp : P.card = (d*(h+1)-1).choose (d-1) := by
      unfold P; rw [card_powersetCard,card_erase_of_mem ha,size]
    simpa only [sum_const, smul_eq_mul,cp] using sum_le_sum lower

end Green27.Coincidence
