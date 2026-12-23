module

public import SpotProgram.Constant.ColorSelect
public import SpotProgram.Constant.Incidence

@[expose] public section

/-! Moving between a table and its graph of differences. -/
namespace Green27.Constant.Color
open Finset Tableaux
open scoped Pointwise Classical
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {L : Type*}
  [DecidableEq L] [Fintype L] {x : L → G} {A B E P : Finset G} {d m : ℕ}
  {z : G} {R S I : Finset L}

def points (x : L → G) := insert 0 (univ.image x)

omit [DecidableEq L] in
theorem zero_points (x : L → G) : 0 ∈ points x := mem_insert_self _ _

omit [DecidableEq L] in
theorem mem_points (x : L → G) (i : L) : x i ∈ points x :=
  mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))

omit [DecidableEq L] in
theorem points_card (x : L → G) : (points x).card ≤ Fintype.card L + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right (card_image_le.trans_eq card_univ) _)

omit [DecidableEq L] in
theorem points_sub (h0 : 0 ∈ A) (h : ∀ i, x i ∈ A) : points x ⊆ A :=
  insert_subset h0 (image_subset_iff.mpr fun i _ => h i)

theorem signed_zero (A : Finset G) : 0 ∈ signed A := mem_insert_self _ _

theorem symm (A : Finset G) : -signed A = signed A := by
  ext a
  simp [signed,or_comm,or_assoc]

theorem mem_signed {v : G} (h : v ∈ A) : v ∈ signed A :=
  mem_insert_of_mem (mem_union_left _ h)

theorem signed_sub (h : A ⊆ B-B) (hz : 0 ∈ B) : signed A ⊆ B-B := by
  intro y hy
  rcases mem_insert.mp hy with rfl|hy
  · simpa using sub_mem_sub hz hz
  rcases mem_union.mp hy with hy|hy
  · exact h hy
  · obtain ⟨a,ha,rfl⟩ := mem_neg.mp hy
    obtain ⟨b,hb,c,hc,rfl⟩ := mem_sub.mp (h ha)
    simpa using sub_mem_sub hc hb

omit [DecidableEq L] in
theorem images_sub (x : L → G) (R : Finset L) :
    signed (R.image x) ⊆ points x - points x := by
  apply signed_sub _ (zero_points _)
  intro y hy
  obtain ⟨i,_,rfl⟩ := mem_image.mp hy
  simpa using sub_mem_sub (mem_points x i) (zero_points x)

theorem signed_card (A : Finset G) : ((signed A).erase 0).card ≤ 2*A.card := by
  have h : (signed A).erase 0 ⊆ A ∪ -A := erase_insert_subset _ _
  apply (card_le_card h).trans
  have hh := card_union_le A (-A)
  rwa [card_neg,← two_mul] at hh

omit [DecidableEq G] in
theorem Supply.loops (hd : d ≤ B.card) (hz : z ∈ P) : Supply B P d z := by
  intro S hs
  apply hd.trans
  apply card_le_card
  intro a ha
  exact (hs a ha a ha (.inl (by simpa using hz))).elim id id

theorem Supply.neg (hs : -P = P) (h : Supply B P d z) : Supply B P d (-z) := by
  intro S ht
  apply h S
  intro a ha b hb he
  apply ht a ha b hb
  rcases he with he|he
  · right
    rw [show -z-(b-a) = -(z-(a-b)) by abel,← hs]
    exact neg_mem_neg he
  · left
    rw [show -z-(a-b) = -(z-(b-a)) by abel,← hs]
    exact neg_mem_neg he

/-- A marked color can either run along an edge with one auxiliary
letter, or be written down once using five letters, without a trail. -/
def Covered (B P R : Finset G) (d : ℕ) (z : G) : Prop :=
  Supply B (P+R) d z ∨ z ∈ P+5 • R

theorem Covered.mono {U V : Finset G} (h : Covered B P U d z) (hu : U ⊆ V) :
    Covered B P V d z :=
  h.imp (fun hs => hs.mono (add_subset_add (Subset.refl _) hu))
    (add_subset_add (Subset.refl _) (nsmul_subset_nsmul_left hu) ·)

theorem Covered.neg {U : Finset G} (h : Covered B P U d z) (hp : -P = P) (hu : -U = U) :
    Covered B P U d (-z) := by
  rcases h with hs|he
  · exact .inl (hs.neg (by rw [neg_add,hp,hu]))
  · right
    simpa only [neg_add,hp,← neg_nsmul,hu] using neg_mem_neg he

theorem Covered.supply {U : Finset G} (h : Covered B P U d z) (hu : 0 ∈ U)
    (hd : d ≤ B.card) : Supply B (P+5 • U) d z := by
  rcases h with hs|he
  · apply hs.mono
    apply add_subset_add (Subset.refl _)
    simpa only [one_nsmul] using
      nsmul_subset_nsmul (Subset.refl U) hu (by decide : (1:ℕ) ≤ 5)
  exact Supply.loops hd he

/-- Remember the generators, so the signs cost one bit per generator. -/
def Generated (R : Finset G) (m : ℕ) : Prop :=
  ∃ V : Finset G, R = signed V ∧ 2*V.card ≤ m

lemma Generated.card {U : Finset G} (h : Generated U m) : (U.erase 0).card ≤ m := by
  obtain ⟨V,rfl,hV⟩ := h
  exact (signed_card _).trans hV

lemma generated_zero (m : ℕ) : Generated ({0}:Finset G) m :=
  ⟨∅,by simp [signed],by simp⟩

lemma Generated.union {U V : Finset G} {n : ℕ} (h : Generated U m)
    (h' : Generated V n) : Generated (U ∪ V) (m+n) := by
  obtain ⟨U,rfl,hU⟩ := h
  obtain ⟨V,rfl,hV⟩ := h'
  exact ⟨U ∪ V,by ext; simp [signed]; tauto,by have := card_union_le U V; omega⟩

def Covers (B X P : Finset G) (d m : ℕ) : Prop :=
  ∀ (ι : Type u) [DecidableEq ι] (I : Finset ι) (x : ι → G), (∀ i ∈ I, x i ∈ X) →
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ Generated R m ∧
      I.card ≤ 2*(I.filter (fun i => Covered B P R d (x i))).card

theorem Covers.offers {X : Finset G} (h : Covers B X P d m) (hd : d ≤ B.card) :
    Offers B X P d m := by
  intro ι _ I f hf
  obtain ⟨U,hU,hn,hc,hh⟩ := h ι I f hf
  refine ⟨U,hU,hn,hc.card,hh.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.supply hU hd⟩

def Selectable (x : L → G) (R : Finset L) (E : Finset G) (d m : ℕ) : Prop :=
  ∀ (ι : Type u) [DecidableEq ι] (I : Finset ι) (i : ι → L), (∀ a ∈ I, i a ∈ R) →
    ∃ S : Finset L, S.card ≤ m ∧ ∃ J ⊆ I, I.card ≤ 2*J.card ∧
      ∀ a ∈ J, Covered (points x) E (signed (S.image x)) d (x (i a))

omit [DecidableEq L] in
theorem Selectable.offers (h : Selectable x R E d m) (he : -E = E) (hz : 0 ∈ E)
    : Covers (points x) (signed (R.image x)) E d (2*m) := by
  by_cases hn : R.Nonempty
  case neg =>
    intro ι _ I y hI
    refine ⟨{0},by simp,by simp,generated_zero _,?_⟩
    have ha (a) (hh : a ∈ I) : Covered (points x) E {0} d (y a) := by
      have hi := hI a hh
      simp [not_nonempty_iff_eq_empty.mp hn,signed] at hi
      rw [hi]
      exact .inr (by simpa using add_mem_add hz (zero_mem_nsmul (n:=5)
        (show (0:G) ∈ ({0}:Finset G) by simp)))
    rw [filter_true_of_mem ha]
    omega
  intro ι _ I y hy
  obtain ⟨j,hj⟩ := hn
  have hf (a : ι) : ∃ i ∈ R, a ∈ I → y a = 0 ∨ y a = x i ∨ y a = -x i := by
    by_cases ha : a ∈ I
    · rcases mem_insert.mp (hy _ ha) with h0|hm
      · exact ⟨j,hj,fun _ => .inl h0⟩
      rcases mem_union.mp hm with h'|h'
      · obtain ⟨i,hi,he⟩ := mem_image.mp h'
        exact ⟨i,hi,fun _ => .inr (.inl he.symm)⟩
      · obtain ⟨u,hu,he⟩ := mem_neg.mp h'
        obtain ⟨i,hi,heu⟩ := mem_image.mp hu
        exact ⟨i,hi,fun _ => .inr (.inr (by rw [heu,he]))⟩
    · exact ⟨j,hj,fun h' => (ha h').elim⟩
  choose i hi hi' using hf
  obtain ⟨S,hS,J,hJ,hc,hr⟩ := h _ I i (fun a _ => hi a)
  refine ⟨signed (S.image x),signed_zero _,symm _,⟨_,rfl,
    Nat.mul_le_mul_left _ (card_image_le.trans hS)⟩,hc.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro a ha
  refine mem_filter.mpr ⟨hJ ha,?_⟩
  rcases hi' a (hJ ha) with e|e|e <;> rw [e]
  · exact .inr (by simpa using add_mem_add hz (zero_mem_nsmul (n:=5)
      (signed_zero (S.image x))))
  · exact hr a ha
  · exact (hr a ha).neg he (symm _)

/-- A different second output gives a different partner. Each selected
vertex can therefore cover at most two of these edges. -/
theorem Row.supply (r : Row L) (inj : Function.Injective x)
    (h : ∀ y ∈ r.Y, z + x y - (x (r.u y) + x (r.v y)) ∈ E)
    (hs : 2*d ≤ (r.reached S).card) :
    Supply (points x) (E + signed (S.image x)) d z := by
  intro T ht
  let V := r.reached S
  have hright : (V.filter fun v => x v ∈ T).card ≤ T.card :=
    card_le_card_of_injOn x (fun _ h => (mem_filter.mp h).2) inj.injOn
  let U := V.filter fun v => x v ∉ T
  have hy (v : L) (hv : v ∈ U) : ∃ y, x y ∈ T ∧ r.v y = v := by
    obtain ⟨hm,hn⟩ := mem_filter.mp hv
    obtain ⟨y,hY,hu,hv⟩ := Row.mem_reached.mp hm
    have hx : x (r.u y) ∈ signed (S.image x) := mem_signed (mem_image_of_mem _ hu)
    have he : Edge (E+signed (S.image x)) z (x v) (x y) := by
      left
      rw [← hv,show z-(x (r.v y)-x y) =
        z+x y-(x (r.u y)+x (r.v y))+x (r.u y) by abel]
      exact add_mem_add (h y hY) hx
    exact ⟨y,(ht _ (mem_points _ _) _ (mem_points _ _) he).resolve_left hn,hv⟩
  choose! f hf hfv using hy
  have hleft : U.card ≤ T.card := by
    apply card_le_card_of_injOn (fun v => x (f v)) (fun _ h => hf _ h)
    exact fun a ha b hb he => (hfv _ ha).symm.trans ((congrArg r.v (inj he)).trans (hfv _ hb))
  have hh := card_filter_add_card_filter_not (s:=V) fun v => x v ∈ T
  unfold U at hleft
  change 2*d ≤ V.card at hs
  omega


omit [Fintype L] [DecidableEq L] in
/-- A common set of partners with expressions in a small alphabet.
Capturing both outputs makes every loop an admissible edge. -/
theorem pool_supply {i y a b j u v : L}
    (h1 : x i + x y - (x a + x b) ∈ E) (h2 : x j + x y - (x u + x v) ∈ E)
    (he : -E = E)
    (ha : a ∈ S) (hb : b ∈ S) (hj : j ∈ S) (hu : u ∈ S) (hv : v ∈ S) :
    x i ∈ 2 • E + 5 • signed (S.image x) := by
  let Z := signed (S.image x)
  have hi (w) (hw : w ∈ S) : x w ∈ Z := mem_signed (mem_image_of_mem _ hw)
  have hi' (w) (hw : w ∈ S) : -x w ∈ Z :=
    mem_insert_of_mem (mem_union_right _ (neg_mem_neg (mem_image_of_mem _ hw)))
  have h2' : -(x j+x y-(x u+x v)) ∈ E := by rw [← he]; exact neg_mem_neg h2
  have hE : x i+x y-(x a+x b) + -(x j+x y-(x u+x v)) ∈ 2 • E := by
    rw [two_nsmul]
    exact add_mem_add h1 h2'
  have hZ : x a + x b + x j + -x u + -x v ∈ 5 • Z := by
    rw [show (5:ℕ) = 1+1+1+1+1 by decide,succ_nsmul,succ_nsmul,succ_nsmul,
      succ_nsmul,one_nsmul]
    exact add_mem_add (add_mem_add (add_mem_add (add_mem_add (hi a ha)
      (hi b hb)) (hi j hj)) (hi' u hu)) (hi' v hv)
  exact mem_add.mpr ⟨_,hE,_,nsmul_subset_nsmul (Subset.refl Z) (signed_zero _)
    (by decide : (5:ℕ) ≤ 5) hZ,by abel⟩

end
end Green27.Constant.Color
