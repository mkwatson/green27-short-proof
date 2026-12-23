module

public import SpotProgram.ShortProof.Rows
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

/-! The only structural hypothesis needed by the counting argument. -/

namespace Green27.ShortProof
open Finset

universe u
variable {G : Type u} [AddCommGroup G] {A : Finset G} {k : ℕ}

/-- An individual rectangle has a sum represented outside it. -/
def HasExit (A P Q : Finset G) : Prop :=
  ∃ a ∈ P, ∃ b ∈ Q, ∃ c ∈ A, ∃ d ∈ A, a + b = c + d ∧
    ¬ ((c ∈ P ∧ d ∈ Q) ∨ (d ∈ P ∧ c ∈ Q))

/-- Every nonempty rectangle of small sets has an exit in either order. -/
def Escapes (A : Finset G) (k : ℕ) : Prop :=
  ∀ U ⊆ A, ∀ V ⊆ A, U.Nonempty → V.Nonempty → U.card < k → V.card < k → HasExit A U V

open scoped Pointwise

/-- Each disjoint cluster costs two points, counting every point outside X twice. -/
lemma cluster_count [DecidableEq G] {L : Type*} [DecidableEq L] {U T X : Finset L}
    {R : Finset G} (v : L → G) (hr : -R = R) (hx : X ⊆ T)
    (sep : ∀ i ∈ U, ∀ j ∈ U, v i-v j ∈ 2 • R → i=j)
    (hit : ∀ i ∈ U, ∃ x ∈ T, v i-v x ∈ R ∧
      (x ∈ X → ∃ y ∈ T, y ≠ x ∧ v i-v y ∈ R)) :
    2*U.card + X.card ≤ 2*T.card := by
  classical
  let f (i : L) := T.filter fun x => v i-v x ∈ R
  have hs (i) (_ : i ∈ U) : f i ⊆ T := filter_subset _ _
  have hd : (U : Set L).PairwiseDisjoint f := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro x hix hjx
    apply hij (sep i hi j hj ?_)
    rw [two_nsmul,show v i-v j = (v i-v x) + -(v j-v x) by abel]
    exact add_mem_add (mem_filter.mp hix).2 (hr ▸ neg_mem_neg (mem_filter.mp hjx).2)
  have hc (i) (hi : i ∈ U) : 2 ≤ (f i).card + (f i \ X).card := by
    obtain ⟨x,hx,he,h⟩ := hit _ hi
    have hmem : x ∈ f i := mem_filter.mpr ⟨hx,he⟩
    by_cases hm : x ∈ X
    · obtain ⟨y,hy,hn,he'⟩ := h hm
      have : 1 < (f i).card := one_lt_card.mpr ⟨y,mem_filter.mpr ⟨hy,he'⟩,x,hmem,hn⟩
      omega
    exact Nat.add_le_add (card_pos.mpr ⟨_,hmem⟩) (card_pos.mpr ⟨_,mem_sdiff.mpr ⟨hmem,hm⟩⟩)
  have h1 : (∑ i ∈ U, (f i).card) ≤ T.card := by
    rw [← card_biUnion hd]
    exact card_le_card (biUnion_subset.mpr hs)
  have h2 : (∑ i ∈ U, (f i \ X).card) ≤ (T \ X).card := by
    have hd' : (U:Set L).PairwiseDisjoint fun i => f i \ X :=
      fun _ hi _ hj hn => (hd hi hj hn).mono sdiff_subset sdiff_subset
    rw [← card_biUnion hd']
    exact card_le_card (biUnion_subset.mpr fun i hi => sdiff_subset_sdiff (hs _ hi) (Subset.refl _))
  have h3 := sum_le_sum hc
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at h3
  have := card_sdiff_add_card_eq_card hx
  omega

/-- A maximum separated subset covers every point using the separation radius. -/
theorem separated_net {G : Type*} [AddCommGroup G] [DecidableEq G] (S F : Finset G)
    (h0 : 0 ∈ F) (hn : -F = F) :
    ∃ J : Finset S, (∀ i ∈ J, ∀ j ∈ J, i.val-j.val ∈ F → i=j) ∧
      ∀ i : S, ∃ j ∈ J, i.val-j.val ∈ F := by
  classical
  let apart (J : Finset S) := ∀ i ∈ J, ∀ j ∈ J, i.val-j.val ∈ F → i=j
  let candidates := univ.filter apart
  have he : candidates.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [apart]⟩⟩
  obtain ⟨J,hJ,hmax⟩ := candidates.exists_max_image card he
  have h := (mem_filter.mp hJ).2
  refine ⟨J,h,?_⟩
  intro i
  by_cases hi : i ∈ J
  · exact ⟨i,hi,by simpa using h0⟩
  by_contra hbad
  have hf : insert i J ∈ candidates := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j hj l hl hh
    rcases mem_insert.mp hj with rfl|hj' <;> rcases mem_insert.mp hl with rfl|hl'
    · rfl
    · exact False.elim (hbad ⟨_,hl',hh⟩)
    · have hm := neg_mem_neg hh
      rw [hn,neg_sub] at hm
      exact False.elim (hbad ⟨_,hj',hm⟩)
    · exact h _ hj' _ hl' hh
  have := hmax _ hf
  rw [card_insert_of_notMem hi] at this
  omega

end Green27.ShortProof

namespace Green27.ShortProof.Net
open Finset Real Tableaux
open scoped Pointwise Classical
noncomputable section

section
/-!
# Separated representatives and a rectangle with two radii

Cover the set by translates of one error set. A much more separated
subcollection supplies inputs. Around the first input take a ball which is
closed under twice the error. Around the partner take just its error ball.
No output of an escaping pair can have the partner as its representative.
-/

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
theorem make (hE : 0 ∈ E) (hn : -E = E) (ha : Escapes A k)
    (hs : ∀ a ∈ A, ∃ b ∈ S, a-b ∈ E) (hS : S ⊆ A)
    (hd : Apart J E A.card) (eq : I = inputs A E J k) :
    ∃ T : Table S, TableBounds I Subtype.val T (reach A.card • E) ∧
      ∀ i ∈ I, ∀ j ∈ I.erase i, T i j true ≠ j ∧ T i j false ≠ j := by
  have hI (i : S) (hi : i ∈ I) : i ∈ J ∧ (ball A E i.val (reach A.card)).card < k := by
    rw [eq,inputs] at hi
    exact mem_filter.mp hi
  have h (i j : S) : ∃ u v : S, i ∈ I → j ∈ I.erase i →
      i.val+j.val-(u.val+v.val) ∈ reach A.card • E ∧ u ≠ j ∧ v ≠ j := by
    by_cases hh : i ∈ I ∧ j ∈ I.erase i
    case neg => exact ⟨i,j,fun hi hj => (hh ⟨hi,hj⟩).elim⟩
    obtain ⟨hi,hj⟩ := hh
    obtain ⟨r,hr,hclosed⟩ := closed hE (hS i.property)
    have hl := (card_le_card (enlarge (A:=A) (x:=i.val) hE
      (show r ≤ reach A.card by unfold reach; omega))).trans_lt (hI i hi).2
    have hy := (card_le_card (enlarge (A:=A) (x:=j.val) hE
      (show 1 ≤ reach A.card by unfold reach; omega))).trans_lt (hI j (mem_erase.mp hj).2).2
    obtain ⟨a,ha,b,hb,h₁,h₂,he⟩ := row hE hn hs hr hclosed
      (ha _ (filter_subset _ _) _ (filter_subset _ _) ⟨_,center hE (hS i.property) r⟩
        ⟨_,center hE (hS j.property) 1⟩ hl hy)
    exact ⟨⟨a,ha⟩,⟨b,hb⟩,fun _ _ => ⟨he,fun e => h₁ (congrArg Subtype.val e),
      fun e => h₂ (congrArg Subtype.val e)⟩⟩
  choose u v h using h
  let T : Table S := fun i j b => if b then u i j else v i j
  refine ⟨T,⟨fun i hi j hj => (h i j hi hj).1,?_⟩,fun i hi j hj => (h i j hi hj).2⟩
  intro i hi j hj l hl he
  have ej : i.val+j.val-output Subtype.val T i j ∈ reach A.card • E := (h i j hi hj).1
  have el : i.val+l.val-output Subtype.val T i l ∈ reach A.card • E := (h i l hi hl).1
  rw [he] at ej
  apply hd _ (hI _ (mem_erase.mp hj).2).1 _ (hI _ (mem_erase.mp hl).2).1
  rw [show j.val-l.val = (i.val+j.val-output Subtype.val T i l) -
      (i.val+l.val-output Subtype.val T i l) by abel]
  exact sub_error hn ej el

end

section
/-!
# Minimal covers with a cost for adding marks

A reduction removing at least 1/1024 of the centers may enlarge the error
radius by a polynomial factor. Such reductions have logarithmic depth.
-/

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S P Q M X : Finset G}
  {r D n N : ℕ} {a x y : G}

def errors (P : Finset G) (r : ℕ) := r • P - r • P

lemma errors_eq (P : Finset G) (r : ℕ) : errors P r = r • (P-P) := by
  simp only [errors, sub_eq_add_neg, nsmul_add, neg_nsmul]

lemma errors_symm (P : Finset G) (r : ℕ) : -errors P r = errors P r := by
  simp only [errors, neg_sub]

lemma errors_zero (h : 0 ∈ P) (r : ℕ) : 0 ∈ errors P r := by
  have hzero : 0 ∈ r • P := zero_mem_nsmul h
  simpa [errors] using sub_mem_sub hzero hzero

def factor (n : ℕ) := sep n + 3

theorem factor_pos (n : ℕ) : 0 < factor n := Nat.zero_lt_succ _

theorem factor_log_upper (hN : 0 < N) (hn : n ≤ N^2) :
    log (factor n) ≤ 4 + 2*log N := by
  have hsq : 1 ≤ N^2 := one_le_pow₀ hN
  have hf : factor n ≤ 16 * N^2 := by unfold factor sep reach; omega
  have hh : log (factor n) ≤ log ((16 * N^2 : ℕ) : ℝ) :=
    log_le_log (by exact_mod_cast factor_pos n) (by exact_mod_cast hf)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have h16 : log 16 ≤ 4 := by
    calc
      log 16 ≤ log ((2 : ℝ)^4) := log_le_log (by norm_num) (by norm_num)
      _ = 4 * log 2 := by rw [log_pow]; norm_num
      _ ≤ 4 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast at hh
  rw [log_mul (by norm_num) (pow_ne_zero _ hNr.ne'), log_pow] at hh
  norm_num at hh
  linarith only [hh, h16]

lemma separate_sub (E : Finset G) (n : ℕ) (h : 0 ∈ P) :
    sep n • E ⊆ 2 • (reach n • E + (P-P)) := by
  have hz : (0:G) ∈ P-P := by simpa using sub_mem_sub h h
  rw [sep,add_nsmul,← two_nsmul]
  exact nsmul_subset_nsmul_left (subset_add_left _ hz)

theorem widen (hr : 1 ≤ r) (hp : P ⊆ Q) (hz : 0 ∈ P)
    (ha : a-x ∈ errors P r) (hx : x-y ∈ 2 • (reach n • errors P r + (Q-Q))) :
    a-y ∈ errors Q (r * factor n) := by
  rw [nsmul_add,two_nsmul (reach n • errors P r),← add_nsmul] at hx
  have h₁ : r*(1+sep n) + 2 ≤ r * factor n := by
    simp only [factor, Nat.mul_add, Nat.mul_one]
    omega
  have h₀ : (0:G) ∈ Q-Q := by simpa using sub_mem_sub (hp hz) (hp hz)
  obtain ⟨u,hu,v,hv,he⟩ := mem_add.mp hx
  have h := add_error (show a-x ∈ 1 • errors P r by simpa using ha) hu
  rw [errors_eq, ← mul_nsmul] at h
  rw [errors_eq]
  apply nsmul_subset_nsmul (Subset.refl _) h₀ h₁
  rw [add_nsmul]
  rw [← sub_add_sub_cancel a x y,← he,← add_assoc]
  exact add_mem_add (nsmul_subset_nsmul_left (sub_subset_sub hp hp) h) hv

structure Cover (A S : Finset G) (D N : ℕ) where
  P : Finset G
  r : ℕ
  r_pos : 1 ≤ r
  sub : S ⊆ A
  zero : 0 ∈ P
  span : ∀ a ∈ A, ∃ x ∈ S, a-x ∈ errors P r
  depth : log r ≤ 1024*log (factor A.card)*(log N - log S.card)
  budget : D*P.card + 4096*S.card ≤ D + 4096*N

def Cover.cost (p : Cover A S D N) (M : Finset G) :=
  reach A.card • errors p.P p.r + ((p.P ∪ M) - (p.P ∪ M))

lemma Cover.zero_cost (p : Cover A S D N) (M : Finset G) : 0 ∈ p.cost M := by
  have h : (0:G) ∈ p.P ∪ M := mem_union_left _ p.zero
  simpa [cost] using add_mem_add (zero_mem_nsmul (n:=reach A.card) (errors_zero p.zero p.r))
    (sub_mem_sub h h)

def Stable (p : Cover A S D N) : Prop :=
  ∀ M ⊆ A, D*M.card ≤ 2*S.card →
    ∀ X ⊆ S, (∀ x ∈ S, ∃ y ∈ X, x-y ∈ 2 • p.cost M) →
      1023*S.card < 1024*X.card

private theorem shrink {v w : ℕ} (hw : 0 < w) (hc : 1024*w ≤ 1023*v) :
    1 ≤ 1024*(log v-log w) := by
  have hv : 0 < (v:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  have hx := log_le_sub_one_of_pos (div_pos hw' hv)
  rw [log_div hw'.ne' hv.ne'] at hx
  have hh : (w:ℝ)/v ≤ 1023/1024 := by
    rw [div_le_div_iff₀ hv (by norm_num : (0:ℝ)<1024),mul_comm _ (1024:ℝ)]
    exact_mod_cast hc
  linarith

theorem stable_cover (ha : 0 ∈ A) (D : ℕ) :
    ∃ S, ∃ p : Cover A S D A.card, Stable p := by
  let F := A.powerset.filter (fun S => Nonempty (Cover A S D A.card))
  have init : A ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr subset_rfl,⟨⟨{0},1,le_rfl,Subset.refl _,
      mem_singleton_self _,fun a h => ⟨a,h,by simpa using errors_zero (mem_singleton_self (0:G)) 1⟩,
      ?_,?_⟩⟩⟩ <;> simp
  obtain ⟨S,hS,hmin⟩ := F.exists_min_image card ⟨A,init⟩
  obtain ⟨p⟩ := (mem_filter.mp hS).2
  refine ⟨S,p,?_⟩
  intro M _ hcost X hx h
  by_contra! hs
  have hx' : 0 < X.card := by
    obtain ⟨a,ha',_⟩ := p.span 0 ha
    obtain ⟨b,hb,_⟩ := h _ ha'
    exact card_pos.mpr ⟨b,hb⟩
  have hc : Nonempty (Cover A X D A.card) := by
    refine ⟨⟨p.P ∪ M,p.r * factor A.card,Nat.mul_pos p.r_pos (factor_pos _),hx.trans p.sub,
      mem_union_left _ p.zero,?_,?_,?_⟩⟩
    · intro a ha'
      obtain ⟨x,hx',he⟩ := p.span _ ha'
      obtain ⟨y,hy,hc⟩ := h _ hx'
      exact ⟨y,hy,widen p.r_pos subset_union_left p.zero he hc⟩
    · have hr := mul_le_mul_of_nonneg_left (shrink hx' hs) (log_natCast_nonneg (factor A.card))
      have hr0 : (p.r : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.r_pos).ne'
      have hf0 : (factor A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (factor_pos _)).ne'
      rw [Nat.cast_mul, log_mul hr0 hf0]
      nlinarith only [p.depth,hr]
    · have hu := Nat.mul_le_mul_left D (card_union_le p.P M)
      rw [Nat.mul_add] at hu
      have := p.budget
      omega
  have := hmin X (mem_filter.mpr ⟨mem_powerset.mpr (hx.trans p.sub),hc⟩)
  omega

end

section
/-! One exceptional set bounds all displacement counts, independently of the table. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S M : Finset G}
  {D N : ℕ} {p : Cover A S D N} {I J : Finset S} {T : Table S}

theorem many_centers (hp : Stable p)
    (hc : ∀ i : S, ∃ j ∈ J, i.val-j.val ∈ sep A.card • errors p.P p.r) :
    1023*S.card < 1024*J.card := by
  have h := hp ∅ (empty_subset _) (by simp) (J.image Subtype.val)
    (image_subset_iff.mpr fun j _ => j.property) (by
      intro a ha
      obtain ⟨j,hj,he⟩ := hc ⟨a,ha⟩
      refine ⟨j.val,mem_image_of_mem _ hj,?_⟩
      simpa only [Cover.cost,union_empty] using separate_sub _ _ p.zero he)
  rwa [card_image_of_injective _ Subtype.val_injective] at h

theorem Stable.small (hp : Stable p) (hm : M ⊆ A) (hc : D*M.card ≤ 2*S.card)
    (h : ∀ i ∈ I, ∃ j : S, j ≠ i ∧ i.val-j.val ∈ p.cost M) :
    512*I.card < S.card := by
  let R := p.cost M
  have h0 : 0 ∈ R := p.zero_cost M
  have hn : -R = R := by
    unfold R Cover.cost
    rw [neg_add,← neg_nsmul,errors_symm,neg_sub]
  obtain ⟨J,hsep,hcover⟩ := separated_net S (2 • R) (zero_mem_nsmul h0)
    (by rw [← neg_nsmul,hn])
  have hh := hp M hm hc (J.image Subtype.val)
    (image_subset_iff.mpr fun j _ => j.property) (by
      intro a ha
      obtain ⟨j,hj,he⟩ := hcover ⟨a,ha⟩
      exact ⟨j.val,mem_image_of_mem _ hj,he⟩)
  rw [card_image_of_injective _ Subtype.val_injective] at hh
  have hcount : 2*J.card + I.card ≤ 2*(univ : Finset S).card := by
    apply cluster_count (U:=J) (T:=univ) (X:=I) (Subtype.val : S → G) hn (subset_univ _) hsep
    intro i _
    refine ⟨i,mem_univ _,by simpa using h0,fun hi => ?_⟩
    obtain ⟨j,hj,hij⟩ := h i hi
    exact ⟨j,mem_univ _,hj,hij⟩
  rw [card_univ,Fintype.card_coe] at hcount
  omega

def incident (p : Cover A S D N) (M : Finset G) : Finset S :=
  univ.filter fun y => ∃ v : S, v ≠ y ∧ y.val-v.val ∈ p.cost M

/-- Simultaneous control after adjoining any two names. -/
theorem Stable.expose (hp : Stable p) :
    ∃ M, 512*(incident p M).card < S.card ∧ ∀ i u : S,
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
  have hsmall : 512*(H M).card < S.card := by
    refine hp.small hMsub (hpaid.trans (Nat.mul_le_mul_left 2 ?_)) ?_
    · simpa using card_le_univ (H M)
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

theorem sparse (hp : Stable p) (hm : S.card ≤ 3*I.card)
    (ht : TableBounds I Subtype.val T (reach A.card • errors p.P p.r))
    (hne : ∀ i ∈ I, ∀ j ∈ I.erase i, T i j true ≠ j ∧ T i j false ≠ j) :
    ∀ i ∈ I, ∃ X : Finset S, 64*X.card ≤ I.card ∧
      (∀ u, (sources I (reach A.card • errors p.P p.r) i u \ X).card ≤ D) ∧
      (∀ y ∈ I.erase i, y ∉ X → ∀ b, y ∈ sources I (reach A.card • errors p.P p.r) i (T i y b)) := by
  let H := incident p
  obtain ⟨M,hsmall,hnew⟩ := hp.expose
  change 512*(H M).card < S.card at hsmall
  intro i hi
  let X := H M
  refine ⟨X,by unfold X; omega,?_,?_⟩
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
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,v,hv,hd⟩,hn⟩
    exact (card_le_card hsub).trans (hnew i u)
  · intro y hy _ b
    have hne' := hne i hi y hy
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

section
/-! The full table obtained from a minimum cover. At most 4K representatives
are set aside. They can be included at all levels of the cover. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S : Finset G}
  {k D N c : ℕ}

structure Labels (A : Finset G) (D N : ℕ) where
  S : Finset G
  f : G → S
  P : Finset G
  r : ℕ
  r_pos : 1 ≤ r
  sub : S ⊆ A
  size : N = A.card
  zero : 0 ∈ P
  offset : ∀ a ∈ A, a - (f a).val ∈ errors P r
  depth : log r ≤ (4 + 2*log N)*(1024*log N + 1)
  budget : D*P.card ≤ D+4096*N

structure Prepared (A : Finset G) (D k N : ℕ) where
  p : Labels A D N
  I : Finset p.S
  roots : Finset p.S
  T : Table p.S
  full : ∀ a ∈ A, p.f a ∈ I ∪ roots
  small : roots.card ≤ 4*k
  sizes : I = ∅ ∨ (k ≤ I.card ∧ p.S.card ≤ 3*I.card)
  table : TableBounds I Subtype.val T (8 • errors p.P p.r)
  err : Finset G
  suberr : err ⊆ 8 • errors p.P p.r
  negerr : -err = err
  apart : ∀ i ∈ I, ∀ j ∈ I, i.val-j.val ∈ err + err → i = j
  exceptions : ∀ i ∈ I, ∃ X : Finset p.S, 64*X.card ≤ I.card ∧
    (∀ u, (sources I err i u \ X).card ≤ D) ∧
    (∀ y ∈ I.erase i, y ∉ X → ∀ b, y ∈ sources I err i (T i y b))

theorem thicken {P : Finset G} {r n : ℕ} (h : 0 ∈ P) :
    reach n • errors P r ⊆ 8 • errors P (r * factor n) := by
  have hzero : (0 : G) ∈ P-P := by simpa using sub_mem_sub h h
  have hreach : reach n ≤ factor n := by unfold factor sep; omega
  rw [errors_eq P r, errors_eq P (r * factor n), ← mul_nsmul, ← mul_nsmul]
  apply nsmul_subset_nsmul (Subset.refl _) hzero
  calc
    r * reach n ≤ r * factor n := Nat.mul_le_mul_left r hreach
    _ ≤ (r * factor n) * 8 := by omega

theorem prepare (ha : 0 ∈ A) (D : ℕ) (hk : 0 < k) (hu : Escapes A k)
    (hcard : A.card ≤ c*k) :
    Nonempty (Prepared A D c A.card) := by
  obtain ⟨S,p,hp'⟩ := stable_cover ha D
  let E := errors p.P p.r
  have hE : 0 ∈ E := errors_zero p.zero _
  have hn : -E = E := errors_symm _ _
  obtain ⟨J,hd,hc⟩ := pack S E hE hn A.card
  obtain ⟨x,hx,_⟩ := p.span _ ha
  have h (a : G) : ∃ i : S, a ∈ A → i ∈ J ∧ a-i.val ∈ errors p.P (p.r * factor A.card) := by
    by_cases ha' : a ∈ A
    · obtain ⟨b,hb,he⟩ := p.span _ ha'
      obtain ⟨j,hj,hj'⟩ := hc ⟨b,hb⟩
      refine ⟨j,fun _ => ⟨hj,widen p.r_pos (Subset.refl _) p.zero he ?_⟩⟩
      exact separate_sub E A.card p.zero hj'
    exact ⟨⟨x,hx⟩,fun h' => (ha' h').elim⟩
  choose f hf using h
  have ht : log (p.r * factor A.card : ℕ) ≤ (4 + 2*log A.card)*(1024*log A.card + 1) := by
    have hN := card_pos.mpr (show A.Nonempty from ⟨0,ha⟩)
    have hl := factor_log_upper hN (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) A.card)
    have h1 := mul_nonneg (log_natCast_nonneg (factor A.card)) (log_natCast_nonneg S.card)
    have h2 := mul_le_mul_of_nonneg_right hl (log_natCast_nonneg A.card)
    have hr0 : (p.r : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.r_pos).ne'
    have hf0 : (factor A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (factor_pos _)).ne'
    rw [Nat.cast_mul, log_mul hr0 hf0]
    nlinarith only [p.depth,h1,h2,hl]
  let a : Labels A D A.card := ⟨S,f,p.P,p.r * factor A.card,Nat.mul_pos p.r_pos (factor_pos _),
    p.sub,rfl,p.zero,fun _ h => (hf _ h).2,ht,(Nat.le_add_right _ _).trans p.budget⟩
  let err := reach A.card • E
  have herr : err ⊆ 8 • errors a.P a.r := thicken p.zero
  have hneg : -err = err := by
    change -(reach A.card • E) = _
    rw [← neg_nsmul,hn]
  by_cases hs : J.card ≤ 4*c
  · refine ⟨⟨a,∅,J,fun i _ _ => i,fun y hy => mem_union_right _ (hf _ hy).1,
      hs,.inl rfl,⟨?_,?_⟩,err,herr,hneg,?_,?_⟩⟩ <;> simp
  let I := inputs A E J k
  have hI : I ⊆ J := filter_subset _ _
  have hr : (J \ I).card ≤ c := few_roots hn hd hk hcard
  have hJ := many_centers hp' hc
  have hlen : c ≤ I.card ∧ S.card ≤ 3*I.card := by
    rw [card_sdiff_of_subset hI] at hr
    omega
  obtain ⟨T,hT,hne⟩ := make hE hn hu p.span p.sub hd (eq:=show I = _ from rfl)
  refine ⟨⟨a,I,J \ I,T,?_,by omega,.inr hlen,?_,err,herr,hneg,?_,
    sparse hp' hlen.2 hT hne⟩⟩
  · intro y hy
    have hj := (hf y hy).1
    by_cases hi : f y ∈ I
    · exact mem_union_left _ hi
    exact mem_union_right _ (mem_sdiff.mpr ⟨hj,hi⟩)
  · exact ⟨fun i hi j hj => herr (hT.equation i hi j hj),hT.unique⟩
  · intro i hi j hj he
    apply hd i (hI hi) j (hI hj)
    rw [sep,add_nsmul]
    exact he

end

end
end Green27.ShortProof.Net
