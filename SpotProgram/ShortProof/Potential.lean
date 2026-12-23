module

public import SpotProgram.ShortProof.SumCounts
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Green27.ShortProof.Color
open Finset Real
open scoped Pointwise Classical
noncomputable section

section
/-! Amplifying a fractional vertex cover by averaging over sums.
All averages are unnormalized, with no division or measure theory. -/

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {B P : Finset G} {d k : ℕ} {z : G}

/-- An undirected edge with an allowable signed error at one orientation. -/
def Edge (P : Finset G) (z a b : G) : Prop :=
  z - (a-b) ∈ P ∨ z - (b-a) ∈ P

/-- Every set hitting all the edges of this displacement has at least d members. -/
def Supply (B P : Finset G) (d : ℕ) (z : G) : Prop :=
  ∀ S : Finset G, (∀ a ∈ B, ∀ b ∈ B, Edge P z a b → a ∈ S ∨ b ∈ S) → d ≤ S.card

omit [DecidableEq G] in
theorem Supply.mono {Q : Finset G} {z : G} (h : Supply B P d z)
    (hs : P ⊆ Q) : Supply B Q d z :=
  fun S ht => h S (fun _ ha _ hb he => ht _ ha _ hb (Or.imp (fun h => hs h) (fun h => hs h) he))

omit [DecidableEq G] in
theorem Supply.loops (hd : d ≤ B.card) (hz : z ∈ P) : Supply B P d z := by
  intro S hs
  apply hd.trans
  apply card_le_card
  intro a ha
  exact (hs a ha a ha (.inl (by simpa using hz))).elim id id

/-- Summing over independent letter choices, with multiplicity. -/
def mass (B : Finset G) (f : G → ℕ) : ℕ → G → ℕ
  | 0, u => f u
  | k+1, u => ∑ a ∈ B, mass B f k (u+a)

private lemma append {u a : G} (ha : a ∈ B) (hu : u ∈ k • B) :
    a + u ∈ (k+1) • B := by
  rw [succ_nsmul,add_comm a u]
  exact add_mem_add hu ha

lemma mass_add {u : G} {f g h : G → ℕ}
    (he : ∀ v ∈ k • B, f (u+v) = g (u+v) + h (u+v)) :
    mass B f k u = mass B g k u + mass B h k u := by
  induction k generalizing u with
  | zero => simpa [mass] using he 0 (by simp)
  | succ k ih =>
    simp only [mass,← sum_add_distrib]
    refine sum_congr rfl fun a ha => ih ?_
    intro v hv
    simpa only [add_assoc] using he _ (append ha hv)

lemma mass_upper {u : G} {f : G → ℕ} {n : ℕ}
    (he : ∀ v ∈ k • B, f (u+v) ≤ n) : mass B f k u ≤ B.card ^ k * n := by
  induction k generalizing u with
  | zero => simpa [mass] using he 0 (by simp)
  | succ k ih =>
    rw [mass]
    calc
      _ ≤ ∑ _a ∈ B, B.card ^ k * n := by
        refine sum_le_sum fun a ha => ih ?_
        intro v hv
        simpa only [add_assoc] using he _ (append ha hv)
      _ = _ := by rw [pow_succ',mul_assoc]; simp

private lemma mass_pair {u v : G} {f : G → ℕ}
    (he : ∀ t ∈ k • B, 2 ≤ f (u+t) + f (v+t)) :
    2 * B.card ^ k ≤ mass B f k u + mass B f k v := by
  induction k generalizing u v with
  | zero => simpa [mass] using he 0 (by simp)
  | succ k ih =>
    rw [mass,mass,← sum_add_distrib]
    calc
      _ = ∑ _a ∈ B, 2 * B.card ^ k := by rw [pow_succ']; simp [mul_left_comm]
      _ ≤ _ := by
        refine sum_le_sum fun a ha => ih ?_
        intro t ht
        simpa only [add_assoc] using he _ (append ha ht)

/-- At each averaging step the vertices paying at least half the full
cost cover every edge. Only the others can retain a deficit. -/
theorem amplify (sup : Supply B P d z) {f : G → ℕ} {u : G}
    (h : ∀ r, r+1 = k → ∀ t ∈ r • B, ∀ a ∈ B, ∀ b ∈ B, Edge P z a b →
      2 ≤ f (u+t+a) + f (u+t+b)) :
    B.card ^ k ≤ mass B f k u + (B.card-d)^k := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    let g (a : G) := mass B f k (u+a)
    let T := B.filter fun a => B.card^k ≤ g a
    have hT : d ≤ T.card := by
      apply sup
      intro a ha b hb edge
      have p : 2 * B.card^k ≤ g a + g b := by
        apply mass_pair
        intro t ht
        rw [add_right_comm u a t,add_right_comm u b t]
        exact h k rfl t ht a ha b hb edge
      by_cases big : B.card^k ≤ g a
      · exact .inl (mem_filter.mpr ⟨ha,big⟩)
      · exact .inr (mem_filter.mpr ⟨hb,by omega⟩)
    have hsmall : (B \ T).card ≤ B.card - d := by
      rw [card_sdiff_of_subset (show T ⊆ B from filter_subset _ _)]
      omega
    have each (a) (ha : a ∈ B) :
        B.card^k ≤ g a + (if a ∈ B \ T then (B.card-d)^k else 0) := by
      by_cases ht : a ∈ T
      · exact Nat.le_add_right_of_le (mem_filter.mp ht).2
      simp only [mem_sdiff.mpr ⟨ha,ht⟩,ite_true]
      apply ih
      intro r hr t hrt b hb c hc e
      rw [add_assoc u a t]
      exact h (r+1) (by omega) _ (append ha hrt) b hb c hc e
    have hh := sum_le_sum each
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr sdiff_subset,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
    rw [mass,pow_succ',pow_succ' (B.card-d)]
    exact hh.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hsmall) _)

private lemma bernoulli (m d k : ℕ) (h : d ≤ m) :
    (m+k*d)*(m-d)^k ≤ m*m^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, ← add_assoc, pow_succ',pow_succ' m k,← mul_assoc]
    have step : (m+k*d+d)*(m-d) ≤ m*(m+k*d) := by
      have eq := Nat.sub_add_cancel h
      nlinarith only [congrArg (fun z => (m+k*d)*z) eq,
        Nat.mul_le_mul_left d ((Nat.sub_le m d).trans (Nat.le_add_right m (k*d)))]
    exact (Nat.mul_le_mul_right _ step).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ ih)

/-- If k times the cover number is at least the size of the alphabet,
a fractional cover inequality on each translate costs at least 1/2. -/
theorem half_mean (sup : Supply B P d z) (hb : 0 ∈ B) (hk : B.card ≤ k*d)
    {f : G → ℕ} (h : ∀ r, r+1 = k → ∀ t ∈ r • B, ∀ a ∈ B, ∀ b ∈ B, Edge P z a b →
      2 ≤ f (t+a) + f (t+b)) : B.card^k ≤ 2 * mass B f k 0 := by
  have hd : d ≤ B.card := sup B fun _ ha _ _ _ => .inl ha
  have half : 2*(B.card-d)^k ≤ B.card^k := by
    apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr (show B.Nonempty from ⟨0,hb⟩))
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (by omega : B.card*2 ≤ B.card+k*d)).trans
      (bernoulli _ _ _ hd)
  have hh := amplify (k:=k) (u:=0) (f:=f) sup (by simpa only [zero_add] using h)
  omega

end

section
/-! A value function on sums. Both signs score one. Reverse the whole
identity at the end if more than half the chosen terms have negative sign. -/

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {B D P : Finset G} {x : ι → G} {I S T : Finset ι} {d k : ℕ} {i : ι} {a b t u : G}

private def Feasible (D P : Finset G) (x : ι → G) (I : Finset ι) (u : G)
    (S T : Finset ι) : Prop :=
  S ⊆ I ∧ T ⊆ S ∧ ∃ y ∈ D, ∃ e ∈ S.card • P,
    ∑ j ∈ S, x j = u-y+e+2 • (∑ j ∈ T, x j)

private def choices (D P : Finset G) (x : ι → G) (I : Finset ι) (u : G) :=
  (I.powerset ×ˢ I.powerset).filter fun p => Feasible D P x I u p.1 p.2

private def saving (D P : Finset G) (x : ι → G) (I : Finset ι) (u : G) : ℕ :=
  (choices D P x I u).sup (fun p => p.1.card)

omit [DecidableEq ι] in
private lemma Feasible.le (h : Feasible D P x I u S T) :
    S.card ≤ saving D P x I u :=
  le_sup (f := fun p : Finset ι × Finset ι => p.1.card)
    (show (S,T) ∈ choices D P x I u from mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_powerset.mpr h.1,mem_powerset.mpr (h.2.1.trans h.1)⟩,h⟩)

omit [DecidableEq ι] in
private lemma optimum (P : Finset G) (x : ι → G) (I : Finset ι) (hu : u ∈ D) :
    ∃ S T, Feasible D P x I u S T ∧ saving D P x I u = S.card := by
  have hn : (choices D P x I u).Nonempty := by
    refine ⟨(∅,∅),mem_filter.mpr ⟨by simp,empty_subset _,subset_rfl,u,hu,0,?_,?_⟩⟩ <;> simp
  obtain ⟨p,hp,he⟩ := exists_mem_eq_sup _ hn (fun p => p.1.card)
  exact ⟨p.1,p.2,(mem_filter.mp hp).2,he⟩

private lemma saving_le (P : Finset G) (x : ι → G) (I : Finset ι) (i : ι) (hu : u ∈ D) :
    saving D P x I u ≤ saving D P x (insert i I) u := by
  obtain ⟨S,T,⟨hS,hT,cert⟩,eq⟩ := optimum P x I hu
  rw [eq]
  exact Feasible.le ⟨hS.trans (subset_insert _ _),hT,cert⟩

/-- An oriented replacement gives two inequalities on values. It can
remove the new position in one direction or double it in the other. -/
private theorem two_values (hp : -P = P) (hi : i ∉ I)
    (hu : t+a ∈ D) (hv : t+b ∈ D) (e : x i - (a-b) ∈ P) :
    saving D P x I (t+a) + saving D P x I (t+b) + 2 ≤
      saving D P x (insert i I) (t+a) + saving D P x (insert i I) (t+b) := by
  have forward : saving D P x I (t+b) + 1 ≤ saving D P x (insert i I) (t+a) := by
    obtain ⟨S,T,⟨hS,hT,y,hy,f,hf,eq⟩,opt⟩ := optimum P x I hv
    have hn : i ∉ S := fun h => hi (hS h)
    have h : Feasible D P x (insert i I) (t+a) (insert i S) T := by
      refine ⟨insert_subset_insert i hS,hT.trans (subset_insert _ _),
        y,hy,f+(x i-(a-b)),?_,?_⟩
      · rw [card_insert_of_notMem hn,succ_nsmul]
        exact add_mem_add hf e
      · rw [sum_insert hn,eq]; abel
    have hle := h.le
    rw [card_insert_of_notMem hn] at hle
    omega
  have back : saving D P x I (t+a) + 1 ≤ saving D P x (insert i I) (t+b) := by
    obtain ⟨S,T,⟨hS,hT,y,hy,f,hf,eq⟩,opt⟩ := optimum P x I hu
    have hn : i ∉ S := fun h => hi (hS h)
    have hn' : i ∉ T := fun h => hn (hT h)
    have h : Feasible D P x (insert i I) (t+b) (insert i S) (insert i T) := by
      refine ⟨insert_subset_insert i hS,insert_subset_insert i hT,y,hy,
        f+ -(x i-(a-b)),?_,?_⟩
      · rw [card_insert_of_notMem hn,succ_nsmul]
        exact add_mem_add hf (hp ▸ neg_mem_neg e)
      · rw [sum_insert hn,sum_insert hn',eq]; abel
    have hle := h.le
    rw [card_insert_of_notMem hn] at hle
    omega
  omega

private theorem total_saving (hp : -P = P) (hb : 0 ∈ B) (hk : B.card ≤ k*d)
    (hs : ∀ i ∈ I, Supply B P d (x i)) :
    B.card ^ k * I.card ≤ 2 * mass B (saving (k • B) P x I) k 0 := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I fresh ih =>
    let V := saving (k • B) P x I
    let W := saving (k • B) P x (insert i I)
    let gain (z : G) := W z - V z
    have step : B.card^k ≤ 2 * mass B gain k 0 := by
      apply half_mean (hs i (mem_insert_self _ _)) hb hk
      intro r hr v hv a ha b hb edge
      have h₁ : v+a ∈ k • B := by rw [← hr,succ_nsmul]; exact add_mem_add hv ha
      have h₂ : v+b ∈ k • B := by rw [← hr,succ_nsmul]; exact add_mem_add hv hb
      dsimp only [gain,W,V]
      rcases edge with e|e
      · have h := two_values hp fresh h₁ h₂ e
        omega
      · have h := two_values hp fresh h₂ h₁ e
        omega
    have plus : mass B W k 0 = mass B V k 0 + mass B gain k 0 := by
      apply mass_add
      intro v hv
      rw [zero_add]
      exact (Nat.add_sub_of_le (saving_le P x I i hv)).symm
    change B.card ^ k * (insert i I).card ≤ 2 * mass B W k 0
    rw [card_insert_of_notMem fresh,Nat.mul_succ,plus,Nat.mul_add]
    exact Nat.add_le_add (ih fun _ h => hs _ (mem_insert_of_mem h)) step

/-- At least half are used, with at most half of these taken backwards. -/
theorem cancel (hp : -P = P) (hb : 0 ∈ B) (hk : B.card ≤ k*d)
    (hs : ∀ i ∈ I, Supply B P d (x i)) :
    ∃ S ⊆ I, I.card ≤ 2*S.card ∧ ∃ T ⊆ S, 2*T.card ≤ S.card ∧
      ∃ b ∈ k • (B-B), ∃ e ∈ S.card • P,
        ∑ i ∈ S, x i = b+e+2 • (∑ i ∈ T, x i) := by
  let V := saving (k • B) P x I
  obtain ⟨z,hz,top⟩ := exists_max_image (k • B) V ⟨0,zero_mem_nsmul hb⟩
  have cost : mass B V k 0 ≤ B.card ^ k * V z := by
    apply mass_upper
    intro v hv
    rw [zero_add]
    exact top _ hv
  have bound : I.card ≤ 2 * V z := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos (card_pos.mpr (show B.Nonempty from ⟨0,hb⟩)) k)
    exact (total_saving hp hb hk hs).trans
      ((Nat.mul_le_mul_left 2 cost).trans_eq (mul_left_comm _ _ _))
  obtain ⟨S,T,⟨hS,hT,y,hy,e,he,eq⟩,opt⟩ := optimum P x I hz
  unfold V at bound
  refine ⟨S,hS,by omega,?_⟩
  by_cases h : 2*T.card ≤ S.card
  · exact ⟨T,hT,h,z-y,by rw [nsmul_sub]; exact sub_mem_sub hz hy,e,he,eq⟩
  have := card_sdiff_add_card_eq_card hT
  refine ⟨S \ T,sdiff_subset,by omega,y-z,by rw [nsmul_sub]; exact sub_mem_sub hy hz,
    -e,by simpa only [← neg_nsmul,hp] using neg_mem_neg he,?_⟩
  rw [← sub_eq_of_eq_add (show ∑ j ∈ S, x j = ∑ j ∈ S \ T, x j + ∑ j ∈ T, x j from (sum_sdiff hT).symm),eq]
  abel

end

section
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A B X P : Finset G}
    {d k m N l : ℕ}

/-- Every list of displacements admits a common auxiliary alphabet which
gives the required supply to at least half its entries. -/
def Offers (B X P : Finset G) (d m : ℕ) : Prop :=
  ∀ (ι : Type u) [DecidableEq ι] (I : Finset ι) (x : ι → G), (∀ i ∈ I, x i ∈ X) →
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ (R.erase 0).card ≤ m ∧
      I.card ≤ 2*(I.filter (fun i => Supply B (P + 5 • R) d (x i))).card

theorem Offers.fixed (h : ∀ x ∈ X, Supply B P d x) : Offers B X P d 0 := by
  intro ι _ I x hx
  have hz : 0 ∈ (5:ℕ) • ({0} : Finset G) := zero_mem_nsmul (by simp)
  refine ⟨{0},by simp,by simp,by simp,?_⟩
  have hh (i) (hi : i ∈ I) : Supply B (P + 5 • ({0} : Finset G)) d (x i) :=
    (h _ (hx _ hi)).mono (fun _ h' => by simpa using add_mem_add h' hz)
  rw [filter_true_of_mem hh]
  omega

variable {ι : Type*} [DecidableEq ι] {x : ι → G} {I : Finset ι}

omit [DecidableEq ι] in
theorem total_mem (h : ∀ i ∈ I, x i ∈ A) : ∑ i ∈ I, x i ∈ I.card • A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i S hn ih =>
    rw [card_insert_of_notMem hn,succ_nsmul,sum_insert hn,add_comm (x i)]
    exact add_mem_add (ih (fun _ h' => h _ (mem_insert_of_mem h'))) (h _ (mem_insert_self _ _))

variable {b : ℕ}

private theorem halve_uncovered (hm : Offers B X P d m) {ι : Type u} [DecidableEq ι]
    (x : ι → G) (I : Finset ι) (hx : ∀ i ∈ I, x i ∈ X) (b : ℕ) :
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ (R.erase 0).card ≤ b*m ∧
      2^b*(I.filter fun i => ¬ Supply B (P+5 • R) d (x i)).card ≤ I.card := by
  induction b with
  | zero =>
    refine ⟨{0},by simp,by simp,by simp,?_⟩
    rw [pow_zero,one_mul]
    exact card_filter_le _ _
  | succ b ih =>
    obtain ⟨R,hR,hR',hc,hh⟩ := ih
    let J := I.filter fun i => ¬ Supply B (P+5 • R) d (x i)
    obtain ⟨T,hT,hT',ht,hs⟩ := hm ι J x (fun _ hi => hx _ (filter_subset _ _ hi))
    refine ⟨R ∪ T, mem_union_left _ hR, by rw [show -(R ∪ T) = -R ∪ -T by ext; simp, hR',hT'], ?_, ?_⟩
    · rw [erase_union_distrib,Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hc ht)
    have hsub : (I.filter fun i => ¬ Supply B (P+5 • (R ∪ T)) d (x i)) ⊆
        J.filter fun i => ¬ Supply B (P+5 • T) d (x i) := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,fun hu => h (hu.mono
        (add_subset_add (Subset.refl _) (nsmul_subset_nsmul_left subset_union_left)))⟩,
        fun hv => h (hv.mono
          (add_subset_add (Subset.refl _) (nsmul_subset_nsmul_left subset_union_right)))⟩
    rw [pow_succ,mul_assoc]
    apply le_trans _ hh
    apply Nat.mul_le_mul_left
    have := card_filter_add_card_filter_not (s:=J) fun i => Supply B (P+5 • T) d (x i)
    change _ ≤ J.card
    have := card_le_card hsub
    omega

theorem Offers.preselect (hm : Offers B X P d m) (hb : 0 ∈ B)
    (hx : X ⊆ B-B) (hk : 0 < k) (hlen : 2*N ≤ 2^b*k) :
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ (R.erase 0).card ≤ b*m ∧
    ∃ C : Finset G, 0 ∈ C ∧ C ⊆ B-B ∧
      (∀ y ∈ C, y = 0 ∨ Supply B (P+5 • R) d y) ∧
      (N • X).card ≤ 2*((N • C).card * (k • B).card^2) := by
  let Z := N • X
  choose a ha using (fun z : Z => mem_nsmul.mp z.2)
  let x := fun (z : Z) (i : Fin N) => (a z i).val
  obtain ⟨R,hR,hr,hs,h⟩ := halve_uncovered hm (fun w : (Σ _ : Z, Fin N) => x w.1 w.2)
    (univ.sigma fun _ => univ) (fun w _ => (a w.1 w.2).property) b
  let C := insert 0 (X.filter fun y => Supply B (P+5 • R) d y)
  have h0 : 0 ∈ C := mem_insert_self _ _
  have hB : 0 ∈ B-B := by simpa using sub_mem_sub hb hb
  refine ⟨R,hR,hr,hs,C,h0,insert_subset hB ((filter_subset _ _).trans hx),?_,?_⟩
  · intro y hy
    exact (mem_insert.mp hy).imp id (fun h => (mem_filter.mp h).2)
  let I := fun z => univ.filter fun i => ¬ Supply B (P+5 • R) d (x z i)
  rw [filter_sigma,card_sigma,card_sigma] at h
  simp only [card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at h
  change 2^b*(∑ z, (I z).card) ≤ Fintype.card Z*N at h
  let F := univ.filter fun z => (I z).card ≤ k
  let V := univ \ F
  have hsmall : V.card*k ≤ ∑ z, (I z).card := by
    calc
      _ = ∑ _z ∈ V, k := by simp
      _ ≤ ∑ z ∈ V, (I z).card :=
        sum_le_sum fun z hz => le_of_not_ge fun hl =>
          (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,hl⟩)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hhalf : Z.card ≤ 2*F.card := by
    have hle : (2^b*k)*(2*V.card) ≤ (2^b*k)*Fintype.card Z := calc
      _ = 2*(2^b*(V.card*k)) := by ring
      _ ≤ 2*(Fintype.card Z*N) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hsmall).trans h)
      _ = (2*N)*Fintype.card Z := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hlen
    have := Nat.le_of_mul_le_mul_left hle (by positivity)
    have hh : V.card+F.card = Fintype.card Z := by
      rw [← card_univ]
      exact card_sdiff_add_card_eq_card (subset_univ _)
    rw [← Fintype.card_coe]
    omega
  have hsub : F.image Subtype.val ⊆ N • C + k • (B-B) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have he : (∑ i, x z i) = z.val := by simpa only [List.sum_ofFn] using ha z
    rw [← he,← sum_sdiff (subset_univ (I z))]
    apply add_mem_add
    · have hs' : (univ \ I z).card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
      apply nsmul_subset_nsmul (Subset.refl _) h0 hs' (total_mem ?_)
      intro i hi
      have hh : Supply B (P+5 • R) d (x z i) :=
        Classical.byContradiction fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(a z i).property,hh⟩)
    · exact nsmul_subset_nsmul (Subset.refl _) hB (mem_filter.mp hz).2
        (total_mem fun i _ => hx (a z i).property)
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective,nsmul_sub] at hcard
  rw [sq]
  exact hhalf.trans (Nat.mul_le_mul_left _
    (hcard.trans (card_add_le.trans (Nat.mul_le_mul_left _ card_sub_le))))

end

section
/-!
# Serial cancellation

Finish the current weight before processing any of its backwards edges.
Halving the unused list repeatedly costs one pair of endpoint batches
per halving. The next weight receives at most half the input length, so
the weighted error budget per weight is just the original length.
-/

variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {B X P : Finset G} {x : ι → G} {I : Finset ι} {d k l N : ℕ}

private lemma peel_weight (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B)
    (hc : B.card ≤ k*d)
    (hx : ∀ i ∈ I, x i ∈ B-B) (hs : ∀ i ∈ I, Supply B P d (x i))
    (hl : I.card ≤ 2^l*k) :
    ∃ T ⊆ I, 2*T.card ≤ I.card ∧ ∃ b ∈ (l+1) • (k • (B-B)),
      ∃ e ∈ I.card • P, ∑ i ∈ I, x i = b + e + 2 • (∑ i ∈ T, x i) := by
  have hz : 0 ∈ B-B := by simpa using sub_mem_sub hb hb
  induction l generalizing I with
  | zero =>
    rw [pow_zero,one_mul] at hl
    have hm := nsmul_subset_nsmul (Subset.refl _) hz hl (total_mem hx)
    exact ⟨∅,empty_subset _,by simp,_,by simpa using hm,0,zero_mem_nsmul hP,by simp⟩
  | succ l ih =>
    obtain ⟨S,hS,hhalf,U,hU,hu,a,ha,e,he,heq⟩ := cancel hp hb hc hs
    have hsize := card_sdiff_add_card_eq_card hS
    have hr : (I \ S).card ≤ 2^l*k := by rw [pow_succ',mul_assoc] at hl; omega
    obtain ⟨V,hV,hv,b,hb',f,hf,hfe⟩ :=
      ih (fun i hi => hx _ (mem_sdiff.mp hi).1) (fun i hi => hs _ (mem_sdiff.mp hi).1) hr
    have hdis : Disjoint V U := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hV hi)).2 (hU hi')
    refine ⟨V ∪ U, union_subset (hV.trans sdiff_subset) (hU.trans hS),
      by rw [card_union_of_disjoint hdis]; omega, b+a, ?_, f+e, ?_, ?_⟩
    · rw [succ_nsmul]
      exact add_mem_add hb' ha
    · have h := add_mem_add hf he
      rwa [← add_nsmul,hsize] at h
    · rw [← sum_sdiff hS,hfe,heq,sum_union hdis]
      abel

/-- At weight 2^i, all errors together use at most N original units.
The last layer, of length at most k, needs no errors. -/
def serialEnds (B : Finset G) (k : ℕ) : ℕ → Finset G
  | 0 => k • (B-B)
  | l+1 => (l+2) • (k • (B-B)) + (serialEnds B k l).image (fun x => (2:ℕ) • x)

private lemma serial_list (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B)
    (hc : B.card ≤ k*d) (hx : ∀ i ∈ I, x i ∈ B-B)
    (hs : ∀ i ∈ I, Supply B P d (x i)) (hl : I.card ≤ 2^l*k) :
    ∑ i ∈ I, x i ∈ serialEnds B k l + (l*I.card) • P := by
  induction l generalizing I with
  | zero =>
    rw [pow_zero,one_mul] at hl
    rw [serialEnds,zero_mul,zero_smul,add_zero]
    exact nsmul_subset_nsmul (Subset.refl _) (by simpa using sub_mem_sub hb hb) hl (total_mem hx)
  | succ l ih =>
    obtain ⟨T,hT,ht,b,hb',e,he,heq⟩ := peel_weight hp hP hb hc hx hs hl
    have hl' : T.card ≤ 2^l*k := by rw [pow_succ',mul_assoc] at hl; omega
    obtain ⟨a,ha,f,hf,hfe⟩ := mem_add.mp
      (ih (fun i hi => hx _ (hT hi)) (fun i hi => hs _ (hT hi)) hl')
    have hf' : (2:ℕ) • f ∈ (l*I.card) • P := by
      have h := nsmul_mem_nsmul (n:=2) hf
      rw [← mul_nsmul,mul_assoc,mul_comm T.card] at h
      exact nsmul_subset_nsmul (Subset.refl _) hP (Nat.mul_le_mul_left _ ht) h
    have hE := add_mem_add hf' he
    rw [← add_nsmul,← Nat.succ_mul] at hE
    rw [serialEnds,heq,← hfe]
    exact mem_add.mpr ⟨_,add_mem_add hb' (mem_image_of_mem (fun x => (2:ℕ) • x) ha),
      _,hE,by abel⟩

lemma serial_card (B : Finset G) (k l : ℕ) :
    (serialEnds B k l).card ≤ (k • B).card ^ ((l+1)*(l+2)) := by
  have hd : (k • (B-B)).card ≤ (k • B).card^2 := by
    rw [nsmul_sub,sq]
    exact card_sub_le
  induction l with
  | zero => exact hd
  | succ l ih =>
    rw [serialEnds]
    apply card_add_le.trans
    refine (Nat.mul_le_mul (card_nsmul_le.trans (Nat.pow_le_pow_left hd _))
      (card_image_le.trans ih)).trans ?_
    rw [← pow_mul,← pow_add,show 2*(l+2)+(l+1)*(l+2) = (l+1+1)*(l+1+2) by ring]

theorem serial_cost (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B) (hz : 0 ∈ X)
    (hc : B.card ≤ k*d) (hx : X ⊆ B-B)
    (hs : ∀ y ∈ X, Supply B P d y) (hl : N ≤ 2^l*k) :
    E X N ≤ ((l:ℝ)+1)*(l+2) * E B k + E P (l*N) := by
  have hsub : N • X ⊆ serialEnds B k l + (l*N) • P := by
    intro y hy
    obtain ⟨a,ha⟩ := mem_nsmul.mp hy
    have he : ∑ i, (a i).val = y := by simpa only [List.sum_ofFn] using ha
    have h := serial_list (x:=fun i => (a i).val) (I:=univ) (l:=l) hp hP hb hc
      (fun i _ => hx (a i).property) (fun i _ => hs _ (a i).property) (by simpa)
    rwa [card_univ,Fintype.card_fin,he] at h
  have hcard := (card_le_card hsub).trans (card_add_le.trans
    (Nat.mul_le_mul_right _ (serial_card B k l)))
  have h := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hz⟩))) (Nat.cast_le.mpr hcard)
  have h1 := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (Nonempty.nsmul (n:=k) ⟨0,hb⟩))
  have h2 := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (Nonempty.nsmul (n:=l*N) ⟨0,hP⟩))
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (pow_pos h1 _).ne' h2.ne',log_pow] at h
  push_cast at h
  exact h

/-- Choose the extra error letters across all lists before applying cancellation. -/
theorem Offers.serial {m b r : ℕ} (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd' : d ≤ B.card) (hc : B.card ≤ k*d)
    (hx : X ⊆ B-B) (hz : 0 ∈ X) (hr : 0 < r) (hlen : 2*N ≤ 2^b*r)
    (hl : N ≤ 2^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ (R.erase 0).card ≤ b*m ∧
      E X N ≤ ((l:ℝ)+1)*(l+2)*E B k + E P (l*N) + E R (5*(l*N)) + 2*E B r + log 2 := by
  obtain ⟨R,hR,hR',hsize,C,h0,hsub,hs,h⟩ := hm.preselect hb hx hr hlen
  have hz' : 0 ∈ P + 5 • R := by simpa using add_mem_add hP (zero_mem_nsmul (n:=5) hR)
  have hf (y) (hy : y ∈ C) : Supply B (P+5 • R) d y := by
    rcases hs y hy with rfl|hy'
    · exact Supply.loops hd' hz'
    · exact hy'
  have he' := serial_cost (by rw [neg_add,hp,← neg_nsmul,hR']) hz' hb h0 hc hsub hf hl
  have heP : E (P+5 • R) (l*N) ≤ E P (l*N)+E R (5*(l*N)) := by
    unfold E
    rw [nsmul_add,← mul_nsmul]
    exact log_add _ _
  have hc' : 0 < ((N • C).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,h0⟩))
  have hb' : 0 < ((r • B).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hb⟩))
  have hh := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hz⟩))) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,
    log_mul (by norm_num) (mul_pos hc' (pow_pos hb' 2)).ne',
    log_mul hc'.ne' (pow_pos hb' 2).ne',log_pow] at hh
  rw [Nat.cast_ofNat] at hh
  refine ⟨R,hR,hR',hsize,?_⟩
  unfold E at *
  linarith only [hh,he',heP]

end

end
end Green27.ShortProof.Color
