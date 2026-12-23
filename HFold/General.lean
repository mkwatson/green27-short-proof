import SpotProgram.Statement
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Fintype.Card
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# h-fold sums: definitions and the class-splitting principle

`NoUniqueSumsH h A`: every h-multiset from `A` has a different h-multiset from `A`
with the same sum. `mh h p` is the least size, at least two, of such a set in `ZMod p`.

The abstract principle: let `S g` (g in a type of fewer than h classes) be finite sets,
all inside `C`, and `A` the union of the `S g + S g`. If a core `K` satisfies `K + C ⊆ A`
(through some class) and every `x ∈ C` has, for every forbidden value `f`, a relation
`3x = u + v + w` with `u, v ∈ K`, `w ∈ C`, `u ≠ x`, `u ≠ f`, then `A` has no unique h-sums.
-/

open scoped Pointwise
open Finset

namespace HFold

variable {G : Type*} [AddCommGroup G]

/-- Every h-multiset sum from `A` is also the sum of a different h-multiset from `A`. -/
def NoUniqueSumsH (h : ℕ) (A : Finset G) : Prop :=
  ∀ s : Multiset G, Multiset.card s = h → (∀ x ∈ s, x ∈ A) →
    ∃ t : Multiset G, Multiset.card t = h ∧ (∀ x ∈ t, x ∈ A) ∧ t.sum = s.sum ∧ t ≠ s

/-- Least size, at least two, of a set with no unique h-sums. -/
noncomputable def minimumH (h : ℕ) (G : Type*) [AddCommGroup G] : ℕ :=
  sInf {n : ℕ | ∃ A : Finset G, A.card = n ∧ 2 ≤ n ∧ NoUniqueSumsH h A}

/-- `m_h(p)`. -/
noncomputable def mh (h p : ℕ) : ℕ := minimumH h (ZMod p)

lemma minimumH_le {h : ℕ} {A : Finset G} (ha : 2 ≤ A.card) (hu : NoUniqueSumsH h A) :
    minimumH h G ≤ A.card :=
  Nat.sInf_le ⟨A, rfl, ha, hu⟩

/-- Replacing a pair by a different pair changes the multiset. -/
lemma cons_cons_ne {a b c d : G} (r : Multiset G)
    (hn : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) :
    c ::ₘ d ::ₘ r ≠ a ::ₘ b ::ₘ r := by
  intro e
  have e2 : c ::ₘ d ::ₘ (0 : Multiset G) = a ::ₘ b ::ₘ 0 := by
    have : (c ::ₘ d ::ₘ (0 : Multiset G)) + r = (a ::ₘ b ::ₘ 0) + r := by
      simpa [Multiset.cons_add] using e
    exact add_right_cancel this
  have hc : c ∈ a ::ₘ b ::ₘ (0 : Multiset G) := by rw [← e2]; simp
  simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hc
  rcases hc with rfl | rfl
  · have h' := (Multiset.cons_inj_right c).mp e2
    simp only [Multiset.cons_zero, Multiset.singleton_inj] at h'
    exact hn (Or.inl ⟨rfl, h'.symm⟩)
  · have ha : a ∈ c ::ₘ d ::ₘ (0 : Multiset G) := by rw [e2]; simp
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at ha
    rcases ha with rfl | rfl
    · have h' := (Multiset.cons_inj_right a).mp e2
      simp only [Multiset.cons_zero, Multiset.singleton_inj] at h'
      exact hn (Or.inl ⟨rfl, h'.symm⟩)
    · exact hn (Or.inr ⟨rfl, rfl⟩)

/-- For h = 2 the new notion is exactly Li's `NoUniqueSums`. -/
theorem noUniqueSumsH_two_iff [DecidableEq G] (A : Finset G) :
    NoUniqueSumsH 2 A ↔ Green27.NoUniqueSums A := by
  constructor
  · intro hA a ha b hb
    obtain ⟨t, ht, htA, hts, hne⟩ := hA {a, b} (by simp) (by simp [ha, hb])
    obtain ⟨c, d, rfl⟩ := Multiset.card_eq_two.mp ht
    refine ⟨c, htA c (by simp), d, htA d (by simp), by simpa using hts.symm, ?_⟩
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hne rfl
    · exact hne (Multiset.pair_comm _ _)
  · intro hA s hs hsA
    obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hs
    obtain ⟨c, hc, d, hd, he, hn⟩ := hA a (hsA a (by simp)) b (hsA b (by simp))
    refine ⟨{c, d}, by simp, by simp [hc, hd], by simpa using he.symm, ?_⟩
    have := cons_cons_ne (0 : Multiset G) hn
    simpa using this

/-- Pigeonhole for multisets: more elements than classes forces two elements
(possibly equal values) in one class. -/
lemma exists_pair_same_class [DecidableEq G] {ι : Type*} [Fintype ι] (f : G → ι)
    (s : Multiset G) (hs : Fintype.card ι < Multiset.card s) :
    ∃ y y' r, s = y ::ₘ y' ::ₘ r ∧ f y = f y' := by
  by_cases hnd : s.Nodup
  · obtain ⟨y, hy, y', hy', hne, he⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (t := (Finset.univ : Finset ι))
        (s := s.toFinset) (f := f)
        (by rwa [Multiset.toFinset_card_of_nodup hnd, Finset.card_univ])
        (fun a _ => Finset.mem_coe.mpr (Finset.mem_univ (f a)))
    rw [Multiset.mem_toFinset] at hy hy'
    refine ⟨y, y', (s.erase y).erase y', ?_, he⟩
    rw [Multiset.cons_erase ((Multiset.mem_erase_of_ne (Ne.symm hne)).mpr hy'),
      Multiset.cons_erase hy]
  · rw [Multiset.nodup_iff_ne_cons_cons] at hnd
    push Not at hnd
    obtain ⟨a, t, rfl⟩ := hnd
    exact ⟨a, a, t, rfl, rfl⟩

/-- Regroup a pair of sums, using a triple substitution when both cross pairings coincide. -/
theorem pairing_transfer_rel [DecidableEq G] {S A : Finset G} (hS : S + S ⊆ A)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∃ u v w : G,
      x+x+x = u+v+w ∧ u ≠ x ∧ u+y ≠ x+x ∧ u+y ∈ A ∧ v+w ∈ A) :
    ∀ s ∈ S + S, ∀ t ∈ S + S, ∃ c ∈ A, ∃ d ∈ A, s + t = c + d ∧
      ¬ ((s = c ∧ t = d) ∨ (s = d ∧ t = c)) := by
  let New (s t : G) : Prop :=
    ∃ c ∈ A, ∃ d ∈ A, s+t=c+d ∧ ¬ ((s = c ∧ t = d) ∨ (s = d ∧ t = c))
  have swap {s t : G} : New s t → New t s := by
    rintro ⟨c,hc,d,hd,e,ne⟩
    exact ⟨c,hc,d,hd,(add_comm t s).trans e,by tauto⟩
  have triple {x y : G} (hx : x ∈ S) (hy : y ∈ S) : New (x+x) (x+y) := by
    obtain ⟨u,v,w,e,ne₁,ne₂,hu,hv⟩ := h x hx y hy
    refine ⟨u+y,hu,v+w,hv,?_,?_⟩
    · calc
        (x+x)+(x+y) = (x+x+x)+y := by abel
        _ = (u+y)+(v+w) := by rw [e]; abel
    · rintro (⟨p,_⟩ | ⟨_,p⟩)
      · exact ne₂ p.symm
      · exact ne₁ (add_right_cancel p).symm
  intro s hs t ht
  obtain ⟨a,ha,b,hb,es⟩ := mem_add.mp hs
  obtain ⟨c,hc,d,hd,et⟩ := mem_add.mp ht
  rw [← es, ← et]
  have alternatives {u v : G} (hu : u ∈ S+S) (hv : v ∈ S+S) (e : a+b+(c+d) = u+v)
      (ne : ¬ ((a+b = u ∧ c+d = v) ∨ (a+b = v ∧ c+d = u))) :
      New (a+b) (c+d) := ⟨u,hS hu,v,hS hv,e,ne⟩
  have first : New (a+b) (c+d) ∨ b = c ∨ a = d := by
    by_cases e : (a+b = a+c ∧ c+d = b+d) ∨ (a+b = b+d ∧ c+d = a+c)
    · right
      rcases e with ⟨eq,_⟩ | ⟨eq,_⟩
      · exact Or.inl (add_left_cancel eq)
      · exact Or.inr (add_right_cancel (eq.trans (add_comm b d)))
    · exact Or.inl (alternatives (add_mem_add ha hc) (add_mem_add hb hd) (by abel) e)
  have second : New (a+b) (c+d) ∨ b = d ∨ a = c := by
    by_cases e : (a+b = a+d ∧ c+d = b+c) ∨ (a+b = b+c ∧ c+d = a+d)
    · right
      rcases e with ⟨eq,_⟩ | ⟨eq,_⟩
      · exact Or.inl (add_left_cancel eq)
      · exact Or.inr (add_right_cancel (eq.trans (add_comm b c)))
    · exact Or.inl (alternatives (add_mem_add ha hd) (add_mem_add hb hc) (by abel) e)
  change New (a+b) (c+d)
  rcases first with won | b_eq_c | a_eq_d
  · exact won
  · rcases second with won | b_eq_d | a_eq_c
    · exact won
    · rw [← b_eq_c, ← b_eq_d, add_comm a b]
      exact swap (triple hb ha)
    · rw [b_eq_c, a_eq_c]
      exact triple hc hd
  · rcases second with won | b_eq_d | a_eq_c
    · exact won
    · rw [a_eq_d, b_eq_d, add_comm c d]
      exact triple hd hc
    · rw [← a_eq_d, ← a_eq_c]
      exact swap (triple ha hb)

/-- `x` has a relation `3x = u + v + w` with `u, v` in the core `K`, `w ∈ C`,
`u ≠ x`, avoiding any one forbidden value of `u`. -/
def Good (K C : Finset G) (x : G) : Prop :=
  ∀ f : G, ∃ u ∈ K, ∃ v ∈ K, ∃ w ∈ C, x + x + x = u + v + w ∧ u ≠ x ∧ u ≠ f

/-- The class-splitting principle. With fewer than `h` classes sharing a good core,
the union of the class sumsets has no unique h-sums. -/
theorem classes_noUniqueSumsH [DecidableEq G] {ι : Type*} [Fintype ι] [Nonempty ι]
    {h : ℕ} (hι : Fintype.card ι < h) (S : ι → Finset G) (K C : Finset G)
    (hSC : ∀ g, S g ⊆ C)
    (hKC : ∀ v ∈ K, ∀ w ∈ C, ∃ g, v + w ∈ S g + S g)
    (hgood : ∀ x ∈ C, Good K C x) :
    NoUniqueSumsH h (Finset.univ.biUnion fun g => S g + S g) := by
  classical
  set A := Finset.univ.biUnion fun g => S g + S g with hAdef
  have memA : ∀ {z : G} (g : ι), z ∈ S g + S g → z ∈ A := fun g hz =>
    Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hz⟩
  intro s hs hsA
  let f : G → ι := fun y =>
    if hy : ∃ g, y ∈ S g + S g then hy.choose else Classical.arbitrary ι
  have hf : ∀ y ∈ A, y ∈ S (f y) + S (f y) := by
    intro y hy
    obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.mp hy
    have hex : ∃ g, y ∈ S g + S g := ⟨g, hg⟩
    simp only [f, dif_pos hex]
    exact hex.choose_spec
  obtain ⟨y, y', r, rfl, hyy⟩ := exists_pair_same_class f s (by omega)
  have hy : y ∈ A := hsA y (by simp)
  have hy' : y' ∈ A := hsA y' (by simp)
  have hr : ∀ z ∈ r, z ∈ A := fun z hz => hsA z (by simp [hz])
  set g := f y
  have hyS : y ∈ S g + S g := hf y hy
  have hy'S : y' ∈ S g + S g := by rw [show g = f y' from hyy]; exact hf y' hy'
  have step := pairing_transfer_rel (S := S g) (A := A)
    (Finset.subset_biUnion_of_mem (fun g => S g + S g) (Finset.mem_univ g)) (by
      intro x hx z hz
      obtain ⟨u, hu, v, hv, w, hw, he, hux, huf⟩ := hgood x (hSC g hx) (x + x - z)
      obtain ⟨g₁, hg₁⟩ := hKC u hu z (hSC g hz)
      obtain ⟨g₂, hg₂⟩ := hKC v hv w hw
      exact ⟨u, v, w, he, hux, fun e => huf (eq_sub_of_add_eq e), memA g₁ hg₁, memA g₂ hg₂⟩)
  obtain ⟨c, hc, d, hd, hsum, hn⟩ := step y hyS y' hy'S
  refine ⟨c ::ₘ d ::ₘ r, by simpa using hs, ?_, ?_, cons_cons_ne r hn⟩
  · intro z hz
    simp only [Multiset.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact hc
    · exact hd
    · exact hr z hz
  · simp only [Multiset.sum_cons]
    rw [← add_assoc, ← add_assoc, hsum]

end HFold
