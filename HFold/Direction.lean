import HFold.Insertion
import HFold.Spread
import HFold.DenseBlocks

/-! From high-degree indices to directed steps with a common state law. -/
open Finset Green27.Walk
namespace HFold
noncomputable section

variable {W ι G : Type*} [Fintype W] [Fintype ι] [DecidableEq ι]
    [AddCommGroup G] {k C r : ℕ}

def word (s : Multiset ι) (e : s.card = r) : Fin r → ι :=
  fun i => s.toList.get (i.cast (by simp [e]))

lemma word_spec (s : Multiset ι) (e : s.card = r) :
    (↑(List.ofFn (word s e)) : Multiset ι) = s := by
  have he : ∀ (r : ℕ) (l : List ι) (d : l.length = r), List.ofFn (fun i : Fin r =>
      l.get (i.cast d.symm)) = l := by
    intro r l d
    subst r
    exact List.ofFn_get l
  unfold word
  rw [he r s.toList (by simp [e]),Multiset.coe_toList]

lemma words (s : W → Multiset ι) (e : ∀ w, (s w).card = r) (h : Twice s) :
    ∃ a : W → Fin r → ι, Twice a ∧ ∀ w, (↑(List.ofFn (a w)) : Multiset ι) = s w := by
  let a (w : W) := word (s w) (e w)
  have eq (w) : (↑(List.ofFn (a w)) : Multiset ι) = s w := word_spec _ _
  refine ⟨a,fun u v w h1 h2 => h u v w ?_ ?_,eq⟩
  · rw [← eq u,← eq v,h1]
  · rw [← eq u,← eq w,h2]

lemma word_value (v : ι → G) (a : Fin r → ι) :
    (∑ j, v (a j)) = Table.total v (↑(List.ofFn a)) := by
  simp [Table.total,List.map_ofFn,List.sum_ofFn,Function.comp_def]

lemma pad_value (v : ι → G) (z : ι) (a : W → Fin r → ι) (w : W) :
    (∑ j, v (pad z a w j)) = v z + ∑ j, v (a w j) := by
  simp [Fin.sum_univ_succ,pad]

def price (r C : ℕ) : ℝ := 2 * (2^(r+1) * ((2:ℝ)^(r+1) * (2*C)))

variable [Nonempty ι] [NeZero k]

def Step (v : ι → G) (z : ι) (E : Set G) (k r C : ℕ) [NeZero k] (δ : G) :=
  Nonempty (Insertion (Many.lists (Fin (r+1)) k (background (flat ι) z))
    (Many.value v) E δ (price r C))

lemma padded {a : W → Fin r → ι} [Nonempty W] (z : ι) (ha : Regular a k (2*C)) :
    Many.Spread (flat W) (background (flat ι) z) (pad z a) k (2^(r+1) * (2*(C:ℝ))) := by
  have h := change_law _ _ z _ ha.spread
  have hp := pad_spread (flat W) (flat ι) z a (NeZero.pos k) (C := (2:ℝ)^r * ↑(2*C)) (by positivity) h
  rw [pow_succ,mul_right_comm]
  push_cast at hp
  convert hp using 1
  ring

lemma heavy_step (v : ι → G) (z : ι) (E : Set G) (δ : G)
    (X Y : W → Multiset ι) (hx : ∀ w, (X w).card = r) (hy : ∀ w, (Y w).card = r)
    (tx : Twice X) (ty : Twice Y) (hc : 1 ≤ C)
    (hw : Fintype.card ι ^ r ≤ C * k * Fintype.card W)
    (he : ∀ w, δ - (Table.total v (Y w) - Table.total v (X w)) ∈ E) :
    Step v z E k r C δ := by
  have : Nonempty W := Fintype.card_pos_iff.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos Fintype.card_pos r) hw))
  obtain ⟨a,ta,ea⟩ := words X hx tx
  obtain ⟨b,tb,eb⟩ := words Y hy ty
  apply Many.insertion v E δ (padded z (regular_heavy _ ta hc hw))
    (padded z (regular_heavy _ tb hc hw))
  intro w
  rw [pad_value,pad_value,add_sub_add_left_eq_sub,word_value,word_value,ea,eb]
  exact he w

/-- An output of high frequency can be removed. Otherwise the target is
the zero block. The two branches use exactly the same state space and law. -/
theorem direction (v : ι → G) (z i : ι) (hne : i ≠ z) (E : Set G)
    (X Y : W → Multiset ι) (hx : ∀ w, (X w).card = r) (hy : ∀ w, (Y w).card = r+1)
    (tx : Twice X) (ty : Twice Y) (away : ∀ w, i ∉ Y w) (hc : 1 ≤ C)
    (hw : Fintype.card ι ^ r ≤ C * Fintype.card W)
    (hk : Fintype.card ι ≤ k^2)
    (he : ∀ w, v i + Table.total v (X w) - Table.total v (Y w) ∈ E) :
    ∃ u, i ≠ u ∧ Step v z E k r C (v i - v u) := by
  have : Nonempty W := Fintype.card_pos_iff.mp
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_le (pow_pos Fintype.card_pos r) hw))
  let U (u : ι) := univ.filter fun w => u ∈ Y w
  by_cases frequent : ∃ u, Fintype.card ι ^ r ≤ k * (U u).card
  · obtain ⟨u,hu⟩ := frequent
    have mem (w : U u) := (mem_filter.mp w.property).2
    have hp : 0 < (U u).card := Nat.pos_of_mul_pos_left
      (lt_of_lt_of_le (pow_pos Fintype.card_pos r) hu)
    obtain ⟨w,hw'⟩ := card_pos.mp hp
    refine ⟨u,fun e => away w (e.symm ▸ mem ⟨w,hw'⟩),?_⟩
    let A (w : U u) := X w.val
    let B (w : U u) := (Y w.val).erase u
    have key (w : U u) : u ::ₘ B w = Y w.val := Multiset.cons_erase (mem w)
    have eq {a b : U u} (h : B a = B b) : Y a.val = Y b.val := by rw [← key a,← key b,h]
    apply heavy_step v z E _ A B (fun a => hx a.val)
      (fun a => by simp [B,Multiset.card_erase_of_mem (mem a),hy]) _ _ hc
    · rw [Fintype.card_coe,mul_assoc]
      exact hu.trans (Nat.le_mul_of_pos_left _ hc)
    · intro a
      have h := he a.val
      rw [← key a,show Table.total v (u ::ₘ B a) = v u + Table.total v (B a) by simp [Table.total]] at h
      unfold A
      convert h using 1
      abel
    · intro a b c h g
      exact (tx a.val b.val c.val h g).imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
    · intro a b c h g
      exact (ty a.val b.val c.val (eq h) (eq g)).imp Subtype.ext (Or.imp Subtype.ext Subtype.ext)
  · refine ⟨z,hne,?_⟩
    obtain ⟨a,ta,ea⟩ := words X hx tx
    obtain ⟨b,tb,eb⟩ := words Y hy ty
    have low (u : ι) : k * (univ.filter fun w => ∃ j, b w j = u).card ≤ Fintype.card ι ^ r := by
      apply le_trans _ (le_of_not_ge (fun h => frequent ⟨u,h⟩) : k * (U u).card ≤ _)
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro w h
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← eb]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr (mem_filter.mp h).2)
    have y := change_law _ _ z _ (regular_light b tb hc hw hk low).spread
    push_cast at y
    have x := padded z (regular_heavy _ ta hc
      (hw.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (NeZero.pos k)))))
    apply Many.insertion v E _ x y
    intro w
    rw [pad_value,word_value,word_value,ea,eb]
    convert he w using 1
    abel

end
end HFold
