module
public import SpotProgram.ChainBridge
public import SpotProgram.Tile
@[expose] public section

namespace Spot.Chain
open Finset
open scoped Pointwise Classical
noncomputable section

def steps (p m L : ℕ) := (range (L+1)).image (jump p m)
def low (p m L : ℕ) := insert 0 (steps p m L)
def digits (p m L : ℕ) :=
  low p m L ∪ (low p m L).image (fun x => jump p m 0 - x)
def path (p m L : ℕ) :=
  (range m).biUnion fun t => (range (L+2)).image (site p m t)

def reduce (p : ℕ) (D : Finset ℕ) : Finset (ZMod p) := D.image Nat.cast
def alphabet (p m L : ℕ) :=
  reduce p (path p m L) + reduce p (digits p m L) + reduce p (digits p m L)

variable {p m L t i x : ℕ}

lemma card_alphabet (p m L : ℕ) :
    (alphabet p m L).card ≤ 4*m*(L+2)^3 := by
  have h1 : (low p m L).card ≤ L+2 := by
    unfold low
    apply (card_insert_le ..).trans
    exact Nat.add_le_add_right (card_image_le.trans (card_range _).le) 1
  have h2 : (digits p m L).card ≤ 2*(L+2) := by
    unfold digits
    apply (card_union_le ..).trans
    have := card_image_le (s:=low p m L) (f:=fun x => jump p m 0 - x)
    omega
  have h3 : (path p m L).card ≤ m*(L+2) := by
    unfold path
    simpa only [card_range] using card_biUnion_le_card_mul (range m)
      (fun t => (range (L+2)).image (site p m t)) (L+2)
      (fun _ _ => card_image_le.trans (card_range _).le)
  have h4 : (reduce p (path p m L)).card ≤ m*(L+2) := card_image_le.trans h3
  have h5 : (reduce p (digits p m L)).card ≤ 2*(L+2) := card_image_le.trans h2
  unfold alphabet
  apply card_add_le.trans
  refine (Nat.mul_le_mul (card_add_le.trans (Nat.mul_le_mul h4 h5)) h5).trans ?_
  exact le_of_eq (by ring)

lemma mem_reduce {z : ZMod p} {S : Finset ℕ} :
    z ∈ reduce p S ↔ ∃ y ∈ S, (y : ZMod p) = z := mem_image

lemma cast_mem {S : Finset ℕ} (h : x ∈ S) : (x:ZMod p) ∈ reduce p S :=
  mem_image_of_mem _ h

lemma mem_steps : x ∈ steps p m L ↔ ∃ i ≤ L, jump p m i = x := by
  simp [steps]

lemma low_le (hx : x ∈ low p m L) : x ≤ jump p m 0 := by
  rcases mem_insert.mp hx with rfl|h
  · exact Nat.zero_le _
  obtain ⟨i,_,rfl⟩ := mem_steps.mp h
  exact jump_le ..

lemma digit_le (hx : x ∈ digits p m L) : x ≤ jump p m 0 := by
  rcases mem_union.mp hx with h|h
  · exact low_le h
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  omega

lemma mem_path : x ∈ path p m L ↔
    ∃ t < m, ∃ i ≤ L+1, site p m t i = x := by
  simp [path,Nat.lt_succ_iff]

lemma visit (ht : t < m) (hi : i ≤ L+1) :
    (site p m t i : ZMod p) ∈ reduce p (path p m L) :=
  cast_mem (mem_path.mpr ⟨t,ht,i,hi,rfl⟩)

lemma move (hi : i ≤ L) : (jump p m i : ZMod p) ∈ reduce p (steps p m L) :=
  cast_mem (mem_steps.mpr ⟨i,hi,rfl⟩)

lemma prev_site (ht : t < m) (hi : i ≤ L+1) :
    site p m t i = node p m t ∨
    ∃ d ∈ reduce p (steps p m L), (site p m t i : ZMod p)-d ∈ reduce p (path p m L) := by
  induction i with
  | zero => exact Or.inl rfl
  | succ i ih =>
    rcases site_step p m t i with he|he
    · rw [he]; exact ih (by omega)
    right
    refine ⟨_,move (p:=p) (m:=m) (i:=i) (by omega : i ≤ L),?_⟩
    rw [he,Nat.cast_add,add_sub_cancel_right]
    exact visit ht (by omega)

namespace Scale
variable (s : Scale p m L)
include s

lemma next_site (ht : t < m) (hi : i ≤ L+1) :
    site p m t i = node p m (t+1) ∨
    ∃ d ∈ reduce p (steps p m L), (site p m t i : ZMod p)+d ∈ reduce p (path p m L) := by
  induction hi using Nat.decreasingInduction with
  | self => exact Or.inl (s.finish t)
  | of_succ i hi ih =>
    rcases site_step p m t i with he|he
    · rw [he] at ih; exact ih
    right
    refine ⟨_,move (p:=p) (m:=m) (i:=i) (by omega : i ≤ L),?_⟩
    rw [← Nat.cast_add,← he]
    exact visit ht hi

lemma prev_node (ht : t < m) :
    ∃ d ∈ reduce p (steps p m L), (node p m t : ZMod p)-d ∈ reduce p (path p m L) := by
  have wrap : ∃ u < m, (node p m (u+1) : ZMod p) = node p m t := by
    cases t with
    | zero =>
      have hm := s.pos
      refine ⟨m-1,by omega,?_⟩
      rw [Nat.sub_add_cancel hm,s.end_node,node_zero,ZMod.natCast_self,Nat.cast_zero]
    | succ t => exact ⟨t,by omega,rfl⟩
  obtain ⟨u,hu,he⟩ := wrap
  rw [← he,← s.finish u]
  exact (prev_site hu le_rfl).resolve_left (by rw [s.finish]; exact (s.node_gap u).1.ne')

lemma prev {z : ZMod p} (hz : z ∈ reduce p (path p m L)) :
    ∃ d ∈ reduce p (steps p m L), z-d ∈ reduce p (path p m L) := by
  obtain ⟨x,hx,rfl⟩ := mem_reduce.mp hz
  obtain ⟨t,ht,i,hi,rfl⟩ := mem_path.mp hx
  rcases prev_site (p:=p) ht hi with he|h
  · rw [he]; exact s.prev_node ht
  exact h

lemma next {z : ZMod p} (hz : z ∈ reduce p (path p m L)) :
    ∃ d ∈ reduce p (steps p m L), z+d ∈ reduce p (path p m L) := by
  obtain ⟨x,hx,rfl⟩ := mem_reduce.mp hz
  obtain ⟨t,ht,i,hi,rfl⟩ := mem_path.mp hx
  rcases s.next_site ht hi with he|h
  · have wrap : ∃ u < m, (node p m (t+1) : ZMod p) = node p m u := by
      by_cases h : t+1 = m
      · refine ⟨0,s.pos,?_⟩
        rw [h,s.end_node,node_zero,ZMod.natCast_self,Nat.cast_zero]
      exact ⟨t+1,by omega,rfl⟩
    obtain ⟨u,hu,h⟩ := wrap
    rw [he,h]
    exact (s.next_site (i:=0) hu (Nat.zero_le _)).resolve_left (s.node_gap u).1.ne
  exact h

end Scale
end
end Spot.Chain
