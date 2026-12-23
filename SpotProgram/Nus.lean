module
public import SpotProgram.Alphabet
@[expose] public section

namespace Spot.Chain
open Finset
open scoped Pointwise Classical
noncomputable section
variable {p m L i x y : ℕ}

lemma zero_low (p m L : ℕ) : 0 ∈ low p m L := mem_insert_self ..
lemma low_digit (hx : x ∈ low p m L) : x ∈ digits p m L := mem_union_left _ hx
lemma reflect_digit (hx : x ∈ low p m L) : jump p m 0 - x ∈ digits p m L :=
  mem_union_right _ (mem_image_of_mem _ hx)

lemma step_spec (h : x ∈ steps p m L) : 0 < x ∧ x ≤ jump p m 0 := by
  obtain ⟨i,_,rfl⟩ := mem_steps.mp h
  exact ⟨jump_pos ..,jump_le ..⟩

lemma residue_cancel (hx : x < p) (hy : y < p) (he : (x:ZMod p) = y) : x=y := by
  have := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt hx,ZMod.val_natCast_of_lt hy] at this

lemma residue_nz (hx : 0 < x) (hy : x < p) : (x:ZMod p) ≠ 0 := by
  intro h
  exact hx.ne' (residue_cancel hy (hx.trans hy) (by simpa using h))

namespace Scale
variable (s : Scale p m L)
include s

lemma low_mid (hx : x ∈ low p m L) (h₀ : x ≠ 0) (ht : x ≠ jump p m 0) :
    ∃ a ∈ low p m L, ∃ b ∈ low p m L, x+x=a+b ∧ a ≠ b := by
  obtain ⟨i,hi,rfl⟩ := mem_steps.mp ((mem_insert.mp hx).resolve_left h₀)
  clear hx h₀
  induction i with
  | zero => exact (ht rfl).elim
  | succ i ih =>
    by_cases he : jump p m (i+1) = jump p m i
    · rw [he] at ht ⊢
      exact ih (by omega) ht
    have a : jump p m i ∈ low p m L :=
      mem_insert_of_mem (mem_steps.mpr ⟨i,by omega,rfl⟩)
    have b : 1 ∈ low p m L := mem_insert_of_mem (mem_steps.mpr ⟨L,le_rfl,s.last⟩)
    have := jump_pos p m i
    rcases jump_step p m i with h|h
    · exact ⟨_,a,0,zero_low ..,by omega,by omega⟩
    exact ⟨_,a,1,b,by omega,by omega⟩

lemma middle (hx : x ∈ digits p m L) (h₀ : x ≠ 0) (ht : x ≠ jump p m 0) :
    Mid (reduce p (digits p m L)) (x:ZMod p) := by
  have ex : ∃ a ∈ digits p m L, ∃ b ∈ digits p m L, x+x=a+b ∧ a ≠ b := by
    rcases mem_union.mp hx with h|h
    · obtain ⟨a,ha,b,hb,e,ne⟩ := s.low_mid h h₀ ht
      exact ⟨a,low_digit ha,b,low_digit hb,e,ne⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨a,ha,b,hb,e,ne⟩ := s.low_mid hy (by omega) (by omega)
    have := low_le ha
    have := low_le hb
    have := low_le hy
    exact ⟨_,reflect_digit ha,_,reflect_digit hb,by omega,by omega⟩
  obtain ⟨a,ha,b,hb,eq,ne⟩ := ex
  have bound {z} (h : z ∈ digits p m L) : z < p := by
    have := digit_le h
    have := s.tiny
    omega
  refine ⟨_,cast_mem ha,_,cast_mem hb,by rw [← Nat.cast_add,← Nat.cast_add,eq],?_,?_,?_⟩
  · intro e
    have := residue_cancel (bound hx) (bound ha) e
    omega
  · intro e
    have := residue_cancel (bound hx) (bound hb) e
    omega
  exact fun h => ne (residue_cancel (bound ha) (bound hb) h)

lemma jump_nz {d : ZMod p} (hd : d ∈ reduce p (steps p m L)) : d ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := mem_reduce.mp hd
  have := step_spec hx
  have := s.tiny
  exact residue_nz (by omega) (by omega)

lemma pair_nz {d e : ZMod p} (hd : d ∈ reduce p (steps p m L))
    (he : e ∈ reduce p (steps p m L)) : d+e ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := mem_reduce.mp hd
  obtain ⟨y,hy,rfl⟩ := mem_reduce.mp he
  have := step_spec hx
  have := step_spec hy
  have := s.tiny
  rw [← Nat.cast_add]
  exact residue_nz (by omega) (by omega)

lemma bottom_edge : Edge (reduce p (path p m L)) (reduce p (digits p m L)) 0 := by
  refine ⟨reduce p (steps p m L),?_,fun _ hd _ he => s.pair_nz hd he,fun _ hb => s.prev hb⟩
  intro d hd
  refine ⟨s.jump_nz hd,?_⟩
  obtain ⟨x,hx,rfl⟩ := mem_reduce.mp hd
  rw [zero_add]
  exact cast_mem (low_digit (mem_insert_of_mem hx))

lemma top_edge : Edge (reduce p (path p m L)) (reduce p (digits p m L)) (jump p m 0 : ZMod p) := by
  refine ⟨-reduce p (steps p m L),?_,?_,?_⟩
  · intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_neg.mp hd
    refine ⟨neg_ne_zero.mpr (s.jump_nz hu),?_⟩
    obtain ⟨x,hx,rfl⟩ := mem_reduce.mp hu
    have hm := cast_mem (p:=p) (reflect_digit (show x ∈ low p m L from mem_insert_of_mem hx))
    rw [Nat.cast_sub (step_spec hx).2,sub_eq_add_neg] at hm
    exact hm
  · intro d hd e he
    obtain ⟨u,hu,rfl⟩ := mem_neg.mp hd
    obtain ⟨v,hv,rfl⟩ := mem_neg.mp he
    rw [← neg_add]
    exact neg_ne_zero.mpr (s.pair_nz hu hv)
  intro b hb
  obtain ⟨d,hd,h⟩ := s.next hb
  exact ⟨-d,neg_mem_neg hd,by simpa using h⟩

lemma nus : Green27.NoUniqueSums (alphabet p m L) := by
  apply tile_nus
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_reduce.mp hx
  by_cases h₀ : a = 0
  · rw [h₀,Nat.cast_zero]; exact Or.inr s.bottom_edge
  by_cases ht : a = jump p m 0
  · rw [ht]; exact Or.inr s.top_edge
  exact Or.inl (s.middle ha h₀ ht)

lemma two : 2 ≤ (alphabet p m L).card := by
  have hb := visit (p:=p) s.pos (Nat.zero_le (L+1))
  have h0 := cast_mem (p:=p) (low_digit (zero_low p m L))
  have h := add_mem_add (add_mem_add hb h0) h0
  change _ ∈ alphabet p m L at h
  obtain ⟨x,hx,y,_,e,ne⟩ := s.nus _ h _ h
  apply one_lt_card.mpr
  refine ⟨_,h,x,hx,?_⟩
  intro he
  rw [← he] at e
  exact ne (Or.inl ⟨he,add_left_cancel e⟩)

end Scale
end
end Spot.Chain
