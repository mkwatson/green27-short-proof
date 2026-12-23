module

public import SpotProgram.Thick

@[expose] public section

/-!
# Free columns inside a frame

Fill horizontal lines through a seed, then a freely prescribed collection
of vertical lines. Doubling each line in the filling direction protects
the old endpoints. All added interior points have both neighbours.
-/
namespace Spot.Inverse.Frame
open Green27 Finset Blueprint.Boundary
open scoped Pointwise Classical
noncomputable section
variable {p N L : ℕ} {A B C I : Finset (ZMod p)} {x y d : ZMod p}

def step (d : ZMod p) : Finset (ZMod p) := {0,d}

lemma keep (d : ZMod p) (hx : x ∈ A) : x ∈ A + step d := by
  simpa using add_mem_add hx (show (0 : ZMod p) ∈ step d by simp [step])

lemma move (d : ZMod p) (hx : x ∈ A) : x+d ∈ A + step d :=
  add_mem_add hx (by simp [step])

lemma split (h : x ∈ A + step d) : x ∈ A ∨ x-d ∈ A := by
  obtain ⟨a,ha,z,hz,rfl⟩ := mem_add.mp h
  rcases (show z=0 ∨ z=d by simpa [step] using hz) with rfl|rfl <;> simp [ha]

lemma add_layer (h₂ : ∀ u v : ZMod p, u+u=v+v → u=v) (hd : d ≠ 0)
    (hb : NoUniqueSums B) (hs : B ⊆ C)
    (hc : ∀ x ∈ C, x ∉ B → x+d ∈ C ∧ x-d ∈ C) : NoUniqueSums (C + step d) := by
  let W := B + step d
  let V := C + step d
  have sub : W ⊆ V := add_subset_add hs (Subset.refl _)
  have both (x) (hx : x ∈ V) (hn : x ∉ W) : x+d ∈ V ∧ x-d ∈ V := by
    rcases split hx with h|h
    · exact ⟨move d h,keep d (hc x h (fun e => hn (keep d e))).2⟩
    have hw : x-d ∉ B := fun e => hn (by simpa using move d e)
    exact ⟨move d (by simpa using (hc _ h hw).1),keep d h⟩
  let alt (x y : ZMod p) := ∃ u ∈ V, ∃ v ∈ V, x+y=u+v ∧
    ¬ ((x=u ∧ y=v) ∨ (x=v ∧ y=u))
  have extra (x) (hx : x ∈ V) (hn : x ∉ W) (y) (hy : y ∈ V) : alt x y := by
    obtain ⟨h₁,h₂'⟩ := both x hx hn
    have left (h : y+d ∈ V) (e : x ≠ y+d) : alt x y :=
      ⟨_,h₂',_,h,by abel,by
        rintro (h|h)
        · exact hd (by simpa using (congrArg (fun w => w-y) h.2.symm))
        exact e h.1⟩
    have right (h : y-d ∈ V) (e : x ≠ y-d) : alt x y :=
      ⟨_,h₁,_,h,by abel,by
        rintro (h|h)
        · exact hd (by simpa using (congrArg (fun w => w-x) h.1.symm))
        exact e h.1⟩
    by_cases hw : y ∈ W
    · rcases split hw with h|h
      · exact left (sub (move d h)) (fun e => hn (e.symm ▸ move d h))
      exact right (sub (keep d h)) (fun e => hn (e.symm ▸ keep d h))
    obtain ⟨hp,hm⟩ := both y hy hw
    by_cases he : x=y+d
    · apply right hm
      intro hh
      have : d+d=0+0 := by
        calc
          _ = (y+d)-(y-d) := by abel
          _ = _ := by rw [← he,← hh]; simp
      exact hd (h₂ _ _ this)
    exact left hp he
  intro x hx y hy
  by_cases h : x ∈ W
  · by_cases h' : y ∈ W
    · obtain ⟨u,hu,v,hv,e,hn⟩ := thick h₂ hb (step d) _ h _ h'
      exact ⟨_,sub hu,_,sub hv,e,hn⟩
    obtain ⟨u,hu,v,hv,e,hn⟩ := extra y hy h' x hx
    exact ⟨u,hu,v,hv,(add_comm _ _).trans e,by tauto⟩
  exact extra x hx h y hy

def line (N : ℕ) (d : ZMod p) := (range N).image fun i : ℕ => (i : ZMod p)*d

lemma line_mem {i : ℕ} (hi : i < N) (d : ZMod p) : (i : ZMod p)*d ∈ line N d :=
  mem_image.mpr ⟨_,mem_range.mpr hi,rfl⟩

def laid (B : Finset (ZMod p)) (d : ZMod p) (I : Finset (ZMod p)) (N : ℕ) :=
  ((B + step (((N-1:ℕ) : ZMod p)*d)) ∪ (I + line N d)) + step d

lemma laid_size (B : Finset (ZMod p)) (d : ZMod p) (I : Finset (ZMod p)) (N : ℕ) :
    (laid B d I N).card ≤ 4*B.card + 2*(I.card*N) := by
  let t := ((N-1:ℕ) : ZMod p)*d
  let W := B + step t
  have hl : (line N d).card ≤ N := card_image_le.trans (card_range _).le
  have st (a : ZMod p) : (step a).card ≤ 2 := card_le_two
  have h₁ : W.card ≤ B.card*2 := card_add_le.trans (Nat.mul_le_mul_left _ (st _))
  have h₂' : (I + line N d).card ≤ I.card*N := card_add_le.trans (Nat.mul_le_mul_left _ hl)
  exact card_add_le.trans ((Nat.mul_le_mul ((card_union_le _ _).trans
    (Nat.add_le_add h₁ h₂')) (st d)).trans_eq (by ring))

lemma fill (h₂ : ∀ u v : ZMod p, u+u=v+v → u=v) (hd : d ≠ 0)
    (hb : NoUniqueSums B) (hi : I ⊆ B) (N : ℕ) :
    ∃ V : Finset (ZMod p), NoUniqueSums V ∧ B ⊆ V ∧ I + line N d ⊆ V ∧
      V.card ≤ 4*B.card + 2*(I.card*N) ∧ V = laid B d I N := by
  let t := ((N-1:ℕ) : ZMod p)*d
  let W := B + step t
  let C := W ∪ (I + line N d)
  refine ⟨C + step d,add_layer h₂ hd (thick h₂ hb _) subset_union_left ?_,
    fun _ h => keep _ (mem_union_left _ (keep t h)),
    fun _ h => keep _ (mem_union_right _ h),laid_size _ _ _ _,rfl⟩
  · intro x hx hw
    obtain ⟨z,hz,a,ha,rfl⟩ := mem_add.mp ((mem_union.mp hx).resolve_left hw)
    obtain ⟨i,hi',rfl⟩ := mem_image.mp ha
    have h := mem_range.mp hi'
    have h₀ : i ≠ 0 := by
      rintro rfl
      exact hw (by simpa using keep t (hi hz))
    have h₁ : i ≠ N-1 := by
      rintro rfl
      exact hw (move t (hi hz))
    have he : ((i-1:ℕ) : ZMod p) = i-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
    constructor
    · apply mem_union_right
      convert add_mem_add hz (line_mem (by omega : i+1 < N) d) using 1
      push_cast
      ring
    apply mem_union_right
    convert add_mem_add hz (line_mem (by omega : i-1 < N) d) using 1
    rw [he]; ring

def made (B : Finset (ZMod p)) (I : Finset (Fin N)) (L : ℕ) :=
  laid (laid B 1 {0} N) (N:ZMod p) (I.image fun i => (i.val : ZMod p)) L

/-- A freely chosen collection of columns, with a cost linear in the
width of the frame and in the number of chosen grid points. -/
theorem frame (h₂ : ∀ u v : ZMod p, u+u=v+v → u=v)
    (hb : NoUniqueSums B) (hz : 0 ∈ B) (hN : 0 < N) (hp : N < p)
    (I : Finset (Fin N)) (L : ℕ) :
    ∃ A : Finset (ZMod p), NoUniqueSums A ∧ 0 ∈ A ∧
      A.card ≤ 16*B.card + 8*N + 2*(I.card*L) ∧
      (∀ i ∈ I, ∀ j : Fin L, ((i.val + j.val*N : ℕ) : ZMod p) ∈ A) ∧ A = made B I L := by
  have hd : (N : ZMod p) ≠ 0 := fun h =>
    (Nat.not_dvd_of_pos_of_lt hN hp) ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have ho : (1 : ZMod p) ≠ 0 := fun h => hd (by rw [← mul_one (N:ZMod p),h,mul_zero])
  obtain ⟨W,hw,hW,hs,hc,eqW⟩ := fill h₂ ho hb (singleton_subset_iff.mpr hz) N
  rw [card_singleton] at hc
  have hh (i : ℕ) (hi : i < N) : (i : ZMod p) ∈ W := hs (by
    simpa using add_mem_add (mem_singleton_self (0:ZMod p)) (line_mem hi 1))
  let J := I.image fun i => (i.val : ZMod p)
  have hj : J ⊆ W := image_subset_iff.mpr (fun i _ => hh i.val i.isLt)
  obtain ⟨A,ha,hA,hs',hc',eqA⟩ := fill h₂ hd hw hj L
  refine ⟨A,ha,hA (hW hz),?_,?_,by rw [eqA,eqW]; rfl⟩
  · exact hc'.trans ((Nat.add_le_add (Nat.mul_le_mul_left 4 hc)
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right L (show J.card ≤ I.card from card_image_le)))).trans_eq
        (by ring))
  intro i hi j
  apply hs'
  push_cast
  exact add_mem_add (mem_image_of_mem (fun i : Fin N => (i.val : ZMod p)) hi)
    (line_mem j.isLt _)

end
end Spot.Inverse.Frame
