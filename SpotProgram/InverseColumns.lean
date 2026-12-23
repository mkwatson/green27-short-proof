module

public import SpotProgram.InverseWords
public import SpotProgram.InverseFrame

@[expose] public section

/-!
# Many uncovered grid points for every small external base
-/
namespace Spot.Inverse.Frame
open Finset Green27
open scoped Pointwise Classical
noncomputable section
variable {p Q h s N L r T : ℕ}

def cell (Q : ℕ) (i : Fin N) (j : Fin L) : ZMod Q := ((i.val+j.val*N : ℕ) : ZMod Q)

lemma inside (i : Fin N) (j : Fin L) : i.val+j.val*N < N*L := by
  calc
    _ < N+j.val*N := Nat.add_lt_add_right i.isLt _
    _ = N*(j.val+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ j.isLt

lemma count (hq : N*L ≤ Q) (D : Finset (ZMod Q)) (I : Finset (Fin N))
    (J : Fin N → Finset (Fin L)) (hm : ∀ i ∈ I, ∀ j ∈ J i, cell Q i j ∈ D) :
    ∑ i ∈ I, (J i).card ≤ D.card := by
  rw [← card_sigma]
  refine card_le_card_of_injOn (fun w : Σ _ : Fin N, Fin L => cell Q w.1 w.2) ?_ ?_
  · intro w hw
    exact hm w.1 (mem_sigma.mp hw).1 w.2 (mem_sigma.mp hw).2
  rintro ⟨i,j⟩ _ ⟨a,b⟩ _ he
  have h := congrArg ZMod.val he
  change (cell Q i j).val = (cell Q a b).val at h
  rw [cell,cell,ZMod.val_natCast_of_lt ((inside i j).trans_le hq),
    ZMod.val_natCast_of_lt ((inside a b).trans_le hq)] at h
  have hh := congrArg (· % N) h
  rw [Nat.add_mul_mod_self_right,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt,
    Nat.mod_eq_of_lt a.isLt] at hh
  obtain rfl := Fin.ext hh
  obtain rfl := Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt i.isLt)
    (Nat.add_left_cancel h))
  rfl

def rows (N L : ℕ) (D : Finset (ZMod Q)) (i : Fin N) :=
  univ.filter fun j : Fin L => cell Q i j ∈ D

def rich (N L : ℕ) (D : Finset (ZMod Q)) :=
  univ.filter fun i : Fin N => L ≤ 2*(rows N L D i).card

lemma rich_bound (hq : N*L ≤ Q) (D : Finset (ZMod Q)) :
    (rich N L D).card * L ≤ 2*D.card := by
  let I := rich N L D
  calc
    _ = ∑ _ ∈ I, L := by simp [I]
    _ ≤ ∑ i ∈ I, 2*(rows N L D i).card := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (count hq D I _ (fun _ _ _ hj => (mem_filter.mp hj).2))

lemma uncovered (hp : N*L ≤ p) (I : Finset (Fin N)) (A S : Finset (ZMod p))
    (D : Finset (ZMod (N*L))) (ha : ∀ i ∈ I, ∀ j : Fin L, cell p i j ∈ A)
    (hd : ∀ x : ℕ, x < p → (x:ZMod p) ∈ S → (x:ZMod (N*L)) ∈ D) :
    (I \ rich N L D).card * L ≤ 2*(A \ S).card := by
  let W := I \ rich N L D
  let J (i : Fin N) := univ.filter fun j : Fin L => cell (N*L) i j ∉ D
  have hj (i) (hi : i ∈ W) : L ≤ 2*(J i).card := by
    have h : ¬ L ≤ 2*(rows N L D i).card :=
      fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
    have he : (rows N L D i).card + (J i).card = L := by
      unfold rows J
      rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    omega
  calc
    _ = ∑ _ ∈ W, L := by simp [W]
    _ ≤ ∑ i ∈ W, 2*(J i).card := sum_le_sum hj
    _ ≤ _ := by
      rw [← mul_sum]
      apply Nat.mul_le_mul_left
      refine count hp _ _ _ ?_
      intro i hi j h
      exact mem_sdiff.mpr ⟨ha i (mem_sdiff.mp hi).1 j,
        fun he => (mem_filter.mp h).2 (hd _ ((inside i j).trans_le hp) he)⟩

/-- A sufficient numerical condition for defeating all h-element bases
even after deleting at most rL/2 elements. -/
theorem hard_columns [NeZero p] (hn : 0 < N) (hl : 0 < L) (hp : N*L ≤ p)
    (hw : 2*(h^2*2) + r*L ≤ T*L)
    (hc : ((N*L)^h * N^r) * T^s < N^s) :
    ∃ I : Finset (Fin N), I.card ≤ s ∧
      ∀ A : Finset (ZMod p), (∀ i ∈ I, ∀ j : Fin L, cell p i j ∈ A) →
        ∀ B : Finset (ZMod p), B.card ≤ h → r*L < 2*(A \ (B+B)).card := by
  let _ : NeZero (N*L) := ⟨(Nat.mul_pos hn hl).ne'⟩
  let D (g : Fin h → ZMod (N*L)) := rich N L (trace p g)
  have hd (g) : (D g).card + r ≤ T := by
    apply Nat.le_of_mul_le_mul_right _ hl
    rw [Nat.add_mul]
    exact (Nat.add_le_add_right ((rich_bound le_rfl _).trans
      (Nat.mul_le_mul_left _ (trace_size p g))) _).trans hw
  obtain ⟨I,hi,hh⟩ := avoid D hn hd (s:=s) (by
    simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using hc)
  refine ⟨I,hi,?_⟩
  intro A ha B hb
  obtain ⟨g,hg⟩ := compress hb (N*L)
  exact (Nat.mul_lt_mul_of_pos_right (hh g) hl).trans_le (uncovered hp I A _ _ ha hg)

end
end Spot.Inverse.Frame
