module

public import SpotProgram.Deduction

@[expose] public section

/-! A common family of small components with few escapes for any one shift. -/

namespace Spot.Blueprint

open Finset

variable {p : ℕ} {H D E : Finset (ZMod p)} {x y z : ZMod p} {s : ℕ}

/-- Connectivity by shifts in D, with both orientations permitted. -/
inductive ShiftPath (H D : Finset (ZMod p)) : ZMod p → ZMod p → Prop
  | refl (x : ZMod p) : ShiftPath H D x x
  | edge {x y : ZMod p} (hx : x ∈ H) (hy : y ∈ H) (hd : x - y ∈ D) : ShiftPath H D x y
  | symm {x y : ZMod p} (h : ShiftPath H D x y) : ShiftPath H D y x
  | trans {x y z : ZMod p} (h : ShiftPath H D x y) (g : ShiftPath H D y z) : ShiftPath H D x z

theorem ShiftPath.mono (h : ShiftPath H D x y) (hDE : D ⊆ E) : ShiftPath H E x y := by
  induction h with
  | refl _ => exact .refl _
  | edge ha hb hd => exact .edge ha hb (hDE hd)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

noncomputable def cell (H D : Finset (ZMod p)) (x : ZMod p) : Finset (ZMod p) := by
  classical
  exact H.filter (ShiftPath H D x)

theorem mem_cell : y ∈ cell H D x ↔ y ∈ H ∧ ShiftPath H D x y := by
  classical
  exact mem_filter

theorem cell_mono (hDE : D ⊆ E) : cell H D x ⊆ cell H E x := by
  intro y hy
  obtain ⟨h, e⟩ := mem_cell.mp hy
  exact mem_cell.mpr ⟨h,e.mono hDE⟩

theorem cell_eq_of_mem (h : y ∈ cell H D x) : cell H D y = cell H D x := by
  ext z
  have ht := (mem_cell.mp h).2
  rw [mem_cell,mem_cell]
  exact ⟨fun ⟨a,b⟩ => ⟨a,ht.trans b⟩, fun ⟨a,b⟩ => ⟨a,ht.symm.trans b⟩⟩

/-- The distinct nonempty shift components with at most s members. -/
noncomputable def smallCells (H D : Finset (ZMod p)) (s : ℕ) : Finset (Finset (ZMod p)) :=
  (H.image (cell H D)).filter (fun J => J.card ≤ s)

theorem smallCells_spec {J : Finset (ZMod p)} (hJ : J ∈ smallCells H D s) :
    J.Nonempty ∧ J ⊆ H ∧ J.card ≤ s ∧ ∀ y ∈ J, cell H D y = J := by
  obtain ⟨he,hs⟩ := mem_filter.mp hJ
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact ⟨⟨x,mem_cell.mpr ⟨hx,.refl _⟩⟩, fun _ h => (mem_cell.mp h).1,hs,
    fun _ hy => cell_eq_of_mem hy⟩

theorem smallCells_disjoint : (smallCells H D s : Set (Finset (ZMod p))).PairwiseDisjoint id := by
  intro J hJ I hI hne
  apply disjoint_left.mpr
  intro y hyJ hyI
  exact hne (((smallCells_spec hJ).2.2.2 y hyJ).symm.trans
    ((smallCells_spec hI).2.2.2 y hyI))

/-- Sources in small components with a displacement escaping their component. -/
noncomputable def escapes (H D : Finset (ZMod p)) (s : ℕ) (d : ZMod p) : Finset (ZMod p) :=
  H.filter fun y => (cell H D y).card ≤ s ∧ y-d ∈ H ∧ y-d ∉ cell H D y

noncomputable def cellScore (H D : Finset (ZMod p)) (s : ℕ) : ℕ :=
  ∑ x ∈ H, min s ((cell H D x).card - 1)

theorem cellScore_le : cellScore H D s ≤ H.card * s := by
  simpa [cellScore] using
    (sum_le_sum (s := H) (fun x _ => min_le_left s ((cell H D x).card - 1)))

private theorem score_gain (d : ZMod p) :
    cellScore H D s + (escapes H D s d).card ≤ cellScore H (insert d D) s := by
  unfold cellScore escapes
  rw [card_filter, ← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  have hsub := cell_mono (H := H) (x := y) (subset_insert d D)
  have hc := card_le_card hsub
  have hself : y ∈ cell H D y := mem_cell.mpr ⟨hy,.refl _⟩
  have hp := card_pos.mpr ⟨y,hself⟩
  split
  · rename_i he
    obtain ⟨hs,hm,hn⟩ := he
    have hnew : y-d ∈ cell H (insert d D) y := by
      exact mem_cell.mpr ⟨hm,.edge hy hm (by simp)⟩
    have hlt := card_lt_card (show cell H D y ⊂ cell H (insert d D) y from
      ⟨hsub, fun h => hn (h hnew)⟩)
    omega
  · omega

/-- A maximum of the truncated component potential subject to paying for
each shift gives a simultaneous bound over *all* further shifts. -/
theorem saturate [NeZero p] (H : Finset (ZMod p)) (s T : ℕ) (hne : H.Nonempty) :
    ∃ D : Finset (ZMod p), 0 ∉ D ∧ D.card ≤ s*T ∧
      ∀ d, (escapes H D s d).card * T ≤ H.card := by
  classical
  let F := (univ : Finset (ZMod p)).powerset.filter
    fun D => 0 ∉ D ∧ D.card * H.card ≤ cellScore H D s * T
  have hF : F.Nonempty := ⟨∅,by simp [F]⟩
  obtain ⟨D,hD,hmax⟩ := F.exists_max_image Finset.card hF
  obtain ⟨hz,hpay⟩ := (mem_filter.mp hD).2
  refine ⟨D,hz,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hne)
    calc
      D.card * H.card ≤ cellScore H D s * T := hpay
      _ ≤ H.card * s * T := Nat.mul_le_mul_right _ cellScore_le
      _ = s * T * H.card := by ring
  · intro d
    by_contra! hbad
    have he : (escapes H D s d).Nonempty := card_pos.mp (by
      by_contra! h
      rw [show (escapes H D s d).card = 0 by omega, zero_mul] at hbad
      omega)
    obtain ⟨x,hx⟩ := he
    obtain ⟨hm,_,hd,hn⟩ := mem_filter.mp hx
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hn (by simpa using ((mem_cell (D := D)).mpr ⟨hm, .refl x⟩))
    have hdD : d ∉ D := fun h => hn (mem_cell.mpr ⟨hd,.edge hm hd (by simpa using h)⟩)
    have hc : (insert d D).card * H.card ≤ cellScore H (insert d D) s * T := by
      rw [card_insert_of_notMem hdD, Nat.add_mul, one_mul]
      calc
        _ ≤ cellScore H D s * T + (escapes H D s d).card * T := Nat.add_le_add hpay hbad.le
        _ = _ := (Nat.add_mul _ _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (score_gain d)
    have hh := hmax (insert d D) (mem_filter.mpr
      ⟨mem_powerset.mpr (subset_univ _), by simp [hz, Ne.symm hd0],hc⟩)
    rw [card_insert_of_notMem hdD] at hh
    omega

end Spot.Blueprint
