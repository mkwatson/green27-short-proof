import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Submodular ranks, conditional rank and information.
All formulas use union, so repeated variables in a conditioning set are harmless. -/
open Finset
namespace Green27.M4.Trail

structure Rank (V : Type*) [DecidableEq V] where
  H : Finset V → ℝ
  empty : H ∅ = 0
  mono : ∀ {A B}, A ⊆ B → H A ≤ H B
  submod : ∀ A B, H (A ∪ B) + H (A ∩ B) ≤ H A + H B
  single : ∀ x, H {x} ≤ 1

namespace Rank
variable {V : Type*} [DecidableEq V] (r : Rank V)
variable {A B C D X Y Z : Finset V}

def cond (A B : Finset V) := r.H (A ∪ B) - r.H B
def info (A B : Finset V) := r.H A + r.H B - r.H (A ∪ B)
def cm (A B C : Finset V) := r.cond A C - r.cond A (B ∪ C)
def Indep (A B C : Finset V) := r.cm A B C = 0

lemma nonneg (A : Finset V) : 0 ≤ r.H A := r.empty.ge.trans (r.mono (empty_subset A))

lemma cond_mono (h : A ⊆ B) (C) : r.cond A C ≤ r.cond B C :=
  sub_le_sub_left_or_right (r.mono (union_subset_union h (Subset.refl C)))
  where sub_le_sub_left_or_right {a b : ℝ} (h : a ≤ b) : a - r.H C ≤ b - r.H C := by linarith

lemma cond_anti (A) (h : B ⊆ C) : r.cond A C ≤ r.cond A B := by
  have t := r.submod (A ∪ B) C
  rw [union_assoc,union_eq_right.mpr h] at t
  have u := r.mono (show B ⊆ (A ∪ B) ∩ C from subset_inter subset_union_right h)
  unfold cond
  linarith

lemma cond_pos (A B) : 0 ≤ r.cond A B :=
  sub_nonneg.mpr (r.mono subset_union_right)

@[simp] lemma cond_empty (A) : r.cond A ∅ = r.H A := by simp [cond,r.empty]

lemma cond_le (A B) : r.cond A B ≤ r.H A := by
  simpa using r.cond_anti A (empty_subset B)

lemma chain (A B C) :
    r.cond (A ∪ B) C = r.cond A C + r.cond B (A ∪ C) := by
  unfold cond
  rw [← union_assoc B A C,union_comm B A]
  ring

lemma info_eq (A B) : r.info A B = r.H A - r.cond A B := by unfold info cond; ring
lemma info_symm (A B) : r.info A B = r.info B A := by simp [info,union_comm,add_comm]

lemma info_nonneg (A B) : 0 ≤ r.info A B := by
  rw [r.info_eq]; exact sub_nonneg.mpr (r.cond_le ..)
lemma info_le (A B) : r.info A B ≤ r.H A := by
  rw [r.info_eq]; exact sub_le_self _ (r.cond_pos ..)
lemma info_right (A) (h : B ⊆ C) : r.info A B ≤ r.info A C := by
  rw [r.info_eq,r.info_eq]; linarith [r.cond_anti A h]
lemma info_left (h : A ⊆ B) (C) : r.info A C ≤ r.info B C := by
  rw [r.info_symm A,r.info_symm B]; exact r.info_right C h

lemma cm_symm (A B C) : r.cm A B C = r.cm B A C := by
  unfold cm cond
  rw [← union_assoc A B C,← union_assoc B A C,union_comm B A]
  ring
lemma cm_nonneg (A B C) : 0 ≤ r.cm A B C :=
  sub_nonneg.mpr (r.cond_anti A subset_union_right)
lemma cm_right (A C) (h : B ⊆ D) : r.cm A B C ≤ r.cm A D C := by
  unfold cm
  linarith [r.cond_anti A (union_subset_union h (Subset.refl C))]
lemma cm_left (B C) (h : A ⊆ D) : r.cm A B C ≤ r.cm D B C := by
  rw [r.cm_symm A,r.cm_symm D]; exact r.cm_right B C h

lemma cm_le (A B C) : r.cm A B C ≤ r.H B := by
  rw [r.cm_symm]
  unfold cm
  linarith [r.cond_le B C,r.cond_pos B (A ∪ C)]

lemma info_chain (A B C) :
    r.info A (B ∪ C) = r.info A C + r.cm A B C := by
  rw [r.info_eq,r.info_eq]; unfold cm; ring

lemma cm_chain (A B C D) :
    r.cm A (B ∪ C) D = r.cm A C D + r.cm A B (C ∪ D) := by
  unfold cm
  rw [union_assoc]
  ring

lemma indep_of_sub (h : r.Indep X Y Z) (ha : A ⊆ X) (hb : B ⊆ Y) : r.Indep A B Z :=
  le_antisymm (((r.cm_left B Z ha).trans (r.cm_right X Z hb)).trans h.le)
    (r.cm_nonneg ..)

lemma indep_flip (h : r.Indep X Y Z) : r.Indep Y X Z := (r.cm_symm ..).trans h

lemma cond_indep (h : r.Indep X Y Z) : r.cond X (Y ∪ Z) = r.cond X Z :=
  (sub_eq_zero.mp h).symm

lemma info_indep (h : r.Indep X Y Z) : r.info X Y ≤ r.info X Z := by
  apply (r.info_right X (show Y ⊆ Y ∪ Z from subset_union_left)).trans
  rw [r.info_chain,h,add_zero]

lemma joint_info (A B C) (h : r.info A B = 0) :
    r.info A C + r.info B C ≤ r.info (A ∪ B) C := by
  have g := r.cm_nonneg A B C
  unfold cm cond at g
  rw [← union_assoc A B C] at g
  unfold info at *
  linarith

lemma info_overlap (A B C D) (h : r.info A B = 0) :
    r.info A C + r.info B D ≤ r.info (A ∪ B) (C ∪ D) :=
  (add_le_add (r.info_right A subset_union_left)
    (r.info_right B subset_union_right)).trans (r.joint_info A B (C ∪ D) h)

lemma info_transfer (A B C D) :
    r.info A B ≤ r.info C B + r.cm A D C + r.cm A B (D ∪ C) := by
  have h := r.info_left (show A ⊆ A ∪ C from subset_union_left) B
  have g := r.cm_right A C (show B ⊆ B ∪ D from subset_union_left)
  rw [r.info_symm (A ∪ C),r.info_chain,r.info_symm B C,r.cm_symm B A] at h
  rw [r.cm_chain] at g
  linarith

lemma full_cond_sub (h : A ⊆ B) (C) :
    r.H A - r.cond A C ≤ r.H B - r.cond B C := by
  simpa only [r.info_eq] using r.info_left h C

end Rank
end Green27.M4.Trail
