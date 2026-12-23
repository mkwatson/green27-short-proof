import Staircase.TrailModel
import Staircase.TrailLinks
import Staircase.TrailPeakEnd

open Finset Filter
namespace Green27.M4.Trail
noncomputable section

/-- An auxiliary index of records is allowed, so repeated samples are counted. -/
structure Frame {k : ℕ} (s : Scale) (T : ℕ → GroupTable k) where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  W : ℕ → Type
  S : ∀ i, Finset (W i)
  L : ∀ i, W i → V → (T i).R
  d : ℝ
  r : Rank V
  reg : Reg s S L d r

attribute [instance] Frame.fin Frame.dec
variable {k : ℕ} {s : Scale} {T : ℕ → GroupTable k}

namespace Frame
variable (F : Frame s T)

def Full {P : Type} (p : P → F.V) : Prop :=
  ∀ J : Finset P, F.r.H (J.image p) = J.card

def Minus {N : Type} (z : F.V) (n : N → F.V) : Prop :=
  ∀ J : Finset N, F.r.H ({z} ∪ J.image n) = 1 + (J.card:ℝ)

def Eqn {P N : Type} [Fintype P] [Fintype N] (z : F.V) (p : P → F.V) (n : N → F.V) :=
  ∃ c : ℕ, ∀ᶠ i in (s.U : Filter ℕ), ∀ w ∈ F.S i,
    (F.L i w z : (T i).G) -
      ((∑ t, (F.L i w (p t) : (T i).G)) -
        ∑ t, (F.L i w (n t) : (T i).G)) ∈ ball ((T i).n^c) (T i).E

theorem Minus.root {N : Type} {z : F.V} {n : N → F.V} (h : F.Minus z n) :
    F.r.H {z} = 1 := by simpa using h ∅

theorem Minus.joint {N : Type} {z : F.V} {n : N → F.V} (h : F.Minus z n)
    (J : Finset N) : F.r.H (J.image n) = J.card := by
  classical
  have hu {V : Type} [DecidableEq V] (r : Rank V) (U : Finset V) : r.H U ≤ U.card := by
    induction U using Finset.induction_on with
    | empty => simp [r.empty]
    | @insert x U hx ih =>
      rw [card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one,← singleton_union]
      have t := r.info_nonneg {x} U
      unfold Rank.info at t
      linarith [r.single x]
  have t := F.r.info_nonneg {z} (J.image n)
  unfold Rank.info at t
  exact le_antisymm ((hu F.r _).trans (Nat.cast_le.mpr card_image_le))
    (by linarith [h J, h.root F])

end Frame

structure Expansion {k : ℕ} (s : Scale) (T : ℕ → GroupTable k) where
  F : Frame s T
  P : Type
  [fp : Fintype P]
  [dp : DecidableEq P]
  N : Type
  [fn : Fintype N]
  [dn : DecidableEq N]
  z : F.V
  p : P → F.V
  n : N → F.V
  size : Fintype.card P = Fintype.card N + 1
  full : F.Full p
  minus : F.Minus z n
  eqn : F.Eqn z p n

attribute [instance] Expansion.fp Expansion.dp Expansion.fn Expansion.dn

namespace Expansion
variable (E : Expansion s T) (b : ℝ)
def points (J : Finset E.P) := score E.F.r E.p b {E.z} J

def peak : ℝ := univ.sup' univ_nonempty (E.points b)

lemma le_peak (J : Finset E.P) : E.points b J ≤ E.peak b :=
  le_sup' (E.points b) (mem_univ J)

lemma peak_attained : ∃ J, E.points b J = E.peak b := by
  obtain ⟨J,_,h⟩ := univ.exists_max_image (E.points b) univ_nonempty
  exact ⟨J,le_antisymm (E.le_peak b J) (Finset.sup'_le _ _ h)⟩

lemma empty_points : E.points b ∅ = 0 := by
  simp [points,score,Rank.info,E.F.r.empty]

lemma few {h : ℕ} (hb : 0 < b) (hbig : 1 < b * h)
    (J : Finset E.P) (hj : 0 < E.points b J) : J.card < h := by
  by_contra! hn
  have hu := (E.F.r.info_le {E.z} (J.image E.p)).trans (E.F.r.single _)
  unfold points score at hj
  linarith only [hu,hj,hbig,mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hn) hb.le]
end Expansion

end
end Green27.M4.Trail
