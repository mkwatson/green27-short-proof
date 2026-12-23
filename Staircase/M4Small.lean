import Staircase.Support
import Staircase.M4Merge
open Finset Real
open scoped Pointwise
namespace Green27.M4

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {R E D : Finset G} {m n N c : ℕ}

lemma small_ball_card (D : Finset G) (L : ℕ) :
    (ball L D).card ≤ (L+1)^(2*D.card+1) := by
  let v (f : signed D → Fin (L+1)) := ∑ x : signed D, (f x).val • (x:G)
  have hs : ball L D ⊆ univ.image v := by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := coefficients hx
    refine mem_image.mpr ⟨fun y => ⟨f y,Nat.lt_succ_of_le (hf y)⟩,mem_univ _,?_⟩
    exact sum_attach (signed D) (fun x => f x • x)
  apply (card_le_card hs).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  apply Nat.pow_le_pow_right (by omega)
  have hi := card_insert_le 0 (D ∪ -D)
  have hu := card_union_le D (-D)
  rw [card_neg] at hu
  unfold signed
  omega

lemma small_ball_log (D : Finset G) (hn : 2 ≤ n) :
    log (ball (n^4) D).card ≤ (2*(D.card:ℝ)+1)*4*log (2*n) := by
  have hpos := card_pos.mpr (show (ball (n^4) D).Nonempty from ⟨0,zero_ball ..⟩)
  have hu : n^4 + 1 ≤ (2*n)^4 := by
    rw [mul_pow]
    have h1 : 1 ≤ n^4 := one_le_pow₀ (by omega)
    norm_num
    omega
  have hb := (small_ball_card D (n^4)).trans (Nat.pow_le_pow_left hu _)
  apply (log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr hb)).trans
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  push_cast
  exact le_of_eq (by ring)


def Gain (R E : Finset G) (n c : ℕ) (C η : ℝ) : Prop :=
  ∃ D X Z : Finset G, D ⊆ R-R ∧ X ⊆ R ∧ η * R.card ≤ X.card ∧
    (∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x-y ∈ D) ∧
    ball (n^4) D ⊆ Z + ball (n^c) E ∧
    log Z.card ≤ C * (R.card:ℝ)^(2/5:ℝ) * log (2*n)^4

end Green27.M4
