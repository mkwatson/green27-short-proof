import Staircase.M4Tables

open Finset Real Green27.Walk
open scoped Pointwise
namespace Green27.M4
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {k l : ℕ}

def flat (α : Type*) [Fintype α] [Nonempty α] : Law α where
  p _ := (Fintype.card α : ℝ)⁻¹
  positive _ := by positivity
  total := by simp [nsmul_eq_mul, Fintype.card_ne_zero]

lemma spread_single [NeZero l] (f : Fin l → α)
    (hl : Fintype.card α ≤ k*l)
    (hf : ∀ x, (univ.filter fun j => f j = x).card ≤ 2) :
    Many.Spread (Law.uniform l) (flat α) (fun w _ => f w : Fin l → Fin 1 → α) k 2 := by
  intro s b
  by_cases hs : 0 ∈ s
  · have he : s = {0} := by ext i; simp [Subsingleton.elim i 0,hs]
    rw [he]
    simp only [prod_singleton,card_singleton,pow_one]
    have hn : (Fintype.card α:ℝ) ≤ k * (l:ℝ) := by exact_mod_cast hl
    have hc : (((univ.filter fun j => f j = b 0).card):ℝ) ≤ 2 := by exact_mod_cast hf (b 0)
    simp only [Law.mean,Law.uniform,Law.hit,flat,inv_inv,mul_ite,mul_zero,
      ← sum_filter,sum_const,nsmul_eq_mul]
    have hp : (0:ℝ) < l := Nat.cast_pos.mpr (NeZero.pos _)
    field_simp
    nlinarith
  · have he : s = ∅ := by ext i; simp [Subsingleton.elim i 0,hs]
    simp [he,Law.const]


end
end Green27.M4
