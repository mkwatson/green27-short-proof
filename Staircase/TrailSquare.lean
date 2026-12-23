import Staircase.TrailFrame

open Finset Filter
namespace Green27.M4.Trail
noncomputable section
variable {k : ℕ} {s : Scale} {T : ℕ → GroupTable k}

/-- The two independent input expansions and all k output pairs expressed
in one alphabet of twice as many positions. -/
structure Square (E : Expansion s T) where
  F : Frame s T
  p : (Bool × E.P) → F.V
  n : Fin k → Bool → Option (Bool × E.N) → F.V
  x : Fin k → Bool → F.V
  M : Finset F.V
  mem : ∀ j t, x j t ∈ M
  full : F.Full p
  minus : ∀ j t, F.Minus (x j t) (n j t)
  eqn : ∀ j t, F.Eqn (x j t) p (n j t)
  indep : ∀ j, F.r.info {x j false} {x j true} = 0
  diff : ∀ j l : Fin k, j ≠ l → ∀ u v : Bool, ∀ᶠ i in (s.U : Filter ℕ), ∀ w ∈ F.S i,
    F.L i w (x j u) ≠ F.L i w (x l v) ∨ F.L i w (x j (!u)) ≠ F.L i w (x l (!v))
  ceiling : ∀ b J, score F.r p b M J ≤ 2 * E.peak b
  lift : ∀ b (J : Finset E.P), ∃ B : Finset (Bool × E.P),
    B.card = 2 * J.card ∧ score F.r p b M B = 2 * E.points b J

namespace Square
variable {E : Expansion s T} (Q : Square E)
def output (j : Fin k) (t : Bool) : Expansion s T where
  F := Q.F
  P := Bool × E.P
  N := Option (Bool × E.N)
  z := Q.x j t
  p := Q.p
  n := Q.n j t
  size := by simp [Fintype.card_prod,E.size]; omega
  full := Q.full
  minus := Q.minus j t
  eqn := Q.eqn j t

def Excludes (b ε : ℝ) : Prop :=
  ∀ e : ℝ, 0 ≤ e → e ≤ ε → ∀ (j l : Fin k) (u v : Bool) (S T' : Finset (Bool × E.P)),
    j ≠ l →
    Matched Q.F.r Q.p b e Q.M S (Q.x j u) →
    Matched Q.F.r Q.p b e Q.M S (Q.x l v) →
    Matched Q.F.r Q.p b e Q.M T' (Q.x j (!u)) →
    Matched Q.F.r Q.p b e Q.M T' (Q.x l (!v)) → False
end Square
end
end Green27.M4.Trail
