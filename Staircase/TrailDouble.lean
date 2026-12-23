import Staircase.TrailSquare

open Finset Filter
namespace Green27.M4.Trail
noncomputable section
variable {k : ℕ} {s : Scale} {T : ℕ → GroupTable k}
variable {E : Expansion s T} {F : Frame s T}

def dPos (E : Expansion s T) (a : Bool → E.F.V → F.V) (p : Bool × E.P) : F.V :=
  a p.1 (E.p p.2)

def dNeg (E : Expansion s T) (a : Bool → E.F.V → F.V) (x : Fin k → Bool → F.V)
    (j : Fin k) (u : Bool) : Option (Bool × E.N) → F.V
  | none => x j (!u)
  | some t => a t.1 (E.n t.2)

structure Double (E : Expansion s T) where
  F : Frame s T
  a : Bool → E.F.V → F.V
  paired : ∀ U V, F.r.H ((Finset.image (a false) U) ∪ (Finset.image (a true) V)) =
    E.F.r.H U + E.F.r.H V
  x : Fin k → Bool → F.V
  M : Finset F.V
  roots : ∀ t, a t E.z ∈ M
  mem : ∀ j t, x j t ∈ M
  total : F.r.H M = 2
  pair : ∀ j, F.r.H ({x j false} ∪ {x j true}) = 2
  eqn : ∀ j t, F.Eqn (x j t) (dPos (F:=F) E a) (dNeg (F:=F) E a x j t)
  diff : ∀ j l : Fin k, j ≠ l → ∀ u v : Bool, ∀ᶠ i in (s.U : Filter ℕ), ∀ w ∈ F.S i,
    F.L i w (x j u) ≠ F.L i w (x l v) ∨ F.L i w (x j (!u)) ≠ F.L i w (x l (!v))

end
end Green27.M4.Trail
