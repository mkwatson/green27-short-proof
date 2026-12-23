module

public import SpotProgram.Gaps

@[expose] public section

/-!
# A criterion allowing different short arithmetic progressions

Only a containing progression with one endpoint in the component is needed.
The other points and the gaps in each progression are arbitrary.
-/

namespace Spot.Blueprint.Joint
open Finset
open scoped Pointwise Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    {s T L a b m D : ℕ}

/-- An explicit finite criterion. The exceptional set of cells is shared by
all points reached in four auxiliary labels. -/
theorem rank'_of_progressions (hne : A.Nonempty) (ha : Green27.NoUniqueSums A)
    (hD : 0 < D) (hL : 0 < L) (hm : 0 < m) (ht : 0 < T)
    (hs : 0 < s) (hsp : s < p) (hp : (2*(s+2)+1)^((s+1)*L) < p)
    (hyp : ∀ B ⊆ A, B.card ≤ (s+1)*T*L →
      ∃ G ⊆ A, G.card ≤ a ∧ ∃ H, D ≤ H.card ∧
        (∀ y ∈ H, Determines A G b y) ∧
        ∃ F ⊆ smallCells A (B-B) (s+1), (∀ J ∈ F, J ⊆ H) ∧
          (∀ J ∈ F, ∃ d, Gaps.End J s d) ∧
          3*(L*s)*D + A.card/T + m < F.card) :
    let g := cost A.card (a + 2*(s+4*s*(s*s))*(A.card/D)) D L m
    ∃ S ⊆ A, ¬ Rectifiable S ∧ S.card ≤ g + (4*g+2)*(10*(4+b+2)+3) := by
  obtain ⟨B,hB,hc,hstable⟩ := stable A hne (s+1) L ht
  obtain ⟨G,hG,hg,H,hd,hH,F,hf,hF,hend,hsize⟩ := hyp B hB hc
  choose! d hd' using hend
  obtain ⟨Q,hQ,hc,hr⟩ := Gaps.register A F d s hD
  have hdet : ∀ y ∈ H, Determines A (G ∪ Q) b y :=
    fun _ hy => (hH _ hy).mono subset_union_left le_rfl
  obtain ⟨P,hP,_,hcount,hp'⟩ := simultaneous ha (union_subset hG hQ) hD hL hm
    hstable hf hF hdet hd 4
  let g := cost A.card (a + 2*(s+4*s*(s*s))*(A.card/D)) D L m
  have hpg : P.card ≤ g := by
    have hf' : F.card ≤ A.card := (card_le_card hf).trans
      ((card_filter_le _ _).trans card_image_le)
    have ht := Nat.mul_le_mul_left (2*(s+4*s*(s*s)))
      (show F.card / D ≤ A.card / D from Nat.div_le_div_right hf')
    unfold g cost
    unfold cost at hcount
    have := card_union_le G Q
    omega
  have hall : ∀ x ∈ A, Determines A P (10*(4+b+2)+3) x := by
    intro x hx
    by_contra hn
    obtain ⟨C,hC,hc',hv,U,hU,hu,hits⟩ := (hp' x hx).resolve_left hn
    have hw (J) (hJ : J ∈ U) : Gaps.Moves A (G ∪ Q) C x s (d J) :=
      (hd' J (hU hJ)).moves (hits J hJ)
    have hh := Gaps.count hx hC hv hs hsp hc'.le hp hU d hD
      (fun _ hd => (hr _ hd).mono subset_union_right) hw
    have := hh.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right s hc'.le)))
    omega
  obtain ⟨S,hS,hn,hs⟩ := rank'_of_determines hne ha hP hall
  exact ⟨S,hS,hn,hs.trans (Nat.add_le_add hpg (Nat.mul_le_mul_right _ (by omega)))⟩
end
end Spot.Blueprint.Joint
