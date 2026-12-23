module

public import SpotProgram.Steps

@[expose] public section

/-! Extend a bounded-cost determination from H across R, with a finite bound. -/

namespace Spot.Blueprint
open Spot

open Finset
open scoped Pointwise

variable {p : ℕ}
variable {A R H J G F : Finset (ZMod p)} {b L s T C : ℕ}

theorem determine_terminals (hG : G ⊆ A) (hR : R ⊆ A) (hF : F ⊆ R)
    (hH : ∀ y ∈ H, Determines A G b y) (hL : 0 < L)
    (hrows : ∀ x ∈ R, x ∈ F ∨ FromThree H x ∨ L ≤ (neighbors R H x).card ∨
      ∀ y ∈ J, SplitIn R J x y) :
    ∃ B ⊆ A, G ⊆ B ∧ B.card ≤ G.card + R.card/L + F.card ∧
    ∀ x ∈ R, Determines A B (3 + 4*b) x ∨ ∀ y ∈ J, SplitIn R J x y := by
  classical
  let E := R.filter fun x => L ≤ (neighbors R H x).card
  obtain ⟨M,hM,hc,hm⟩ := pack_links (E := E) hL (filter_subset _ _) hR hH (neighbors R H)
    (fun _ _ _ hv => (mem_neighbors.mp hv).1)
    (fun _ _ _ hv => (mem_neighbors.mp hv).2)
    (fun _ he => (mem_filter.mp he).2)
  let B := G ∪ M ∪ F
  have hGB : G ⊆ B := subset_union_left.trans subset_union_left
  refine ⟨B,union_subset (union_subset hG (hM.trans hR)) (hF.trans hR),hGB,?_,?_⟩
  · have := card_union_le (G ∪ M) F
    have := card_union_le G M
    unfold B
    omega
  intro x hx
  rcases hrows x hx with hf|⟨y,hy,u,hu,v,hv,eq⟩|hd|hall
  · exact .inl ((Determines.seed (hR hx) (mem_union_right (G ∪ M) hf)).mono subset_rfl (by omega))
  · exact .inl ((Determines.rule (hR hx) (hH y hy) (hH u hu) (hH v hv) eq).mono hGB (by omega))
  · exact .inl ((hm x (mem_filter.mpr ⟨hx,hd⟩)).mono subset_union_left le_rfl)
  · exact .inr hall

theorem determine_from_partner [Fact p.Prime] (hG : G ⊆ A) (hR : R ⊆ A)
    (hne : J.Nonempty) (hL : 0 < L) (hsize : (2*L+1)^(J.card-1) < p)
    (hrows : ∀ x ∈ R, Determines A G b x ∨ ∀ y ∈ J, SplitIn R J x y) :
    ∃ B ⊆ A, G ⊆ B ∧ B.card ≤ G.card + 2*(L+1)^(J.card-1) + R.card/L ∧
      ∀ x ∈ R, Determines A B (7+b) x := by
  classical
  obtain ⟨y,hy,δ,hδ⟩ := orient_partner hne hL hsize
  obtain ⟨P,hP,pc,pl⟩ := mark_offsets R (stepBox J y L)
  let N := reachable R J y L
  let E := R.filter fun x => L ≤ (N x).card
  have hn : ∀ x, N x ⊆ R := fun x => filter_subset _ _
  have hl : ∀ x ∈ R, ∀ z ∈ N x, Linked P x z :=
    fun x hx z hz => pl x hx z (hn x hz) (mem_filter.mp hz).2
  have hp : ∀ z ∈ P, Determines A (G ∪ P) 1 z :=
    fun _ hz => Determines.seed (hR (hP hz)) (mem_union_right _ hz)
  obtain ⟨M,hM,hc,hm⟩ := pack_links (E := E) hL (filter_subset _ _) hR hp N
    (fun x _ => hn x) (fun x hx => hl x (mem_filter.mp hx).1) (fun x hx => (mem_filter.mp hx).2)
  let B := G ∪ P ∪ M
  have hGB : G ⊆ B := subset_union_left.trans subset_union_left
  refine ⟨B,union_subset (union_subset hG (hP.trans hR)) (hM.trans hR),hGB,?_,?_⟩
  · have := card_union_le (G ∪ P) M
    have := card_union_le G P
    have := stepBox_card (L := L) hy
    unfold B
    omega
  intro x hx
  by_cases h : L ≤ (N x).card
  · exact (hm x (mem_filter.mpr ⟨hx,h⟩)).mono subset_rfl (by omega)
  have ht : ∃ z ∈ N x, Determines A G b z := by
    by_contra! hh
    have hs : ∀ z ∈ N x, SplitIn R J z y :=
      fun z hz => ((hrows z (hn x hz)).resolve_left (hh z hz)) y hy
    exact h ((Nat.le_succ _).trans (reachable_many hδ hx hs))
  obtain ⟨z,hz,hd⟩ := ht
  exact ((hd.mono subset_union_left le_rfl).link (hR hx) hp (hl x hx z hz)).mono
    subset_union_left (by omega)

/-- Number of seeds needed in the extension. C is a lower bound on the
number of small components after at most sT shift insertions. -/
def extensionSize (g m h r L s T C : ℕ) :=
  g + 2*(m/L) + 2*(L+1)^(s-1) + (r + m * (L * (h/T))) / C

/-- A finite extension theorem. Neither disjointness of R and H nor
a growth bound for A is used. The dictionary parameter T and the
packing scale L are independent. -/
theorem extend_seed [Fact p.Prime] (hA : Green27.NoUniqueSums A) (he : A = R ∪ H)
    (hG : G ⊆ A) (hne : H.Nonempty) (hH : ∀ y ∈ H, Determines A G b y)
    (hC : 0 < C) (hL : 0 < L) (hT : 0 < T) (hsize : (2*L+1)^(s-1) < p)
    (hcells : ∀ D : Finset (ZMod p), 0 ∉ D → D.card ≤ s*T → C ≤ (smallCells H D s).card) :
    ∃ B ⊆ A, G ⊆ B ∧ B.card ≤ extensionSize G.card R.card H.card (R+R).card L s T C ∧
      ∀ x ∈ A, Determines A B (10+4*b) x := by
  classical
  obtain ⟨D,h0,hc,hsat⟩ := saturate H s T hne
  have hN := hcells D h0 hc
  obtain ⟨J,hJ,F,hF,hfc,hrows⟩ := common_partner (he ▸ hA) hT hsat
    (card_pos.mp (hC.trans_le hN)) L
  obtain ⟨hj,_,hs,_⟩ := smallCells_spec hJ
  have hR : R ⊆ A := he.symm ▸ (subset_union_left (s₁ := R) (s₂ := H))
  obtain ⟨B,hB,hGB,hbc,hb⟩ := determine_terminals hG hR hF hH hL hrows
  have hpow : (2*L+1)^(J.card-1) < p :=
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hs 1)).trans_lt hsize
  obtain ⟨U,hU,hBU,huc,hu⟩ := determine_from_partner hB hR hj hL hpow hb
  refine ⟨U,hU,hGB.trans hBU,?_,?_⟩
  · have hfd := (Nat.le_div_iff_mul_le hC).mpr
      ((Nat.mul_le_mul_left F.card hN).trans hfc)
    have hp : (L+1)^(J.card-1) ≤ (L+1)^(s-1) :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le_sub_right hs 1)
    unfold extensionSize
    omega
  intro x hx
  rw [he] at hx
  rcases mem_union.mp hx with hr|hh
  · exact (hu x hr).mono subset_rfl (by omega)
  · exact (hH x hh).mono (hGB.trans hBU) (by omega)

theorem rank'_of_seed [Fact p.Prime] (hA : Green27.NoUniqueSums A) (he : A = R ∪ H)
    (hG : G ⊆ A) (hne : H.Nonempty) (hH : ∀ y ∈ H, Determines A G b y)
    (hC : 0 < C) (hL : 0 < L) (hT : 0 < T) (hsize : (2*L+1)^(s-1) < p)
    (hcells : ∀ D : Finset (ZMod p), 0 ∉ D → D.card ≤ s*T → C ≤ (smallCells H D s).card) :
    let q := extensionSize G.card R.card H.card (R+R).card L s T C
    ∃ S ⊆ A, ¬ Rectifiable S ∧ S.card ≤ q + (4*q+2)*(10+4*b) := by
  obtain ⟨B,hB,_,hc,h⟩ := extend_seed hA he hG hne hH hC hL hT hsize hcells
  have hn : A.Nonempty := by rw [he]; exact hne.mono subset_union_right
  obtain ⟨S,hS,hs,hsc⟩ := rank'_of_determines hn hA hB h
  exact ⟨S,hS,hs,hsc.trans (Nat.add_le_add hc (Nat.mul_le_mul_right _ (by omega)))⟩

end Spot.Blueprint
