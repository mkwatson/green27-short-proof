import Staircase.TrailCost
import Staircase.TrailTransfer
import Staircase.TrailDense
import Staircase.TrailSquare

/-! Exclude a pair of different endpoints claiming the same positions. -/
open Finset Filter
namespace Green27.M4.Trail
open Cancel

variable {k : ℕ} {α δ b e : ℝ} (B : World k α δ)

set_option maxHeartbeats 1200000 in
theorem cannot_match (hb : 0 < b) (he : 0 ≤ e) (hgap : b+16*e < α) (hδ : 0 < δ)
    (F : Frame B.s B.T) {P N : Type} [Fintype P] [DecidableEq P] [Fintype N] [DecidableEq N]
    {p : P → F.V} {n n' : N → F.V} {x y : F.V} {M : Finset F.V} {S : Finset P}
    (hx : x ∈ M) (hy : y ∈ M) (hn : F.Minus x n) (hn' : F.Minus y n')
    (hex : F.Eqn x p n) (hey : F.Eqn y p n')
    (mx : Matched F.r p b e M S x) (my : Matched F.r p b e M S y)
    {Z : ∀ i, Finset (F.W i)} (hz : ∀ i, Z i ⊆ F.S i)
    (hreg : Reg B.s Z F.L F.d F.r) (hne : ∀ i, ∀ w ∈ Z i, F.L i w x ≠ F.L i w y) : False := by
  let X := Cancel.val F x
  let Y := Cancel.val F y
  let R := mask F p S
  let f i (w : F.W i) := (X i w,R i w)
  let g i (w : F.W i) := (Y i w,R i w)
  let pair i (w : F.W i) := (X i w,Y i w)
  let A : Finset F.V := {x} ∪ {y}
  have hm : A ⊆ M := union_subset (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
  have hf := hreg.projection ({x} ∪ S.image p) f (by
    refine Eventually.of_forall fun i u _ v _ => ?_
    rw [forall_mem_union]
    simp [f,X,R,Cancel.val,mask,coords,proj_eq])
  have hg := hreg.projection ({y} ∪ S.image p) g (by
    refine Eventually.of_forall fun i u _ v _ => ?_
    rw [forall_mem_union]
    simp [g,Y,R,Cancel.val,mask,coords,proj_eq])
  have hpair := hreg.projection A pair (by
    refine Eventually.of_forall fun i u _ v _ => ?_
    unfold A
    rw [forall_mem_union]
    simp [pair,X,Y,Cancel.val])
  have hroot := (hreg.projection {x} X (by
    refine Eventually.of_forall fun i u _ v _ => ?_
    simp [X,Cancel.val])).2
  rw [hn.root F] at hroot
  let U i := triples (Z i) (f i) (g i)
  let L (side : Bool) (i : ℕ) : F.W i × F.W i × F.W i → Slot S N → (B.T i).R :=
    if side then word S (coords F p i) (coords F n' i) (fun t => t.2.1) (fun t => t.2.2)
    else word S (coords F p i) (coords F n i) (fun t => t.2.2) (fun t => t.2.1)
  have hsize := triples_has B.s Z f g hreg.1 hf.1 hg.1 hf.2 hg.2
  have joint := joint_cost F hreg x y p S
  obtain ⟨c,hc⟩ := hex
  obtain ⟨d,hd⟩ := hey
  refine no_uniform_identity' (a:=F.r.H A) (c:=c+d+1) B hgap hδ U
    (fun i t => X i t.1) (fun i t => Y i t.1) L hsize ?_ ?_ ?_ ?_
  · have H := hroot.mul (hf.2.mul hg.2)
    refine ⟨_, ?_, Eventually.of_forall fun i => mult_triples (Z i) (f i) (g i) (X i)⟩
    convert H using 1
    ring
  · change B.s.Has (fun i => ((triples (Z i) (f i) (g i)).image (fun t => pair i t.1)).card) _
    simp only [first_image]
    exact hpair.1
  · intro side J
    rcases J.eq_empty_or_nonempty with rfl|hj
    · have H := hpair.2.mul (hf.2.mul hg.2)
      refine ⟨_, ?_, _, H, Eventually.of_forall fun i => ?_⟩
      · simp only [card_empty,Nat.cast_zero,mul_zero,sub_zero]
        linarith only
      · apply le_trans _ (mult_triples (Z i) (f i) (g i) (pair i))
        exact refine_mult _ _ _ fun t z h => (Prod.mk.inj h).1
    cases side
    · have H := ((neg_cost F hreg hn J.toRight).mul joint).mul (pos_cost F hreg y p S (keep J))
      have ht := rate my mx hm (hn.root F) hb he F.d J hj
      rw [show 3*F.d - F.r.H ({y} ∪ S.image p) - F.r.H ({x} ∪ S.image p) =
        3*F.d - F.r.H ({x} ∪ S.image p) - F.r.H ({y} ∪ S.image p) by ring] at ht
      refine ⟨_, ht, _, H, Eventually.of_forall fun i => ?_⟩
      apply le_trans (test (U i) (fun t => pair i t.1) S (coords F p i) (coords F n i)
        (fun t => t.2.2) (fun t => t.2.1) J)
      exact triples_multiplicity_swap_bound (Z i) (X i) (Y i) (R i) (pair i)
        (mask F p (keep J) i) (mask F n J.toRight i) (fun _ _ _ _ h => Prod.mk.inj h)
    · have H := ((neg_cost F hreg hn' J.toRight).mul joint).mul (pos_cost F hreg x p S (keep J))
      refine ⟨_, rate mx my hm (hn'.root F) hb he F.d J hj, _, H, Eventually.of_forall fun i => ?_⟩
      apply le_trans (test (U i) (fun t => pair i t.1) S (coords F p i) (coords F n' i)
        (fun t => t.2.1) (fun t => t.2.2) J)
      exact triples_multiplicity_bound (Z i) (X i) (Y i) (R i) (pair i)
        (mask F p (keep J) i) (mask F n' J.toRight i) (fun _ _ _ _ h => Prod.mk.inj h)
  · filter_upwards [hc,hd] with i hi hi'
    rintro ⟨w,u,v⟩ hw
    obtain ⟨hw,hu,hv,ef,eg⟩ := mem_triples.mp hw
    exact ⟨hne i w hw, cancel_words (m:=(B.T i).n) (c:=c) (d:=d)
      (le_trans (by decide : 2 ≤ 4) (B.T i).size) S (coords F p i) (coords F n i)
      (coords F n' i) (X i) (Y i) ef eg (hi u (hz i hu)) (hi' v (hz i hv))⟩

theorem no_repeat {ε : ℝ} (hb : 0 < b) (hgap : b+16*ε < α) (hδ : 0 < δ)
    (E : Expansion B.s B.T) (Q : Square E) : Q.Excludes b ε := by
  intro e he heε j l u v S T hjl mx my mx' my'
  have ha : b+16*e < α := by linarith
  rcases dense_or B.s Q.F.S
    (fun i w => Q.F.L i w (Q.x j u) ≠ Q.F.L i w (Q.x l v))
    (fun i w => Q.F.L i w (Q.x j (!u)) ≠ Q.F.L i w (Q.x l (!v)))
    (Q.diff j l hjl u v) with ⟨Z,hz,hd,hne⟩ | ⟨Z,hz,hd,hne⟩
  · exact cannot_match B hb he ha hδ Q.F (Q.mem j u) (Q.mem l v) (Q.minus j u) (Q.minus l v)
      (Q.eqn j u) (Q.eqn l v) mx my hz (Q.F.reg.restrict hz hd) hne
  · exact cannot_match B hb he ha hδ Q.F (Q.mem j (!u)) (Q.mem l (!v)) (Q.minus j (!u))
      (Q.minus l (!v)) (Q.eqn j (!u)) (Q.eqn l (!v)) mx' my' hz (Q.F.reg.restrict hz hd) hne

end Green27.M4.Trail
