import Staircase.M4Tables
import Staircase.BallChart
import Staircase.CollisionFour

/-! PROVED. Block classes and tables with any prescribed number of
unordered representations. -/

namespace Green27.M4.Trail
open Finset Real
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def Classes (k : ℕ) (R E : Finset G) (L : ℕ) : Prop :=
  ∃ c : Setoid G,
    (∀ a ∈ R, ∀ b ∈ R, ∀ u ∈ R, ∀ v ∈ R, c.r (a+b) (u+v) →
      a+b-(u+v) ∈ ball L E) ∧
    ∀ a ∈ R, ∀ b ∈ R, ∃ x : Fin k → Bool → G,
      (∀ j t, x j t ∈ R) ∧ (∀ j, c.r (a+b) (x j false + x j true)) ∧
      ∀ j l, j ≠ l → ¬ SamePair (x j) (x l)

theorem block_classes {A R E : Finset G} {k L : ℕ} (h : AtLeast k A)
    (rep : G → G) (hr : R ⊆ A) (hr' : ∀ a ∈ A, rep a ∈ R)
    (hoff : ∀ a ∈ A, a - rep a ∈ E) (hL : 4*(A+A).card ≤ L)
    (chart : Chart E L) : Classes k R E L := by
  classical
  let V := A+A
  let c := component V E
  refine ⟨c,?_,?_⟩
  · intro a ha b hb u hu v hv he
    exact ball_mono hL (diameter (add_mem_add (hr hu) (hr hv))
      (add_mem_add (hr ha) (hr hb)) (c.symm he))
  intro a ha b hb
  let s := a+b
  have hs : s ∈ V := add_mem_add (hr ha) (hr hb)
  let U := V.filter (fun z => c.r s z)
  have hU : U.Nonempty := ⟨s,mem_filter.mpr ⟨hs,c.refl _⟩⟩
  obtain ⟨t,ht,hmax⟩ := U.exists_max_image (fun z => chart.w (z-s)) hU
  obtain ⟨htV,hst⟩ := mem_filter.mp ht
  have near (z) (hz : z ∈ U) : z-s ∈ ball L E :=
    ball_mono hL (diameter hs (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  have top (u v : G) (hu : u ∈ A) (hv : v ∈ A) (he : u+v = t)
      (z : G) (hz : z ∈ A) (hrz : rep u = rep z) :
      chart.w (z - rep z) ≤ chart.w (u - rep u) := by
    have hd : z+v-t ∈ ball 4 E := by
      rw [← he, add_sub_add_right_eq_sub]
      have hh := ball_sub (ball_one (hoff z hz)) (ball_one (hoff u hu))
      rw [hrz,sub_sub_sub_cancel_right] at hh
      exact ball_mono (by decide) hh
    have hm : z+v ∈ U := mem_filter.mpr ⟨add_mem_add hz hv,
      c.trans hst (adjacent htV (add_mem_add hz hv) hd)⟩
    have h1 := chart.add _ (near _ hm) _ (hoff u hu)
    have h2 := chart.add _ (near _ ht) _ (hoff z hz)
    have h3 : z+v-s+(u-rep u) = t-s+(z-rep z) := by rw [← he,hrz]; abel
    rw [h3,h2] at h1
    have h4 : chart.w (z+v-s) ≤ chart.w (t-s) := hmax _ hm
    linarith
  have uniq (u v z y : G) (hu : u ∈ A) (hv : v ∈ A) (hz : z ∈ A) (hy : y ∈ A)
      (he : u+v = t) (he' : z+y = t) (hrz : rep u = rep z) : u = z := by
    have hw := le_antisymm (top z y hz hy he' u hu hrz.symm) (top u v hu hv he z hz hrz)
    have hd := chart.inj (hoff u hu) (hoff z hz) hw
    rw [hrz] at hd
    exact sub_left_injective hd
  obtain ⟨u,hu,v,hv,huv⟩ := mem_add.mp htV
  obtain ⟨x,hx,he,hd⟩ := h u hu v hv
  have hh (j) := (he j).trans huv
  have hh' (j) := (add_comm _ _).trans (hh j)
  refine ⟨fun j i => rep (x j i), fun j i => hr' _ (hx j i), ?_, ?_⟩
  · intro j
    apply c.trans hst
    apply adjacent htV (add_mem_add (hr (hr' _ (hx j false))) (hr (hr' _ (hx j true))))
    have hq := neg_ball (ball_add (ball_one (hoff _ (hx j false))) (ball_one (hoff _ (hx j true))))
    rw [show rep (x j false) + rep (x j true) - t =
      -((x j false - rep (x j false)) + (x j true - rep (x j true))) by rw [← hh j]; abel]
    exact ball_mono (by decide) hq
  · intro j l hj heq
    apply hd j l hj
    rcases heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl ⟨uniq _ _ _ _ (hx j _) (hx j _) (hx l _) (hx l _) (hh j) (hh l) h₁,
        uniq _ _ _ _ (hx j _) (hx j _) (hx l _) (hx l _) (hh' j) (hh' l) h₂⟩
    · exact .inr ⟨uniq _ _ _ _ (hx j _) (hx j _) (hx l _) (hx l _) (hh j) (hh' l) h₁,
        uniq _ _ _ _ (hx j _) (hx j _) (hx l _) (hx l _) (hh' j) (hh l) h₂⟩

private theorem rotate {α : Type*} [Finite α] {k : ℕ} [NeZero k]
    (h : ∃ g : Fin k → α, Function.Injective g) :
    ∃ e : Fin k → α ≃ α, (∀ x, e 0 x = x) ∧ ∀ x, Function.Injective (fun j => e j x) := by
  classical
  let := Fintype.ofFinite α
  obtain ⟨g,hg⟩ := h
  let n := Fintype.card α
  have hn : k ≤ n := by simpa [n] using Fintype.card_le_of_injective g hg
  have : NeZero n := ⟨(lt_of_lt_of_le (NeZero.pos k) hn).ne'⟩
  let u : α ≃ ZMod n := (Fintype.equivFin α).trans (ZMod.finEquiv n).toEquiv
  let v (j : Fin k) := ZMod.finEquiv n (Fin.castLE hn j)
  have hv : v 0 = 0 := by
    have hzero : Fin.castLE hn (0 : Fin k) = (0 : Fin n) := by
      apply Fin.ext
      simp
    exact (congrArg (fun j => ZMod.finEquiv n j) hzero).trans (ZMod.finEquiv n).map_zero
  refine ⟨fun j => u.trans ((Equiv.addRight (v j)).trans u.symm),?_,?_⟩
  · intro x
    change u.symm (u x + v 0) = x
    simp [hv]
  · intro x i j he
    change u.symm (u x + v i) = u.symm (u x + v j) at he
    exact Fin.ext (congrArg (@Fin.val n) ((ZMod.finEquiv n).injective
      (add_left_cancel (u.symm.injective he))))

private theorem successors {α β : Type*} [Finite α] {k : ℕ} [NeZero k] (f : α → β)
    (h : ∀ x : α, ∃ g : Fin k → α, Function.Injective g ∧ ∀ i, f (g i) = f x) :
    ∃ σ : Fin k → α ≃ α, (∀ x, σ 0 x = x) ∧
      (∀ x, Function.Injective (fun j => σ j x)) ∧ ∀ j x, f (σ j x) = f x := by
  classical
  let F : α → Set.range f := Set.rangeFactorization f
  have ht (y : Set.range f) : ∃ g : Fin k → {x // F x = y}, Function.Injective g := by
    obtain ⟨y,x,rfl⟩ := y
    obtain ⟨g,hg,hg'⟩ := h x
    exact ⟨fun i => ⟨g i,Subtype.ext (hg' i)⟩,fun i j he => hg (congrArg Subtype.val he)⟩
  choose e he hi using fun y => rotate (ht y)
  let u := Equiv.sigmaFiberEquiv F
  let σ (j : Fin k) := u.symm.trans ((Equiv.sigmaCongrRight (fun y => e y j)).trans u)
  have heq (j : Fin k) (x : α) : σ j x = (e (F x) j ⟨x,rfl⟩).val := rfl
  refine ⟨σ,?_,?_,?_⟩
  · intro x; rw [heq,he]
  · intro x i j hh
    exact hi (F x) ⟨x,rfl⟩ (Subtype.ext hh)
  · intro j x
    rw [heq]
    exact congrArg Subtype.val (e (F x) j ⟨x,rfl⟩).property

structure Tables (k : ℕ) [NeZero k] (R E : Finset G) (N : ℕ) where
  σ : Fin k → Sym2 R ≃ Sym2 R
  start : ∀ x, σ 0 x = x
  disjoint : ∀ x, Function.Injective (fun j => σ j x)
  err : ∀ j x, pairSum R x - pairSum R (σ j x) ∈ ball N E

section
variable {R E : Finset G} {N k : ℕ} [NeZero k]

theorem Classes.tables (h : Classes k R E N) : Nonempty (Tables k R E N) := by
  classical
  obtain ⟨c,hd,hc⟩ := h
  let f : Sym2 R → Quotient c := fun x => Quotient.mk c (pairSum R x)
  have ht (x : Sym2 R) : ∃ g : Fin k → Sym2 R, Function.Injective g ∧ ∀ i, f (g i) = f x := by
    induction x using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨z,hz,he,hn⟩ := hc _ a.prop _ b.prop
      let w (i : Fin k) (t : Bool) : R := ⟨z i t,hz i t⟩
      refine ⟨fun i => s(w i false,w i true),?_,fun i => Quotient.sound (c.symm (he i))⟩
      intro i j hij
      by_contra ne
      apply hn i j ne
      exact (Sym2.eq_iff.mp hij).imp (fun h => ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
        (fun h => ⟨congrArg Subtype.val h.1,congrArg Subtype.val h.2⟩)
  obtain ⟨σ,h0,hi,he⟩ := successors f ht
  refine ⟨⟨σ,h0,hi,?_⟩⟩
  intro j x
  have hx : c.r (pairSum R x) (pairSum R (σ j x)) := Quotient.exact (he j x).symm
  generalize σ j x = y at *
  induction x using Sym2.inductionOn with
  | _ a b =>
    induction y using Sym2.inductionOn with
    | _ u v => exact hd _ a.prop _ b.prop _ u.prop _ v.prop hx

noncomputable def Tables.row (T : Tables k R E N) (j : Fin k) (x : R × R) : R × R :=
  (T.σ j s(x.1,x.2)).out

lemma Tables.row_eq (T : Tables k R E N) (j : Fin k) (x : R × R) :
    s((T.row j x).1,(T.row j x).2) = T.σ j s(x.1,x.2) :=
  Sym2.mk_fst_out_snd_out _

lemma Tables.pair_fiber (T : Tables k R E N) (j : Fin k) (y : R × R) :
    (univ.filter (fun x => T.row j x = y)).card ≤ 2 := by
  let u := (T.σ j).symm s(y.1,y.2)
  apply (card_le_card (t := {u.out,u.out.swap}) _).trans
  · exact (card_insert_le ..).trans (by simp)
  intro x hx
  have he := T.row_eq j x
  rw [(mem_filter.mp hx).2] at he
  have hh : s(x.1,x.2) = s(u.out.1,u.out.2) := by
    rw [Sym2.mk_fst_out_snd_out]
    exact ((T.σ j).symm_apply_eq.mpr he).symm
  simpa only [mem_insert, mem_singleton] using Sym2.mk_eq_mk_iff.mp hh

end


/- The offset argument works in an arbitrary finite group. These are
the group-valued versions of M4Iteration.Blocks and M4Merge.new_blocks. -/
noncomputable section
structure Parts (A : Finset G) where
  R : Finset G
  E : Finset G
  rep : G → G
  sub : R ⊆ A
  mem : ∀ x ∈ A, rep x ∈ R
  off : ∀ x ∈ A, x - rep x ∈ E
  zero : 0 ∈ E
  size : E.card ≤ A.card

def Parts.H {A : Finset G} (B : Parts A) (a : ℕ) :=
  log (ball (A.card^a) B.E).card

variable {A : Finset G}

lemma Parts.H_mono (B : Parts A) (hn : 4 ≤ A.card) {a b : ℕ} (h : a ≤ b) :
    B.H a ≤ B.H b := by
  have hz : (ball (A.card^a) B.E).Nonempty := ⟨_,zero_ball ..⟩
  exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr hz))
    (Nat.cast_le.mpr (card_le_card (ball_mono (Nat.pow_le_pow_right (by omega) h))))

omit [DecidableEq G] in
lemma Parts.pos (B : Parts A) (ha : A.Nonempty) : 0 < B.R.card := by
  obtain ⟨x,hx⟩ := ha
  exact card_pos.mpr ⟨_, B.mem _ hx⟩

def partsInit (ha : A.Nonempty) : Parts A where
  R := A
  E := {0}
  rep := id
  sub := Subset.refl _
  mem := fun _ h => h
  off := by simp
  zero := by simp
  size := by simpa using card_pos.mpr ha

lemma partsInit_zero (ha : A.Nonempty) (a : ℕ) : (partsInit ha).H a = 0 := by
  have hz : signed ({0} : Finset G) = 0 := by
    ext x
    simp [signed]
  simp [Parts.H,partsInit,ball,hz]

lemma new_parts {A U D : Finset G} (B : Parts A) (ha : A.Nonempty)
    (hU : U ⊆ B.R) (h : ∀ x ∈ B.R, ∃ y ∈ U, x-y ∈ signed D) :
    ∃ B' : Parts A, B'.R = U ∧ B'.E ⊆ B.E + signed D := by
  classical
  choose! f hf hd using h
  let g (x : G) := if x ∈ U then x else f (B.rep x)
  let E := A.image (fun x => x - g x)
  have hz : 0 ∈ E := by
    obtain ⟨x,hx⟩ := ha
    have hu := hf _ (B.mem _ hx)
    exact mem_image.mpr ⟨_,B.sub (hU hu),by simp [g,hu]⟩
  have hg (x) (hx : x ∈ A) : g x ∈ U := by
    unfold g; split
    · assumption
    · exact hf _ (B.mem _ hx)
  refine ⟨⟨U,E,g,hU.trans B.sub,hg,fun _ hx => mem_image_of_mem _ hx,hz,card_image_le⟩,rfl,?_⟩
  intro z hZ
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hZ
  unfold g
  split
  · rw [sub_self]
    exact mem_add.mpr ⟨_,B.zero,_,zero_signed D,add_zero _⟩
  · have hm := add_mem_add (B.off _ hx) (hd _ (B.mem _ hx))
    rwa [sub_add_sub_cancel] at hm


end

theorem Parts.classes {G : Type} [AddCommGroup G] [DecidableEq G] [Finite G]
    {k : ℕ} {A : Finset G} (B : Parts A) (hA : AtLeast k A) (hn : 4 ≤ A.card)
    (hp : 32 * (B.H 16 + 1) * log (2*A.card) < log (Nat.card G).minFac) :
    Classes k B.R B.E (A.card^4) := by
  obtain ⟨coord⟩ := Coincidence.ball_chart hn B.size hp
  apply block_classes hA B.rep B.sub B.mem B.off _ coord
  calc
    _ ≤ 4 * (A.card * A.card) := Nat.mul_le_mul_left _ card_add_le
    _ ≤ (A.card * A.card) * (A.card * A.card) :=
      Nat.mul_le_mul_right _ (by nlinarith)
    _ = _ := by ring

end Green27.M4.Trail
