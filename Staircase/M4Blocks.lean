import Staircase.M4Pairs

/-! Components of actual sums. We join sums differing by at most
four offsets. This can join more pairs than the intersection graph of §5,
but all component diameters are still bounded by four times |A+A|. -/
namespace Green27.M4
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {E V A : Finset G}

lemma ball_mono {i j : ℕ} (h : i ≤ j) : ball i E ⊆ ball j E :=
  nsmul_subset_nsmul (Subset.refl _) (zero_signed E) h

lemma ball_add {i j : ℕ} {x y : G} (hx : x ∈ ball i E) (hy : y ∈ ball j E) :
    x + y ∈ ball (i+j) E := by
  rw [ball,add_nsmul]
  exact add_mem_add hx hy

lemma ball_sub {i j : ℕ} {x y : G} (hx : x ∈ ball i E) (hy : y ∈ ball j E) :
    x - y ∈ ball (i+j) E := by
  rw [sub_eq_add_neg]
  exact ball_add hx (neg_ball hy)

lemma ball_one {x : G} (h : x ∈ E) : x ∈ ball 1 E := by
  rw [ball,one_smul]
  exact mem_insert_of_mem (mem_union_left _ h)

def ClosedUnder (V E U : Finset G) : Prop :=
  ∀ x ∈ U, ∀ y ∈ V, y - x ∈ ball 4 E → y ∈ U

def component (V E : Finset G) : Setoid G where
  r x y := ∀ U, ClosedUnder V E U → (x ∈ U ↔ y ∈ U)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h _ hU => (h _ hU).symm,
    fun h h' _ hU => (h _ hU).trans (h' _ hU)⟩

lemma adjacent {x y : G} (hx : x ∈ V) (hy : y ∈ V) (hd : y - x ∈ ball 4 E) :
    (component V E).r x y := by
  intro U hU
  exact ⟨fun h => hU _ h _ hy hd,fun h => hU _ h _ hx (by simpa using neg_ball hd)⟩

lemma diameter {x y : G} (hx : x ∈ V) (hy : y ∈ V)
    (h : (component V E).r x y) : y - x ∈ ball (4*V.card) E := by
  let S (j : ℕ) := V.filter (fun z => z - x ∈ ball (4*j) E)
  have start (j) : x ∈ S j := mem_filter.mpr ⟨hx,by rw [sub_self]; exact zero_ball ..⟩
  have step (j) (hn : y ∉ S j) : S j ⊂ S (j+1) := by
    have sub : S j ⊆ S (j+1) := by
      intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨hz,ball_mono (by omega) he⟩
    refine ⟨sub,fun he => hn ((h (S j) ?_).mp (start j))⟩
    intro a ha b hb hd
    apply he
    refine mem_filter.mpr ⟨hb,?_⟩
    have hm := ball_add hd (mem_filter.mp ha).2
    rwa [sub_add_sub_cancel, show 4 + 4*j = 4*(j+1) by omega] at hm
  have grow (j : ℕ) (hn : y ∉ S j) : j+1 ≤ (S j).card := by
    induction j with
    | zero => exact card_pos.mpr ⟨_,start 0⟩
    | succ j ih =>
      have hn' : y ∉ S j := by
        intro h'
        exact hn (mem_filter.mpr ⟨hy,ball_mono (by omega) (mem_filter.mp h').2⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn') (card_lt_card (step j hn')))
  by_contra hn
  have hh := grow V.card (fun hs => hn (mem_filter.mp hs).2)
  exact Nat.not_succ_le_self _ (hh.trans (card_filter_le _ _))

/-- A local additive coordinate is only needed for one offset at a time.
It must be a function of the group element, and injective on offsets. -/
structure Chart (E : Finset G) (L : ℕ) where
  w : G → ℝ
  inj : Set.InjOn w E
  add : ∀ x ∈ ball L E, ∀ e ∈ E, w (x+e) = w x + w e

def Classes (R E : Finset G) (L : ℕ) : Prop :=
  ∃ c : Setoid G,
    (∀ a ∈ R, ∀ b ∈ R, ∀ u ∈ R, ∀ v ∈ R, c.r (a+b) (u+v) →
      a+b-(u+v) ∈ ball L E) ∧
    ∀ a ∈ R, ∀ b ∈ R, ∃ x : Fin 4 → Bool → G,
      (∀ j t, x j t ∈ R) ∧ (∀ j, c.r (a+b) (x j false + x j true)) ∧ DistinctPairs x

theorem block_classes {R : Finset G} {L : ℕ} (h : Four A)
    (rep : G → G) (hr : R ⊆ A) (hr' : ∀ a ∈ A, rep a ∈ R)
    (hoff : ∀ a ∈ A, a - rep a ∈ E) (hL : 4*(A+A).card ≤ L)
    (chart : Chart E L) : Classes R E L := by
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
  · intro j k hj heq
    apply hd j k hj
    rcases heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact .inl ⟨uniq _ _ _ _ (hx j _) (hx j _) (hx k _) (hx k _) (hh j) (hh k) h₁,
        uniq _ _ _ _ (hx j _) (hx j _) (hx k _) (hx k _) (hh' j) (hh' k) h₂⟩
    · exact .inr ⟨uniq _ _ _ _ (hx j _) (hx j _) (hx k _) (hx k _) (hh j) (hh' k) h₁,
        uniq _ _ _ _ (hx j _) (hx j _) (hx k _) (hx k _) (hh' j) (hh k) h₂⟩

end Green27.M4
