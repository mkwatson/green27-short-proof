import Staircase.M4Small

open Finset Real
open scoped Pointwise
namespace Green27.M4
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
    {R X Y A B D E F : Finset G} {n i j c : ℕ} {K L C η : ℝ}

lemma ball_inclusion (h : D ⊆ signed A) : ball i D ⊆ ball i A := by
  apply nsmul_subset_nsmul _ (zero_signed _) le_rfl
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact zero_signed _
  rcases mem_union.mp hx with hx | hx
  · exact h hx
  obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
  exact neg_signed (h hy)

lemma balls_mul (A : Finset G) (i j : ℕ) : ball i (ball j A) ⊆ ball (i*j) A := by
  have h : signed (ball j A) ⊆ ball j A := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact zero_ball ..
    rcases mem_union.mp hx with hx | hx
    · exact hx
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
    exact neg_ball hy
  unfold ball; rw [mul_smul]
  exact nsmul_subset_nsmul h (zero_ball ..) le_rfl

lemma split_balls (h : D ⊆ signed A + signed B) :
    ball i D ⊆ ball i A + ball i B := by
  have hz : 0 ∈ signed A + signed B :=
    mem_add.mpr ⟨_,zero_signed _,_,zero_signed _,add_zero _⟩
  unfold ball
  rw [← smul_add]
  apply nsmul_subset_nsmul _ hz le_rfl
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hz
  rcases mem_union.mp hx with hx | hx
  · exact h hx
  obtain ⟨y,hy,rfl⟩ := mem_neg.mp hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp (h hy)
  rw [neg_add]
  exact add_mem_add (neg_signed ha) (neg_signed hb)

/-- Condition (2) with the error radius and the log-size allowance
displayed separately for exact finite arithmetic. -/
def Cover (n : ℕ) (E D : Finset G) (i : ℕ) (K : ℝ) : Prop :=
  ∃ Z : Finset G, ball (n^4) D ⊆ Z + ball i E ∧ log Z.card ≤ K

lemma Cover.mono (h : Cover n E A i K) (hd : D ⊆ signed A) (hi : i ≤ j) (hk : K ≤ L) :
    Cover n E D j L := by
  obtain ⟨Z,hZ,hl⟩ := h
  exact ⟨Z,(ball_inclusion hd).trans (hZ.trans
    (add_subset_add (Subset.refl _) (ball_mono hi))), hl.trans hk⟩

lemma Cover.combine (ha : Cover n E A i K) (hb : Cover n E B j L)
    (hd : D ⊆ signed A + signed B) : Cover n E D (i+j) (K+L) := by
  obtain ⟨U,hu,hu'⟩ := ha
  obtain ⟨V,hv,hv'⟩ := hb
  have hh : ball (n^4) D ⊆ U+V + ball (i+j) E := by
    apply (split_balls hd).trans
    apply (add_subset_add hu hv).trans
    unfold ball; rw [add_add_add_comm,add_nsmul]
  refine ⟨U+V,hh,?_⟩
  obtain ⟨x,hx,_,_,_⟩ := mem_add.mp (hh (zero_ball ..))
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr (show (U+V).Nonempty from ⟨x,hx⟩))
  have hm : ((U+V).card:ℝ) ≤ U.card * (V.card:ℝ) := by exact_mod_cast card_add_le
  have hp' := hp.trans_le hm
  apply (log_le_log hp hm).trans
  rw [log_mul (left_ne_zero_of_mul hp'.ne') (right_ne_zero_of_mul hp'.ne')]
  exact add_le_add hu' hv'

lemma mem_signed {x : G} (hx : x ∈ D) : x ∈ signed D :=
  mem_insert_of_mem (mem_union_left _ hx)

lemma Cover.union (ha : Cover n E A i K) (hb : Cover n E B j L) :
    Cover n E (A ∪ B) (i+j) (K+L) := by
  apply ha.combine hb
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_add.mpr ⟨_,mem_signed h,_,zero_signed _,add_zero _⟩
  · exact mem_add.mpr ⟨_,zero_signed _,_,mem_signed h,zero_add _⟩

lemma Cover.add (ha : Cover n E A i K) (hb : Cover n E B j L) :
    Cover n E (A+B) (i+j) (K+L) :=
  ha.combine hb (add_subset_add (fun _ => mem_signed) (fun _ => mem_signed))

lemma Cover.sub (ha : Cover n E A i K) (hb : Cover n E B j L) :
    Cover n E (A-B) (i+j) (K+L) := by
  apply ha.combine hb
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  rw [sub_eq_add_neg]
  exact add_mem_add (mem_signed ha) (neg_signed (mem_signed hb))

lemma error_cover (n i : ℕ) (E : Finset G) : Cover n E (ball i E) (n^4*i) 0 := by
  exact ⟨0,by rw [zero_add]; exact balls_mul ..,by simp⟩

lemma small_cover (hn : 2 ≤ n) (E D : Finset G) :
    Cover n E D 0 ((2*(D.card:ℝ)+1)*4*log (2*n)) :=
  ⟨_, by unfold ball; rw [zero_smul,add_zero], small_ball_log D hn⟩

lemma few_incident (hn : ¬ Gain R E n c C η) (hx : X ⊆ R)
    (ht : ∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x-y ∈ F)
    (hF : Cover n E F (n^c) (C * (R.card:ℝ)^(2/5:ℝ) * log (2*n)^4)) :
    (X.card:ℝ) < η * R.card := by
  by_contra! hh
  obtain ⟨Z,hZ,hl⟩ := hF.mono (D := F ∩ (R-R))
    (fun _ h => mem_signed (mem_inter.mp h).1) le_rfl le_rfl
  refine hn ⟨_,X,Z,inter_subset_right,hx,hh,?_,hZ,hl⟩
  intro x hx'
  obtain ⟨y,hy,hne,hd⟩ := ht _ hx'
  exact ⟨y,hy,hne,mem_inter.mpr ⟨hd,sub_mem_sub (hx hx') hy⟩⟩

/-- Section 4.3. Singleton fibers are bounded by the number of
translations, and all other points have a partner at a covered difference. -/
lemma few_translates (hn : ¬ Gain R E n c C η) (hx : X ⊆ R) (ht : X ⊆ Y+F)
    (hF : Cover n E (F-F) (n^c) (C * (R.card:ℝ)^(2/5:ℝ) * log (2*n)^4)) :
    (X.card:ℝ) < Y.card + η * R.card := by
  classical
  let P (x : G) := ∃ y ∈ R, x ≠ y ∧ x-y ∈ F-F
  have hi := few_incident hn ((filter_subset P X).trans hx) (fun _ h => (mem_filter.mp h).2) hF
  have h (x) (hx : x ∈ X) : ∃ y ∈ Y, x-y ∈ F := by
    obtain ⟨y,hy,f,hf,rfl⟩ := mem_add.mp (ht hx)
    exact ⟨y,hy,by simpa⟩
  choose! f hf hg using h
  have hs : (X.filter (fun x => ¬ P x)).card ≤ Y.card := by
    apply card_le_card_of_injOn f
    · exact fun x h => hf x (mem_filter.mp h).1
    intro x hx' y hy' he
    obtain ⟨hx',hnp⟩ := mem_filter.mp hx'
    have hy := (mem_filter.mp hy').1
    by_contra ne
    apply hnp
    refine ⟨y,hx hy,ne,?_⟩
    have hsub := sub_mem_sub (hg x hx') (hg y hy)
    rwa [he,sub_sub_sub_cancel_right] at hsub
  have hc := card_filter_add_card_filter_not (s := X) P
  have hxy : (X.card:ℝ) ≤ Y.card + ((X.filter P).card:ℝ) := by exact_mod_cast (by omega :
    X.card ≤ Y.card + (X.filter P).card)
  linarith

end Green27.M4
