module

public import SpotProgram.Blocks

@[expose] public section

/-!
# Many forced displacements at once

Mark just two digits for a displacement d of weight a. If d is a move
at every short comparison to x, these marks reach 3a² consecutive
positions at cost four. In a rectifiable neighborhood, the displacement
of largest absolute increment separates successive layers.
-/

namespace Spot.Blueprint.Rays
open Finset
open scoped Classical Pointwise
noncomputable section

variable {p : ℕ} {A P C E : Finset (ZMod p)} {x d e : ZMod p}
  {a b n i t : ℕ}

def digits (d : ZMod p) (a : ℕ) : Finset (ZMod p) :=
  ((range a).image fun i => i • d) ∪ ((range (3*a)).image fun j => (a*j) • d)

theorem digits_card : (digits d a).card ≤ 4*a := by
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (by rw [card_range,card_range]; omega))

def Registered (A P : Finset (ZMod p)) (d : ZMod p) (a : ℕ) : Prop :=
  ∀ y ∈ A, ∀ z ∈ A, z-y ∈ digits d a → Linked P y z

theorem zero (hx : x ∈ A) : x ∈ comparable A P 4 x :=
  mem_comparable.mpr ⟨hx,{x},singleton_subset_iff.mpr hx,by simp,by simp,
    by simp,0,by simp⟩

/-- Every prefix is available and compared to x on at most four labels.
The proof for each prefix only uses the existence of earlier points. -/
theorem Registered.run (h : Registered A P d a) (hx : x ∈ A)
    (hc : C ⊆ A) (hs : ∀ z ∈ comparable A P 4 x, z+d ∈ C) (hn : n < 3*(a*a)) :
    x+n • d ∈ comparable A P 4 x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simpa [hz] using (zero (P:=P) hx)
    have hnx : x+n • d ∈ A := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
      rw [succ_nsmul,← add_assoc]
      exact hc (hs _ (ih i (by omega) (by omega)))
    have ha : 0 < a := by by_contra! h; rw [show a = 0 by omega] at hn; simp at hn
    have hq : n / a < 3*a := Nat.div_lt_of_lt_mul (by rw [show a*(3*a) = 3*(a*a) by ring]; exact hn)
    have hr : n % a < a := Nat.mod_lt _ ha
    have hrx : x+(n%a) • d ∈ A := by
      rcases (Nat.mod_le n a).eq_or_lt with he|he
      · rwa [he]
      exact (mem_comparable.mp (ih _ he (by omega))).1
    have h₁ : Linked P x (x+(n%a) • d) := h _ hx _ hrx (mem_union_left _
      (mem_image.mpr ⟨_,mem_range.mpr hr,(add_sub_cancel_left _ _).symm⟩))
    have h₂ : Linked P (x+(n%a) • d) (x+n • d) := by
      refine h _ hrx _ hnx (mem_union_right _ (mem_image.mpr ⟨_,mem_range.mpr hq,?_⟩))
      conv_rhs => lhs; rhs; rw [← Nat.div_add_mod n a,add_smul]
      abel
    exact mem_comparable.mpr ⟨hnx,(Compare.of_link hx hrx h₁).trans (Compare.of_link hrx hnx h₂)⟩

/-- An elementary summation of the quadratic tail. -/
theorem layers {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h : ∀ i : ℕ, (S.filter fun x => i < f x).card * ((i+1)*(i+1)) ≤ n) :
    (∑ x ∈ S, f x) ≤ 2*n := by
  let b := S.sup f
  have hs : (∑ x ∈ S, f x) = ∑ i ∈ range b, (S.filter fun x => i < f x).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    have hsub : range (f x) ⊆ range b := range_mono (le_sup hx)
    simp only [← mem_range,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
    simp
  let g := fun i : ℕ => (2:ℚ)*n/(i+1)
  have h' (i : ℕ) : ((S.filter fun x => i < f x).card : ℚ) ≤ g i - g (i+1) := by
    let M : ℚ := ((S.filter fun x => i < f x).card : ℚ)
    have hc : M*((i+1)*(i+1)) ≤ (n:ℚ) := by unfold M; exact_mod_cast h i
    have hi : M*(i+1)*(i+2) ≤ (2:ℚ)*n := calc
      _ ≤ 2*(M*((i+1)*(i+1))) := by
        nlinarith [mul_nonneg (show 0 ≤ M by unfold M; positivity)
          (show 0 ≤ (i:ℚ)*(i+1) by positivity)]
      _ ≤ _ := by linarith
    change M ≤ (2:ℚ)*n/(i+1) - (2:ℚ)*n/((↑(i+1:ℕ):ℚ)+1)
    push_cast
    field_simp
    linarith
  rw [hs]
  have hle := sum_le_sum (s:=range b) (fun i _ => h' i)
  rw [sum_range_sub'] at hle
  have hfinal := hle.trans (sub_le_self _ (show 0 ≤ g b by unfold g; positivity))
  simp only [g,Nat.cast_zero,zero_add,div_one] at hfinal
  exact_mod_cast hfinal


/-- Different layers of the longest-increment step are disjoint. -/
private theorem intervals (v w q : ℤ) (h : q ≠ 0) (hv : |v| ≤ |q|) (hw : |w| ≤ |q|)
    (hij : i < t) : (3:ℤ)*i*q+v ≠ 3*t*q+w := by
  intro he
  have ht : (i:ℤ)+1 ≤ t := by exact_mod_cast hij
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_of_neg h] at hv hw
    linarith [(abs_le.mp hv).1,(abs_le.mp hw).2,mul_le_mul_of_nonpos_right ht h.le]
  · rw [abs_of_pos h] at hv hw
    linarith [(abs_le.mp hv).2,(abs_le.mp hw).1,mul_le_mul_of_nonneg_right ht h.le]

theorem growth (hx : x ∈ A) (hc : C ⊆ A) (hV : comparable A P 4 x ⊆ C)
    (hr : Rectifiable C) (hd : ∀ d ∈ E, d ≠ 0)
    (hm : ∀ d ∈ E, ∃ b ≥ a, Registered A P d b)
    (hs : ∀ d ∈ E, ∀ z ∈ comparable A P 4 x, z+d ∈ C) :
    E.card*(a*a) ≤ C.card := by
  by_cases hn : E.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨f,hf,he⟩ := hr
  let w := fun d => f (x+d) - f x
  obtain ⟨d,hD,hmax⟩ := E.exists_max_image (fun d => |w d|) hn
  have hx' := zero (P:=P) hx
  have hw : w d ≠ 0 := by
    intro h
    have e : x+d = x := hf (hs _ hD _ hx') (hV hx') (sub_eq_zero.mp h)
    exact hd _ hD (by simpa using e)
  obtain ⟨b,hb,hm⟩ := hm d hD
  have hp (i) (hi : i < 3*(a*a)) : x+i • d ∈ comparable A P 4 x :=
    hm.run hx hc (hs _ hD) (hi.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb)))
  have step (v) (hv : v ∈ E) (z) (hz : z ∈ comparable A P 4 x) :
      f (z+v) = f z + w v := by
    have h := (he _ (hs _ hv _ hz) _ (hV hx') _ (hV hz) _ (hs _ hv _ hx')).mp
      (by abel)
    unfold w
    omega
  have hpath (i) (hi : i < 3*(a*a)) : f (x+i • d) = f x + i*w d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [succ_nsmul,← add_assoc,step _ hD _ (hp i (by omega)),ih (by omega)]
      push_cast
      ring
  let F := fun r : ZMod p × ℕ => x+(3*r.2) • d + r.1
  have hval (v) (hv : v ∈ E) (i) (hi : i < a*a) :
      f (F (v,i)) = f x + (3*i*w d+w v) := by
    change f (x+(3*i) • d + v) = _
    rw [step _ hv _ (hp _ (by omega)),hpath _ (by omega)]
    push_cast
    ring
  rw [← card_range (a*a),← card_product]
  apply card_le_card_of_injOn F
  · rintro ⟨v,i⟩ h
    obtain ⟨hv,hi⟩ := mem_product.mp h
    exact hs _ hv _ (hp _ (by have := mem_range.mp hi; omega))
  rintro ⟨v,i⟩ h₁ ⟨r,j⟩ h₂ h
  obtain ⟨hv,hi⟩ := mem_product.mp h₁
  obtain ⟨hr,hj⟩ := mem_product.mp h₂
  have h' := congrArg f h
  rw [hval _ hv _ (mem_range.mp hi),hval _ hr _ (mem_range.mp hj)] at h'
  have heq := add_left_cancel h'
  rcases lt_trichotomy i j with ht|rfl|ht
  · exact (intervals _ _ _ hw (hmax _ hv) (hmax _ hr) ht heq).elim
  · exact Prod.ext (add_left_cancel h) rfl
  · exact (intervals _ _ _ hw (hmax _ hr) (hmax _ hv) ht heq.symm).elim


theorem Registered.mono (h : Registered A P d a) {G : Finset (ZMod p)} (hP : P ⊆ G) :
    Registered A G d a := by
  intro y hy z hz hm
  obtain ⟨u,hu,v,hv,e⟩ := h y hy z hz hm
  exact ⟨u,hP hu,v,hP hv,e⟩

section Weights

variable {ι : Type*} {D : ℕ} {F : Finset ι}

def freq (F : Finset ι) (g : ι → ZMod p) (d : ZMod p) :=
  (F.filter fun i => g i = d).card

theorem total (F : Finset ι) (g : ι → ZMod p) : ∑ d ∈ F.image g, freq F g d = F.card := by
  unfold freq
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun _ hi => mem_image_of_mem _ hi)]

theorem register (A : Finset (ZMod p)) (F : Finset ι) (g : ι → ZMod p) (hD : 0 < D) :
    ∃ Q ⊆ A, Q.card ≤ 8*(F.card/D) ∧ ∀ d ∈ F.image g, Registered A Q d (freq F g d / D) := by
  let w := fun d => freq F g d / D
  let B := (F.image g).biUnion fun d => digits d (w d)
  obtain ⟨Q,hQ,hc,h⟩ := mark_offsets A B
  refine ⟨Q,hQ,hc.trans ?_,?_⟩
  · have hw : ∑ d ∈ F.image g, w d ≤ F.card/D := by
      rw [Nat.le_div_iff_mul_le hD,sum_mul,← total F g]
      exact sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
    apply le_trans (Nat.mul_le_mul_left 2 (card_biUnion_le.trans
      (sum_le_sum (fun d (_ : d ∈ F.image g) => digits_card (d:=d) (a:=w d)))))
    rw [← mul_sum,← mul_assoc]
    exact Nat.mul_le_mul_left 8 hw
  intro d hd y hy z hz hm
  exact h _ hy _ hz (mem_biUnion.mpr ⟨d,hd,hm⟩)

/-- Arbitrarily nonuniform multiplicities are allowed. -/
theorem count {U : Finset ι} (hx : x ∈ A) (hc : C ⊆ A) (hV : comparable A P 4 x ⊆ C)
    (hr : Rectifiable C) (hU : U ⊆ F) (g : ι → ZMod p) (hD : 0 < D)
    (hm : ∀ d ∈ F.image g, Registered A P d (freq F g d / D))
    (h : ∀ i ∈ U, g i ≠ 0 ∧ ∀ z ∈ comparable A P 4 x, z+g i ∈ C) :
    U.card ≤ 3*C.card*D := by
  let E := U.image g
  have hv (d) (hd : d ∈ E) : d ≠ 0 ∧ ∀ z ∈ comparable A P 4 x, z+d ∈ C := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact h i hi
  have he : E.card ≤ C.card :=
    card_le_card_of_injOn (fun d => x+d)
      (fun d hd => (hv d hd).2 x (zero hx)) (fun _ _ _ _ h => add_left_cancel h)
  let w := fun d => freq F g d / D
  have hw : ∑ d ∈ E, w d ≤ 2*C.card := by
    apply layers
    intro i
    refine growth hx hc hV hr (fun d hd => (hv d (mem_filter.mp hd).1).1) ?_
      (fun d hd => (hv d (mem_filter.mp hd).1).2)
    intro d hd
    obtain ⟨h,hi⟩ := mem_filter.mp hd
    exact ⟨w d,hi,hm d (image_mono g hU h)⟩
  calc
    U.card = ∑ d ∈ E, freq U g d := (total _ _).symm
    _ ≤ ∑ d ∈ E, (w d + 1) * D := by
      apply sum_le_sum
      intro d _
      have hf : freq U g d ≤ freq F g d := card_le_card (filter_subset_filter _ hU)
      exact hf.trans (le_of_lt ((Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)))
    _ = ((∑ d ∈ E, w d) + E.card) * D := by simp [← sum_mul,sum_add_distrib]
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

end Weights
end
end Spot.Blueprint.Rays

