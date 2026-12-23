module

public import SpotProgram.Rays

@[expose] public section

/-!
# A bounded gap in a progression is allowed

A point at position i is replaced by an available point in [i,i+s).
Using the same two-digit representation as for pairs, each jump is
specified up to the errors at its two ends.
-/

namespace Spot.Blueprint.Gaps
open Finset
open scoped Classical Pointwise
noncomputable section

variable {p : ℕ} {A P C J E : Finset (ZMod p)} {x y d z : ZMod p} {s a k i n : ℕ}

/-- It suffices to specify one end of a containing progression. -/
def End (J : Finset (ZMod p)) (s : ℕ) (d : ZMod p) : Prop :=
  d ≠ 0 ∧ ∃ y ∈ J, ∀ v ∈ J, y ≠ v → ∃ k, 0 < k ∧ k ≤ s ∧ y-v = k • d

def Moves (A P C : Finset (ZMod p)) (x : ZMod p) (s : ℕ) (d : ZMod p) : Prop :=
  d ≠ 0 ∧ ∀ z ∈ comparable A P 4 x, ∃ k, 0 < k ∧ k ≤ s ∧ z+k • d ∈ C

theorem End.moves (h : End J s d)
    (he : ∀ z ∈ comparable A P 4 x, ∀ y ∈ J, SplitIn C J z y) : Moves A P C x s d := by
  obtain ⟨hd,y,hy,hm⟩ := h
  refine ⟨hd,?_⟩
  intro z hz
  obtain ⟨u,hu,v,hv,e,hn⟩ := he z hz y hy
  obtain ⟨k,hk,hks,h⟩ := hm _ hv hn
  exact ⟨k,hk,hks,by rwa [← h,← add_sub_assoc,e,add_sub_cancel_right]⟩

def digits (d : ZMod p) (s a : ℕ) :=
  ((range a ×ˢ range s).image fun t => (t.1+t.2) • d) ∪
  ((range (4*s*a) ×ˢ (range s ×ˢ range s)).image fun t =>
    (a*t.1) • d + t.2.1 • d - t.2.2 • d)

theorem digits_card : (digits d s a).card ≤ (s+4*s*(s*s))*a := by
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add card_image_le card_image_le).trans
  simp only [card_product,card_range]
  exact le_of_eq (by ring)

def Registered (A P : Finset (ZMod p)) (d : ZMod p) (s a : ℕ) : Prop :=
  ∀ y ∈ A, ∀ z ∈ A, z-y ∈ digits d s a → Linked P y z

theorem Registered.mono {Q : Finset (ZMod p)} (h : Registered A P d s a) (hP : P ⊆ Q) :
    Registered A Q d s a := by
  intro y hy z hz hm
  obtain ⟨u,hu,v,hv,e⟩ := h y hy z hz hm
  exact ⟨u,hP hu,v,hP hv,e⟩

private theorem Registered.compare (h : Registered A P d s a) (hx : x ∈ A)
    (hi : i < 4*s*(a*a)) {l r : ℕ} (hl : l < s) (hr : r < s)
    (hy : x+(i%a+l) • d ∈ A) (hz : x+(i+r) • d ∈ A) :
    x+(i+r) • d ∈ comparable A P 4 x := by
  have ha : 0 < a := by by_contra! h; rw [show a = 0 by omega] at hi; simp at hi
  have hq : i/a < 4*s*a := Nat.div_lt_of_lt_mul (by rw [show a*(4*s*a)=4*s*(a*a) by ring]; exact hi)
  have h₁ : Linked P x (x+(i%a+l) • d) := by
    apply h _ hx _ hy
    exact mem_union_left _ (mem_image.mpr ⟨(i%a,l),mem_product.mpr
      ⟨mem_range.mpr (Nat.mod_lt i ha),mem_range.mpr hl⟩,(add_sub_cancel_left _ _).symm⟩)
  have h₂ : Linked P (x+(i%a+l) • d) (x+(i+r) • d) := by
    apply h _ hy _ hz
    apply mem_union_right
    refine mem_image.mpr ⟨(i/a,r,l),mem_product.mpr ⟨mem_range.mpr hq,
      mem_product.mpr ⟨mem_range.mpr hr,mem_range.mpr hl⟩⟩,?_⟩
    change (a*(i/a)) • d + r • d - l • d = _
    have he : i • d = (a*(i/a)) • d + (i%a) • d := by rw [← add_smul,Nat.div_add_mod]
    rw [add_smul i r,he,add_smul (i%a) l]
    abel
  exact mem_comparable.mpr ⟨hz,(Compare.of_link hx hy h₁).trans (Compare.of_link hy hz h₂)⟩

/-- Integer chart linear on the specified small steps. -/
def Chart (C E : Finset (ZMod p)) (s : ℕ) (f : ZMod p → ℤ) :=
  (∀ d ∈ E, d ≠ 0 → f d ≠ 0) ∧
  ∀ z ∈ C, ∀ d ∈ E, ∀ k : ℕ, k ≤ s → z+k • d ∈ C → f (z+k • d) = f z + k*f d

variable {f : ZMod p → ℤ}

theorem Registered.run (h : Registered A P d s a) (hs : 0 < s) (hx : x ∈ A)
    (hc : C ⊆ A) (hV : comparable A P 4 x ⊆ C) (hm : Moves A P C x s d)
    (he : Chart C E s f) (hd : d ∈ E) (hi : i < 4*s*(a*a)) :
    ∃ r < s, x+(i+r) • d ∈ comparable A P 4 x ∧
      f (x+(i+r) • d) = f x + ((i+r:ℕ):ℤ)*f d := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hz : i = 0
    · exact ⟨0,hs,by simpa [hz] using (Rays.zero (P:=P) hx),by simp [hz]⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    obtain ⟨r,hr,hz,hf⟩ := ih i (by omega) (by omega)
    by_cases hr0 : r = 0
    case neg =>
      refine ⟨r-1,by omega,?_⟩
      rw [show i+1+(r-1) = i+r by omega]
      exact ⟨hz,hf⟩
    subst r
    simp only [Nat.add_zero] at hz hf
    obtain ⟨k,hk,hks,hu⟩ := hm.2 _ hz
    have hu' : x+(i+1+(k-1)) • d ∈ C := by
      rw [show i+1+(k-1) = i+k by omega,add_smul,← add_assoc]
      exact hu
    have hh : ∃ l < s, x+((i+1)%a+l) • d ∈ A := by
      rcases (Nat.mod_le (i+1) a).eq_or_lt with he|he
      · exact ⟨k-1,by omega,by rw [he]; exact hc hu'⟩
      obtain ⟨l,hl,hy,_⟩ := ih _ he (by omega)
      exact ⟨l,hl,(mem_comparable.mp hy).1⟩
    obtain ⟨l,hl,hy⟩ := hh
    refine ⟨k-1,by omega,h.compare hx hi hl (by omega) hy (hc hu'),?_⟩
    rw [show i+1+(k-1) = i+k by omega,add_smul,← add_assoc,he.2 _ (hV hz) _ hd k hks hu,hf]
    push_cast
    ring


variable [hp : Fact p.Prime]

/-- Place C and its possible step directions in the same short interval. -/
theorem chart (hn : E.Nonempty) (hd : ∀ d ∈ E, d ≠ 0)
    (hp' : (2*(s+2)+1)^(C.card+E.card) < p) :
    ∃ f, Chart C E s f := by
  let W := insert (0 : ZMod p) (C ∪ E)
  have h₀ : (0 : ZMod p) ∈ W := mem_insert_self _ _
  have hC : C ⊆ W := subset_union_left.trans (subset_insert _ _)
  have hE : E ⊆ W := subset_union_right.trans (subset_insert _ _)
  have hw : W.card-1 ≤ C.card+E.card := by
    have := card_insert_le (0 : ZMod p) (C ∪ E)
    have := card_union_le C E
    unfold W
    omega
  obtain ⟨o,ho,δ,hδ⟩ := orient_partner ⟨0,h₀⟩ (by omega : 0 < s+2)
    ((Nat.pow_le_pow_right (by omega : 0 < 2*(s+2)+1) hw).trans_lt hp')
  have hδ' : δ ≠ 0 := by
    obtain ⟨d,h⟩ := hn
    intro hz
    by_cases h' : o = 0
    · have hlt := (hδ d (hE h) (by rw [h']; exact (hd _ h).symm)).1
      simp [hz] at hlt
    have hlt := (hδ _ h₀ h').1
    simp [hz] at hlt
  let w := fun z => ((δ*(o-z)).val : ℤ)
  let f := fun z => w 0 - w z
  have cast (z) : (f z : ZMod p) = δ*z := by
    simp only [f,w,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
    ring
  have hb (z) (hz : z ∈ W) : ((s:ℤ)+2)*w z < p := by
    by_cases h : o = z
    · simp [w,h,hp.out.pos]
    unfold w
    exact_mod_cast (hδ _ hz h).2
  have ha (z) (hz : z ∈ W) : ((s:ℤ)+2)*|f z| < p := by
    have h₁ := hb 0 h₀
    have h₂ := hb z hz
    have h₃ : 0 ≤ ((s:ℤ)+2)*w z := by unfold w; positivity
    have h₄ : 0 ≤ ((s:ℤ)+2)*w 0 := by unfold w; positivity
    rcases le_total 0 (f z) with h|h
    · rw [abs_of_nonneg h]; unfold f; linarith
    · rw [abs_of_nonpos h]; unfold f; linarith
  refine ⟨f,fun d _ h h' => (mul_ne_zero hδ' h) (by rw [← cast,h']; simp),?_⟩
  intro z hz d hd k hk hu
  let u := z+k • d
  let e := f u - f z - k*f d
  have he : (e : ZMod p) = 0 := by
    simp only [e,Int.cast_sub,Int.cast_mul,Int.cast_natCast,cast,u,nsmul_eq_mul]
    ring
  suffices e = 0 by unfold e u at this; linarith
  by_contra h
  have hle := Int.le_of_dvd (abs_pos.mpr h)
    ((dvd_abs _ _).mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd e p).mp he))
  have hu' := ha u (hC hu)
  have hz' := ha z (hC hz)
  have hd' := ha d (hE hd)
  have hb' := mul_le_mul_of_nonneg_left hle (by positivity : (0:ℤ) ≤ (s:ℤ)+2)
  have hek : |e| ≤ |f u| + |f z| + s*|f d| := by
    refine (abs_sub _ _).trans (add_le_add (abs_sub _ _) ?_)
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hk) (abs_nonneg _)
  linarith only [hb',mul_le_mul_of_nonneg_left hek (by positivity : (0:ℤ) ≤ (s:ℤ)+2),
    hu',hz',mul_le_mul_of_nonneg_left hd'.le (Int.natCast_nonneg s)]


private theorem cancel {d e : ZMod p} (hk : 0 < k) (h : k < p) (he : k • d = k • e) :
    d = e := by
  rw [nsmul_eq_mul,nsmul_eq_mul] at he
  have h0 : (k : ZMod p) ≠ 0 := by
    intro h'
    have := congrArg ZMod.val h'
    rw [ZMod.val_natCast_of_lt h,ZMod.val_zero] at this
    omega
  exact mul_left_cancel₀ h0 he

theorem moves_bound (hx : x ∈ A) (hsp : s < p)
    (hm : ∀ d ∈ E, Moves A P C x s d) : E.card ≤ C.card*s := by
  choose! k h₁ h₂ h₃ using fun d hd => (hm d hd).2 x (Rays.zero hx)
  have hn : (Icc 1 s).card = s := by simp
  rw [← hn,← card_product]
  apply card_le_card_of_injOn (fun d => (x+k d • d,k d))
  · exact fun d hd => mem_product.mpr ⟨h₃ d hd,mem_Icc.mpr ⟨h₁ d hd,h₂ d hd⟩⟩
  intro d hd e _ h
  obtain ⟨he,he'⟩ := Prod.mk.inj h
  rw [← he'] at he
  exact cancel (h₁ _ hd) ((h₂ _ hd).trans_lt hsp) (add_left_cancel he)

/-- The displacement between consecutive chosen layers dominates the offsets
of both outgoing jumps. -/
private theorem apart {i j : ℕ} {v w q : ℤ} (h : q ≠ 0)
    (hv : |v| ≤ s*|q|) (hw : |w| ≤ s*|q|) (hij : i+2*s < j) :
    (i:ℤ)*q+v ≠ (j:ℤ)*q+w := by
  intro he
  have ht : (i:ℤ)+2*s < j := by exact_mod_cast hij
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_of_neg h] at hv hw
    linarith [(abs_le.mp hv).1,(abs_le.mp hw).2,mul_lt_mul_of_neg_right ht h]
  · rw [abs_of_pos h] at hv hw
    linarith [(abs_le.mp hv).2,(abs_le.mp hw).1,mul_lt_mul_of_pos_right ht h]

theorem growth (hs : 0 < s) (hsp : s < p)
    (hx : x ∈ A) (hc : C ⊆ A) (hV : comparable A P 4 x ⊆ C)
    (he : Chart C E s f)
    (hr : ∀ d ∈ E, ∃ b ≥ a, Registered A P d s b)
    (hm : ∀ d ∈ E, Moves A P C x s d) :
    E.card*(a*a) ≤ C.card*s := by
  by_cases hn : E.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨d,hd,hmax⟩ := E.exists_max_image (fun d => |f d|) hn
  have hn' := he.1 d hd (hm _ hd).1
  obtain ⟨b,hb,hr⟩ := hr d hd
  have hrun (i) (hi : i < a*a) :=
    hr.run hs hx hc hV (hm _ hd) he hd
      ((Nat.mul_lt_mul_of_pos_left hi (by positivity : 0 < 4*s)).trans_le
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul hb hb)))
  choose! r hrest hv hf using hrun
  let pos := fun i => 4*s*i+r i
  let z := fun i => x+pos i • d
  have hz (i) (hi : i < a*a) : z i ∈ comparable A P 4 x := hv i hi
  have hjump (i) (hi : i < a*a) (e) (h : e ∈ E) := (hm e h).2 _ (hz i hi)
  choose! k h₁ h₂ h₃ using hjump
  let u := fun (e : ZMod p) i => z i + k i e • e
  have hval (i) (hi : i < a*a) (e) (h : e ∈ E) :
      f (u e i) = f x + ((pos i:ℤ)*f d + k i e*f e) := by
    rw [← add_assoc,← show f (z i) = f x + (pos i:ℤ)*f d from hf _ hi]
    exact he.2 _ (hV (hz i hi)) _ h _ (h₂ _ hi _ h) (h₃ _ hi _ h)
  have hbnd (i) (hi : i < a*a) (e) (h : e ∈ E) : |(k i e:ℤ)*f e| ≤ s*|f d| := by
    rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul (Int.ofNat_le.mpr (h₂ _ hi _ h)) (hmax _ h)
      (abs_nonneg _) (Int.natCast_nonneg _)
  have hgap (i j) (hi : i < a*a) (hij : i < j) : pos i + 2*s < pos j := by
    have h := Nat.mul_le_mul_left (4*s) (show i+1 ≤ j from hij)
    rw [Nat.mul_add,Nat.mul_one] at h
    unfold pos
    have := hrest _ hi
    omega
  have hn : (Icc 1 s).card = s := by simp
  rw [← card_range (a*a),← card_product,← hn,← card_product]
  apply card_le_card_of_injOn (fun t => (u t.1 t.2,k t.2 t.1))
  · rintro ⟨e,i⟩ h
    obtain ⟨h,hi⟩ := mem_product.mp h
    replace hi := mem_range.mp hi
    exact mem_product.mpr ⟨h₃ _ hi _ h,mem_Icc.mpr ⟨h₁ _ hi _ h,h₂ _ hi _ h⟩⟩
  rintro ⟨e,i⟩ h₁' ⟨v,j⟩ h₂' h
  obtain ⟨he,hi⟩ := mem_product.mp h₁'
  obtain ⟨hw,hj⟩ := mem_product.mp h₂'
  replace hi := mem_range.mp hi
  replace hj := mem_range.mp hj
  obtain ⟨hu,hk⟩ := Prod.mk.inj h
  change u e i = u v j at hu
  change k i e = k j v at hk
  have h' := congrArg f hu
  rw [hval _ hi _ he,hval _ hj _ hw] at h'
  have heq := add_left_cancel h'
  rcases lt_trichotomy i j with ht|rfl|ht
  · exact (apart hn' (hbnd _ hi _ he) (hbnd _ hj _ hw) (hgap i j hi ht) heq).elim
  · unfold u at hu
    rw [← hk] at hu
    exact Prod.ext (cancel (h₁ _ hi _ he) ((h₂ _ hi _ he).trans_lt hsp)
      (add_left_cancel hu)) rfl
  · exact (apart hn' (hbnd _ hj _ hw) (hbnd _ hi _ he) (hgap j i hj ht) heq.symm).elim


section Weights

open Rays (freq total layers)
variable {ι : Type*} {D L : ℕ} {F : Finset ι}

omit hp in
theorem register (A : Finset (ZMod p)) (F : Finset ι) (g : ι → ZMod p) (s : ℕ) (hD : 0 < D) :
    ∃ Q ⊆ A, Q.card ≤ 2*(s+4*s*(s*s))*(F.card/D) ∧ ∀ d ∈ F.image g, Registered A Q d s (freq F g d / D) := by
  let w := fun d => freq F g d / D
  let B := (F.image g).biUnion fun d => digits d s (w d)
  obtain ⟨Q,hQ,hc,h⟩ := mark_offsets A B
  refine ⟨Q,hQ,hc.trans ?_,?_⟩
  · have hw : ∑ d ∈ F.image g, w d ≤ F.card/D := by
      rw [Nat.le_div_iff_mul_le hD,sum_mul,← total F g]
      exact sum_le_sum fun _ _ => Nat.div_mul_le_self _ _
    apply le_trans (Nat.mul_le_mul_left 2 (card_biUnion_le.trans
      (sum_le_sum (fun d (_ : d ∈ F.image g) => digits_card (s:=s) (d:=d) (a:=w d)))))
    rw [← mul_sum,← mul_assoc]
    exact Nat.mul_le_mul_left _ hw
  intro d hd y hy z hz hm
  exact h _ hy _ hz (mem_biUnion.mpr ⟨d,hd,hm⟩)

/-- Arbitrarily nonuniform multiplicities are allowed. -/
theorem count {U : Finset ι} (hx : x ∈ A) (hc : C ⊆ A) (hV : comparable A P 4 x ⊆ C)
    (hs : 0 < s) (hsp : s < p) (hc' : C.card ≤ L)
    (hp' : (2*(s+2)+1)^((s+1)*L) < p)
    (hU : U ⊆ F) (g : ι → ZMod p) (hD : 0 < D)
    (hm : ∀ d ∈ F.image g, Registered A P d s (freq F g d / D))
    (h : ∀ i ∈ U, Moves A P C x s (g i)) :
    U.card ≤ 3*(C.card*s)*D := by
  by_cases hn : U.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp hn]
  let E := U.image g
  have hv (d) (hd : d ∈ E) : Moves A P C x s d := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact h i hi
  have he := moves_bound hx hsp hv
  have hn' : C.card + E.card ≤ (s+1)*L := by nlinarith [Nat.mul_le_mul_right s hc']
  obtain ⟨f,hf⟩ := chart (hn.image g) (fun d hd => (hv d hd).1)
    ((Nat.pow_le_pow_right (by omega : 0 < 2*(s+2)+1) hn').trans_lt hp')
  let w := fun d => freq F g d / D
  have hw : ∑ d ∈ E, w d ≤ 2*(C.card*s) := by
    apply layers
    intro i
    have hsub := filter_subset (fun d => i < w d) E
    have hchart : Chart C (E.filter fun d => i < w d) s f :=
      ⟨fun d hd => hf.1 _ (hsub hd),fun z hz d hd => hf.2 z hz d (hsub hd)⟩
    refine growth hs hsp hx hc hV hchart ?_ (fun d hd => hv d (hsub hd))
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
end Spot.Blueprint.Gaps


