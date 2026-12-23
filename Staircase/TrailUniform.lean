import Staircase.TrailLinks
import Staircase.TrailScale

open Finset Filter Real Green27.Walk
open scoped Pointwise

namespace Green27.M4.Trail
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def UniformCounts {W : Type} [Fintype W] {R : Finset G} {r : ℕ}
    (f : W → Fin r → R) (K : ℕ) : Prop :=
  ∀ (s : Finset (Fin r)) (b : Fin r → R),
    (univ.filter (agree f s b)).card * R.card^s.card ≤ K^s.card * Fintype.card W

/-- A uniform sample has separately bounded prescriptions on its two words.
Distinct sample indices may give the same pair of words. -/
def UniformLink (R E : Finset G) (n r c₀ : ℕ) (α : ℝ) (x y : R) : Prop :=
  x ≠ y ∧ ∃ (l : ℕ) (a b : Fin l → Fin r → R), 0 < l ∧
    (∀ w, (x : G)-(y : G) - ((∑ i, (b w i : G)) - ∑ i, (a w i : G)) ∈ ball (n^c₀) E) ∧
    UniformCounts a (linkScale R α) ∧ UniformCounts b (linkScale R α)

def UniformLinkedLabels (R E : Finset G) (n r c₀ : ℕ) (α : ℝ) : Finset R := by
  classical
  exact univ.filter fun x => ∃ y : R, UniformLink R E n r c₀ α x y

lemma mem_uniformLinkedLabels {R E : Finset G} {n r c₀ : ℕ} {α : ℝ} {x : R} :
    x ∈ UniformLinkedLabels R E n r c₀ α ↔ ∃ y : R, UniformLink R E n r c₀ α x y := by
  classical
  simp [UniformLinkedLabels]

variable {R E : Finset G} {n r c₀ : ℕ} {α : ℝ}

theorem uniformLink_of_finset {W : Type} (S : Finset W) (hS : S.Nonempty)
    {x y : R} (hxy : x ≠ y) (a b : W → Fin r → R)
    (he : ∀ w ∈ S, (x : G)-(y : G) - ((∑ i, (b w i : G)) - ∑ i, (a w i : G)) ∈
      ball (n^c₀) E)
    (ha : ∀ (s : Finset (Fin r)) v, (S.filter (agree a s v)).card * R.card^s.card ≤
      (linkScale R α)^s.card * S.card)
    (hb : ∀ (s : Finset (Fin r)) v, (S.filter (agree b s v)).card * R.card^s.card ≤
      (linkScale R α)^s.card * S.card) :
    UniformLink R E n r c₀ α x y := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hcounts (f : W → Fin r → R)
      (hf : ∀ (s : Finset (Fin r)) v, (S.filter (agree f s v)).card * R.card^s.card ≤
        (linkScale R α)^s.card * S.card) :
      UniformCounts (fun j => f (e j).val) (linkScale R α) := by
    intro s v
    have hcard : (univ.filter (agree (fun j => f (e j).val) s v)).card ≤
        (S.filter (agree f s v)).card := by
      apply card_le_card_of_injOn (fun j => (e j).val)
      · exact fun j hj => mem_filter.mpr ⟨(e j).prop, (mem_filter.mp hj).2⟩
      · exact fun i _ j _ h => e.injective (Subtype.ext h)
    simpa only [Fintype.card_fin] using (Nat.mul_le_mul_right _ hcard).trans (hf s v)
  exact ⟨hxy, S.card, _, _, card_pos.mpr hS, fun j => he _ (e j).prop, hcounts a ha, hcounts b hb⟩

private theorem UniformCounts.spread {W : Type} [Fintype W] [Nonempty W] [Nonempty R]
    {K : ℕ} {f : W → Fin r → R} (h : UniformCounts f K) :
    Many.Spread (flat W) (flat R) f K 1 := by
  apply flat_spread_of_counts
  intro s b
  rw [Fintype.card_coe, one_mul]
  exact_mod_cast h s b

theorem UniformLink.rows [Nonempty R] {x y : R} (h : UniformLink R E n r c₀ α x y) :
    ∃ l : ℕ, Many.Rows (Fin l) (flat R) Subtype.val r (linkScale R α) 1 (ball (n^c₀) E)
      ((x : G)-(y : G)) := by
  obtain ⟨_, l, a, b, hl, he, ha, hb⟩ := h
  have : Nonempty (Fin l) := ⟨⟨0, hl⟩⟩
  exact ⟨l, flat (Fin l), a, b, ha.spread, hb.spread, he⟩

/-- PROVED. All uniform links at a fixed test are covered together. -/
theorem uniform_linked_cover (hn : 2 ≤ n) (hR : R.card ≤ n) (hr : 0 < R.card) (hα : 0 ≤ α) :
    ∃ D X Z : Finset G, D ⊆ R-R ∧ X ⊆ R ∧ X.card = (UniformLinkedLabels R E n r c₀ α).card ∧
      (∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x-y ∈ D) ∧
      ball (n^4) D ⊆ Z + ball (n^(4*r+6+c₀)) E ∧
      log Z.card ≤ linkCost r * (n : ℝ)^α * log (2*n)^2 := by
  classical
  have : Nonempty R := (card_pos.mp hr).to_subtype
  let P : Finset (R × R) := univ.filter fun w => UniformLink R E n r c₀ α w.1 w.2
  let d (w : R × R) : G := (w.1 : G) - (w.2 : G)
  let D := P.image d
  let X : Finset G := (UniformLinkedLabels R E n r c₀ α).image Subtype.val
  have hD : D ⊆ R-R := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := mem_image.mp hz
    exact sub_mem_sub w.1.prop w.2.prop
  have hX : X ⊆ R := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.prop
  have hcard : X.card = (UniformLinkedLabels R E n r c₀ α).card :=
    card_image_of_injective _ Subtype.val_injective
  have htouch : ∀ x ∈ X, ∃ y ∈ R, x ≠ y ∧ x-y ∈ D := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    obtain ⟨y, hy⟩ := mem_uniformLinkedLabels.mp hz
    exact ⟨y, y.prop, fun e => hy.1 (Subtype.ext e),
      mem_image.mpr ⟨(z,y), mem_filter.mpr ⟨mem_univ _, hy⟩, rfl⟩⟩
  have hrows (z : G) (hz : z ∈ D) :
      ∃ l : ℕ, Many.Rows (Fin l) (flat R) Subtype.val r (linkScale R α) 1 (ball (n^c₀) E) z := by
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
    exact UniformLink.rows (mem_filter.mp hw).2
  choose! l hl using hrows
  have hm : (1 : ℝ) ≤ R.card := by exact_mod_cast hr
  have hpower : 1 ≤ (R.card : ℝ)^α := Real.one_le_rpow hm hα
  have hpos : 0 < linkScale R α := by
    have hceil : (R.card : ℝ)^α ≤ (linkScale R α : ℝ) := Nat.le_ceil _
    exact_mod_cast (zero_lt_one.trans_le (hpower.trans hceil))
  have : NeZero (linkScale R α) := ⟨hpos.ne'⟩
  have hRn : Fintype.card R ≤ 2*n := by rw [Fintype.card_coe]; omega
  obtain ⟨Z, hcover, hlog⟩ := span_bound_uniform (ω := fun z => Fin (l z))
    (flat R) (fun _ => rfl) Subtype.val D E hn (by norm_num : (1 : ℝ) ≤ 1) hRn (fun z hz _ => hl z hz)
  refine ⟨D, X, Z, hD, hX, hcard, htouch, hcover, hlog.trans ?_⟩
  have hpow : (R.card : ℝ)^α ≤ (n : ℝ)^α :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hR) hα
  have hK : (linkScale R α : ℝ) ≤ 2 * (n : ℝ)^α := by
    have hceil := Nat.ceil_lt_add_one (zero_le_one.trans hpower)
    change (linkScale R α : ℝ) < (R.card : ℝ)^α + 1 at hceil
    linarith
  calc
    _ ≤ (r : ℝ) * (1000 * (4*(r : ℝ)+6) * (2^r*1)) *
        (2 * (n : ℝ)^α) * log (2*n)^2 := by gcongr
    _ = _ := by unfold linkCost; ring

private lemma uniform_gain_threshold (hr : 0 < R.card) (hR : R.card ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    (1 : ℝ) / (n : ℝ)^δ * R.card ≤ (R.card : ℝ)^(1-δ) := by
  have hr0 : (0 : ℝ) < R.card := Nat.cast_pos.mpr hr
  calc
    _ = (R.card : ℝ) / (n : ℝ)^δ := by ring
    _ ≤ (R.card : ℝ) / (R.card : ℝ)^δ := div_le_div_of_nonneg_left hr0.le
      (Real.rpow_pos_of_pos hr0 _) (Real.rpow_le_rpow hr0.le (Nat.cast_le.mpr hR) hδ)
    _ = _ := by
      apply (div_eq_iff (Real.rpow_pos_of_pos hr0 δ).ne').mpr
      rw [← Real.rpow_add hr0, sub_add_cancel, Real.rpow_one]

/-- PROVED. One counterexample table excludes every uniform-link test
in the specified finite range. -/
theorem bad_tests {k : ℕ} {law extra : TableLaw}
    (reduce : ∀ G [AddCommGroup G] [DecidableEq G] (n : ℕ) (R E : Finset G),
      law G n R E → Classes k R E (n^4) ∧ extra G n R E ∧ ∀ x ∈ R, ∃ y ∈ R, x ≠ y)
    {δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (h : ¬ SparseFor law α δ) (B : ℕ) :
    ∃ T : GroupTable k, extra T.G T.n T.R T.E ∧ B ≤ T.R.card ∧ ∀ r c₀, r ≤ B → c₀ ≤ B →
      ((UniformLinkedLabels T.R T.E T.n r c₀ α).card : ℝ) < (T.R.card : ℝ)^(1-δ) := by
  classical
  by_contra hbad
  let c := 5*B+6
  let C : ℝ := linkCost B + (2*(B : ℝ)^2+1)*4
  have hCB : 0 ≤ linkCost B := by unfold linkCost; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  apply h
  refine ⟨c, C, 1, hC, zero_lt_one, le_rfl, ?_⟩
  intro G gg dg n hn R E hr hR hzero hE hrow
  obtain ⟨hcl,hmore,hpart⟩ := reduce G n R E hrow
  have hn2 : 2 ≤ n := by omega
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnα : 1 ≤ (n : ℝ)^α := Real.one_le_rpow hn1 hα.le
  have hl : 1 ≤ log (2*n) := log_two_mul hn2
  have hthreshold := uniform_gain_threshold hr hR hδ.le
  by_cases hsmall : R.card ≤ B
  · refine ⟨R-R, R, ball (n^4) (R-R), Subset.refl _, Subset.refl _, ?_, ?_, ?_, ?_⟩
    · apply mul_le_of_le_one_left (Nat.cast_nonneg _)
      exact (div_le_iff₀ (by positivity)).mpr (by simpa using Real.one_le_rpow hn1 hδ.le)
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := hpart x hx
      exact ⟨y, hy, hxy, sub_mem_sub hx hy⟩
    · intro x hx
      exact mem_add.mpr ⟨x,hx,0,zero_ball ..,add_zero _⟩
    · have hd : ((R-R).card : ℝ) ≤ (B : ℝ)^2 := by
        rw [sq]
        exact_mod_cast card_sub_le.trans (Nat.mul_le_mul hsmall hsmall)
      apply (small_ball_log _ hn2).trans
      have hcoef : (2*((R-R).card : ℝ)+1)*4 ≤ C := by dsimp only [C]; linarith
      calc
        _ ≤ C * log (2*n) := mul_le_mul_of_nonneg_right hcoef (zero_le_one.trans hl)
        _ ≤ C * (n : ℝ)^α * log (2*n)^2 := by
          exact mul_le_mul (le_mul_of_one_le_right hC.le hnα) (le_self_pow₀ hl (by decide))
            (zero_le_one.trans hl) (by positivity)
  have hex : ∃ r c₀, r ≤ B ∧ c₀ ≤ B ∧
      (R.card : ℝ)^(1-δ) ≤ ((UniformLinkedLabels R E n r c₀ α).card : ℝ) := by
    by_contra! hnolink
    have hB : B ≤ R.card := by omega
    exact hbad ⟨⟨G,n,hn,R,E,hr,hR,hzero,hE,hcl⟩, hmore, hB, hnolink⟩
  obtain ⟨r, c₀, hrB, hcB, hlinked⟩ := hex
  obtain ⟨D, X, Z, hd, hx, hX, htouch, hcov, hlog⟩ :=
    uniform_linked_cover (R := R) (E := E) (r := r) (c₀ := c₀) hn2 hR hr hα.le
  have hrad : 4*r+6+c₀ ≤ c := by dsimp only [c]; omega
  have hcost : linkCost r ≤ C := by
    apply le_trans _ (show linkCost B ≤ C by dsimp only [C]; exact le_add_of_nonneg_right (by positivity))
    have hrB' : (r : ℝ) ≤ B := by exact_mod_cast hrB
    unfold linkCost
    gcongr <;> norm_num
  refine ⟨D, X, Z, hd, hx, hthreshold.trans (hlinked.trans_eq (by rw [hX])), htouch, ?_, ?_⟩
  · exact hcov.trans (add_subset_add (Subset.refl _) (ball_mono (Nat.pow_le_pow_right (by omega) hrad)))
  · exact hlog.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost (by positivity)) (sq_nonneg _))

/-- Retain the original pair statement for applications with no extra data. -/
theorem bad_uniform_links {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hα : 0 < α) (hδ : 0 < δ)
    (h : ¬ SparseTable k α δ) (B : ℕ) :
    ∃ T : GroupTable k, B ≤ T.R.card ∧ ∀ r c₀, r ≤ B → c₀ ≤ B →
      ((UniformLinkedLabels T.R T.E T.n r c₀ α).card : ℝ) < (T.R.card : ℝ)^(1-δ) := by
  obtain ⟨T,_,size,few⟩ := bad_tests (k := k) (extra := fun _ _ _ _ _ _ => True)
    (law := fun _ _ _ n R E => Classes k R E (n^4))
    (fun _ _ _ _ _ _ hc => ⟨hc,trivial,hc.partner hk⟩) hα hδ h B
  exact ⟨T,size,few⟩

structure World (k : ℕ) (α δ : ℝ) where
  s : Scale
  T : ℕ → GroupTable k
  size : ∀ i, (T i).R.card = s.m i
  few : ∀ r c, ∀ᶠ i in (s.U : Filter ℕ),
    ((UniformLinkedLabels (T i).R (T i).E (T i).n r c α).card : ℝ) < (s.m i : ℝ)^(1-δ)

/-- PROVED. The counterexamples form a growing world with few uniform links. -/
theorem bad_world_for {k : ℕ} {law extra : TableLaw}
    (reduce : ∀ G [AddCommGroup G] [DecidableEq G] (n : ℕ) (R E : Finset G),
      law G n R E → Classes k R E (n^4) ∧ extra G n R E ∧ ∀ x ∈ R, ∃ y ∈ R, x ≠ y)
    {δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (h : ¬ SparseFor law α δ) :
    ∃ B : World k α δ, ∀ i, extra (B.T i).G (B.T i).n (B.T i).R (B.T i).E := by
  choose T more hsize hfew using bad_tests reduce hα hδ h
  let m (i : ℕ) := (T (i+2)).R.card
  have hlarge (i : ℕ) : 2 ≤ m i := (by omega : 2 ≤ i+2).trans (hsize (i+2))
  have hgrows : Tendsto m atTop atTop := tendsto_atTop.mpr fun N =>
    eventually_atTop.mpr ⟨N, fun i hi => hi.trans ((by omega : i ≤ i+2).trans (hsize (i+2)))⟩
  let s := Scale.ofGrowth m hlarge hgrows
  refine ⟨⟨s, fun i => T (i+2), fun _ => rfl, ?_⟩, fun i => more (i+2)⟩
  intro r c
  apply Eventually.filter_mono s.free
  refine eventually_atTop.mpr ⟨max r c, fun i hi => hfew (i+2) r c ?_ ?_⟩
  · exact (le_max_left _ _).trans (hi.trans (by omega))
  · exact (le_max_right _ _).trans (hi.trans (by omega))

theorem bad_world {k : ℕ} {δ : ℝ} (hk : 2 ≤ k) (hα : 0 < α) (hδ : 0 < δ)
    (h : ¬ SparseTable k α δ) : Nonempty (World k α δ) := by
  obtain ⟨B,_⟩ := bad_world_for (k := k) (extra := fun _ _ _ _ _ _ => True)
    (law := fun _ _ _ n R E => Classes k R E (n^4))
    (fun _ _ _ _ _ _ hc => ⟨hc,trivial,hc.partner hk⟩) hα hδ h
  exact ⟨B⟩

end
end Green27.M4.Trail
