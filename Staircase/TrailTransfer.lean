import Staircase.TrailUniform
import Staircase.TrailModel

open Finset Filter Real

namespace Green27.M4.Trail

private lemma eventually_all_finite {ι : Type} [Fintype ι] {F : Filter ℕ} {P : ℕ → ι → Prop}
    (h : ∀ j, ∀ᶠ i in F, P i j) : ∀ᶠ i in F, ∀ j, P i j := by
  classical
  have hfin (s : Finset ι) : ∀ᶠ i in F, ∀ j ∈ s, P i j := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      filter_upwards [h j, ih] with i h₁ h₂ l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact h₁
      · exact h₂ _ hl
  exact (hfin univ).mono fun _ hi j => hi j (mem_univ _)

private lemma scaled_count {m K s count size : ℕ} {α b t ξ : ℝ}
    (hm : 2 ≤ m) (hξ : 0 ≤ ξ) (hgap : 2*ξ ≤ α-b) (hs : 0 < s)
    (hK : (m : ℝ)^α ≤ K) (hsize : (m : ℝ)^(t-ξ) ≤ size)
    (hcap : (count : ℝ) ≤ (m : ℝ)^(t-(1-b)*s+ξ)) :
    count * m^s ≤ K^s * size := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm0 : (0 : ℝ) < m := zero_lt_one.trans_le hm1
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hgap0 : 0 ≤ α-b := (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hξ).trans hgap
  have hslots : 2*ξ ≤ (α-b)*(s : ℝ) := hgap.trans (le_mul_of_one_le_right hgap0 hs1)
  have hexp : t-(1-b)*(s : ℝ)+ξ+s ≤ t-ξ+α*s := by nlinarith only [hslots]
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  calc
    _ ≤ (m : ℝ)^(t-(1-b)*s+ξ) * (m : ℝ)^s := mul_le_mul_of_nonneg_right hcap (by positivity)
    _ = (m : ℝ)^(t-(1-b)*(s : ℝ)+ξ+s) := by rw [← Real.rpow_natCast (m : ℝ) s, ← Real.rpow_add hm0]
    _ ≤ (m : ℝ)^(t-ξ+α*s) := Real.rpow_le_rpow_of_exponent_le hm1 hexp
    _ = (m : ℝ)^(t-ξ) * ((m : ℝ)^α)^s := by rw [Real.rpow_add hm0, Real.rpow_mul_natCast hm0.le]
    _ ≤ (size : ℝ) * (K : ℝ)^s :=
      mul_le_mul hsize (pow_le_pow_left₀ (by positivity) hK _) (by positivity) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

/-- PROVED. A sample with a full-rank initial endpoint and sufficiently
small conditional fibers gives a uniform link outside the linked set. -/
theorem no_uniform_identity {k r c : ℕ} {α δ b d a : ℝ} (B : World k α δ)
    (hb : b < α) (hδ : 0 < δ) {W : ℕ → Type} (S : ∀ i, Finset (W i))
    (x y : ∀ i, W i → (B.T i).R) (L : Bool → ∀ i, W i → Fin r → (B.T i).R)
    (hsize : B.s.Has (fun i => (S i).card) d)
    (hroot : ∃ M : ℕ → ℕ, B.s.Has M (d-1) ∧ ∀ᶠ i in (B.s.U : Filter ℕ),
      multiplicity (S i) (x i) ≤ M i)
    (hxy : B.s.Has (fun i => ((S i).image (fun w => (x i w, y i w))).card) a)
    (hq : ∀ side (J : Finset (Fin r)), ∃ q : ℝ, q ≤ d-a-(1-b)*J.card ∧
      ∃ M : ℕ → ℕ, B.s.Has M q ∧ ∀ᶠ i in (B.s.U : Filter ℕ),
        multiplicity (S i) (fun w => ((x i w, y i w), proj (L side i) J w)) ≤ M i)
    (hrows : ∀ᶠ i in (B.s.U : Filter ℕ), ∀ w ∈ S i, x i w ≠ y i w ∧
      (x i w : (B.T i).G) - (y i w : (B.T i).G) -
        ((∑ j, (L true i w j : (B.T i).G)) - ∑ j, (L false i w j : (B.T i).G)) ∈
          ball ((B.T i).n^c) (B.T i).E) : False := by
  classical
  let ε := min (δ/8) ((α-b)/8)
  have hslope : 0 < α-b := sub_pos.mpr hb
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  have hεδ : 3*ε ≤ δ := by
    have h : ε ≤ δ/8 := min_le_left _ _
    linarith
  have hεgap : 2*(3*ε) ≤ α-b := by
    have h : ε ≤ (α-b)/8 := min_le_right _ _
    linarith
  have hlarge : ∀ᶠ i in (B.s.U : Filter ℕ), (2 : ℝ) ≤ (B.s.m i : ℝ)^ε := by
    have ht := (tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop.comp B.s.grows)
    exact (ht.eventually_ge_atTop 2).filter_mono B.s.free
  have hroot' : ∀ᶠ i in (B.s.U : Filter ℕ), (multiplicity (S i) (x i) : ℝ) ≤
      (B.s.m i : ℝ)^(d-1+ε) := by
    obtain ⟨M, hM, hMle⟩ := hroot
    filter_upwards [hMle, hM.upper hε] with i hi hM'
    exact (Nat.cast_le.mpr hi).trans hM'
  have hcapOne (side : Bool) (J : Finset (Fin r)) : ∀ᶠ i in (B.s.U : Filter ℕ),
      (multiplicity (S i) (fun w => ((x i w,y i w), proj (L side i) J w)) : ℝ) ≤
        (B.s.m i : ℝ)^(d-a-(1-b)*J.card+ε) := by
    obtain ⟨q, hqle, M, hM, hMle⟩ := hq side J
    filter_upwards [hMle, hM.upper hε] with i hi hM'
    have hm1 : (1 : ℝ) ≤ B.s.m i := by exact_mod_cast (show 1 ≤ B.s.m i by have := B.s.large i; omega)
    exact ((Nat.cast_le.mpr hi).trans hM').trans
      (Real.rpow_le_rpow_of_exponent_le hm1 (add_le_add hqle le_rfl))
  have hcaps : ∀ᶠ i in (B.s.U : Filter ℕ), ∀ side J,
      (multiplicity (S i) (fun w => ((x i w,y i w), proj (L side i) J w)) : ℝ) ≤
        (B.s.m i : ℝ)^(d-a-(1-b)*J.card+ε) := by
    have h := eventually_all_finite (ι := Bool × Finset (Fin r)) (fun j => hcapOne j.1 j.2)
    exact h.mono fun i hi side J => hi (side,J)
  have hevent := (B.few r c).and ((hsize.lower hε).and (hroot'.and
    ((hxy.upper hε).and (hlarge.and (hcaps.and hrows)))))
  obtain ⟨i, hfew, hS, hX, hXY, hM, hcap, heq⟩ := hevent.exists
  let m := B.s.m i
  change (m : ℝ)^(d-ε) ≤ (S i).card at hS
  have hm : 2 ≤ m := B.s.large i
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  let F := UniformLinkedLabels (B.T i).R (B.T i).E (B.T i).n r c α
  let A := (S i).filter fun w => x i w ∉ F
  let C := (S i).filter fun w => x i w ∈ F
  let pair (w : W i) := (x i w, y i w)
  have hCi : C.card ≤ F.card * multiplicity (S i) (x i) :=
    (card_via_map (S := C) (T := F) (x i) (x i)
      (fun _ hw => (mem_filter.mp hw).2) (fun _ _ _ _ h => h)).trans
        (Nat.mul_le_mul_left _ (multiplicity_sub (filter_subset _ _) _))
  have hhalf : (m : ℝ)^(d-2*ε) ≤ (m : ℝ)^(d-ε) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    calc
      _ ≤ (m : ℝ)^(d-2*ε) * (m : ℝ)^ε := mul_le_mul_of_nonneg_left hM (by positivity)
      _ = _ := by rw [← Real.rpow_add hm0, show d-2*ε+ε = d-ε by ring]
  have hC : (C.card : ℝ) ≤ (m : ℝ)^(d-ε) / 2 := calc
    _ ≤ (F.card : ℝ) * (multiplicity (S i) (x i) : ℝ) := by exact_mod_cast hCi
    _ ≤ (m : ℝ)^(1-δ) * (m : ℝ)^(d-1+ε) :=
      mul_le_mul hfew.le hX (Nat.cast_nonneg _) (by positivity)
    _ ≤ (m : ℝ)^(d-2*ε) := by
      rw [← Real.rpow_add hm0]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by linarith only [hεδ])
    _ ≤ _ := hhalf
  have hpartNat : C.card + A.card = (S i).card := card_filter_add_card_filter_not _
  have hpart : (C.card : ℝ) + A.card = (S i).card := by exact_mod_cast hpartNat
  have hA : (m : ℝ)^(d-ε)/2 ≤ A.card := by linarith only [hC, hpart, hS]
  have hApos : A.Nonempty := card_pos.mp (Nat.cast_pos.mp ((by positivity :
    0 < (m : ℝ)^(d-ε)/2).trans_le hA))
  obtain ⟨z, hz, hmax⟩ := (A.image pair).exists_max_image
    (fun z => (A.filter fun w => pair w = z).card) (hApos.image pair)
  let V := A.filter fun w => pair w = z
  obtain ⟨w, hw, hwz⟩ := mem_image.mp hz
  have hV : V.Nonempty := ⟨w, mem_filter.mpr ⟨hw, hwz⟩⟩
  have hzF : z.1 ∉ F := by rw [← hwz]; exact (mem_filter.mp hw).2
  have hzne : z.1 ≠ z.2 := by rw [← hwz]; exact (heq w (mem_filter.mp hw).1).1
  have hVmass : A.card ≤ ((S i).image pair).card * V.card := calc
    _ = ∑ u ∈ A.image pair, (A.filter fun w => pair w = u).card :=
      card_eq_sum_card_fiberwise (f := pair) (fun _ hw => mem_image_of_mem pair hw)
    _ ≤ ∑ _u ∈ A.image pair, V.card := sum_le_sum hmax
    _ = (A.image pair).card * V.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (card_le_card (image_subset_image (filter_subset _ _)))
  have hVlower : (m : ℝ)^(d-a-3*ε) ≤ (V.card : ℝ) := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hm0 (a+ε))
    calc
      _ = (m : ℝ)^(d-2*ε) := by rw [← Real.rpow_add hm0, show d-a-3*ε+(a+ε) = d-2*ε by ring]
      _ ≤ (m : ℝ)^(d-ε)/2 := hhalf
      _ ≤ (A.card : ℝ) := hA
      _ ≤ (((S i).image pair).card : ℝ) * V.card := by exact_mod_cast hVmass
      _ ≤ (V.card : ℝ) * (m : ℝ)^(a+ε) := by
        rw [mul_comm (V.card : ℝ)]
        exact mul_le_mul_of_nonneg_right hXY (Nat.cast_nonneg _)
  have hVeq (u : W i) (hu : u ∈ V) :
      (z.1 : (B.T i).G) - (z.2 : (B.T i).G) -
        ((∑ j, (L true i u j : (B.T i).G)) - ∑ j, (L false i u j : (B.T i).G)) ∈
          ball ((B.T i).n^c) (B.T i).E := by
    rw [← (mem_filter.mp hu).2]
    exact (heq u (mem_filter.mp (mem_filter.mp hu).1).1).2
  have hVcounts (side : Bool) (J : Finset (Fin r)) (v : Fin r → (B.T i).R) :
      (V.filter (agree (L side i) J v)).card * (B.T i).R.card^J.card ≤
        (linkScale (B.T i).R α)^J.card * V.card := by
    by_cases hJ : J.Nonempty
    · let U := V.filter (agree (L side i) J v)
      let f (w : W i) := (pair w, proj (L side i) J w)
      have hU : U.card ≤ multiplicity (S i) f := by
        rcases U.eq_empty_or_nonempty with hU | ⟨u, hu⟩
        · simp [hU]
        obtain ⟨huV, huv⟩ := mem_filter.mp hu
        have hsub : U ⊆ (S i).filter (fun w => f w = f u) := by
          intro w hw
          obtain ⟨hwV, hwv⟩ := mem_filter.mp hw
          refine mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hwV).1).1, Prod.ext ?_ ?_⟩
          · exact (mem_filter.mp hwV).2.trans (mem_filter.mp huV).2.symm
          · exact proj_eq.mpr fun j hj => (hwv j hj).trans (huv j hj).symm
        exact (card_le_card hsub).trans (fibre_le_mult _ _ _)
      have hUbound : (U.card : ℝ) ≤ (m : ℝ)^(d-a-(1-b)*J.card+3*ε) :=
        ((Nat.cast_le.mpr hU).trans (hcap side J)).trans
          (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith only [hε]))
      have hmR : (B.T i).R.card = m := B.size i
      have hK : (m : ℝ)^α ≤ linkScale (B.T i).R α := by rw [← hmR]; exact Nat.le_ceil _
      change U.card * (B.T i).R.card^J.card ≤ (linkScale (B.T i).R α)^J.card * V.card
      rw [hmR]
      exact scaled_count (t := d-a) (ξ := 3*ε) (b := b) hm (by positivity) hεgap
        (card_pos.mpr hJ) hK hVlower hUbound
    · have hzero := not_nonempty_iff_eq_empty.mp hJ
      subst J
      simpa only [card_empty, pow_zero, one_mul, mul_one] using
        (card_le_card (filter_subset (agree (L side i) ∅ v) V))
  exact hzF (mem_uniformLinkedLabels.mpr ⟨z.2,
    uniformLink_of_finset V hV hzne (L false i) (L true i) hVeq (hVcounts false) (hVcounts true)⟩)

/-- PROVED. The forbidden identity is unchanged under a reindexing of its slots. -/
theorem no_uniform_identity' {k c : ℕ} {α δ b d a : ℝ} (B : World k α δ)
    (hb : b < α) (hδ : 0 < δ) {W : ℕ → Type} {ι : Type} [Fintype ι] [DecidableEq ι]
    (S : ∀ i, Finset (W i)) (x y : ∀ i, W i → (B.T i).R) (L : Bool → ∀ i, W i → ι → (B.T i).R)
    (hsize : B.s.Has (fun i => (S i).card) d)
    (hroot : ∃ M : ℕ → ℕ, B.s.Has M (d-1) ∧ ∀ᶠ i in (B.s.U : Filter ℕ),
      multiplicity (S i) (x i) ≤ M i)
    (hxy : B.s.Has (fun i => ((S i).image (fun w => (x i w, y i w))).card) a)
    (hq : ∀ side (J : Finset ι), ∃ q : ℝ, q ≤ d-a-(1-b)*J.card ∧
      ∃ M : ℕ → ℕ, B.s.Has M q ∧ ∀ᶠ i in (B.s.U : Filter ℕ),
        multiplicity (S i) (fun w => ((x i w, y i w), proj (L side i) J w)) ≤ M i)
    (hrows : ∀ᶠ i in (B.s.U : Filter ℕ), ∀ w ∈ S i, x i w ≠ y i w ∧
      (x i w : (B.T i).G) - (y i w : (B.T i).G) -
        ((∑ j, (L true i w j : (B.T i).G)) - ∑ j, (L false i w j : (B.T i).G)) ∈
          ball ((B.T i).n^c) (B.T i).E) : False := by
  classical
  let e := (Fintype.equivFin ι).symm
  let L' (side : Bool) (i : ℕ) (w : W i) (j : Fin (Fintype.card ι)) := L side i w (e j)
  have hproj (side : Bool) (i : ℕ) (J : Finset (Fin (Fintype.card ι))) (w z : W i) :
      proj (L' side i) J w = proj (L' side i) J z ↔
        proj (L side i) (J.map e.toEmbedding) w = proj (L side i) (J.map e.toEmbedding) z := by
    rw [proj_eq, proj_eq]
    constructor
    · intro h j hj
      obtain ⟨l, hl, rfl⟩ := mem_map.mp hj
      exact h l hl
    · exact fun h j hj => h (e j) (mem_map.mpr ⟨j, hj, rfl⟩)
  refine no_uniform_identity (c := c) B hb hδ S x y L' hsize hroot hxy ?_ ?_
  · intro side J
    obtain ⟨q, hle, M, hM, hb⟩ := hq side (J.map e.toEmbedding)
    refine ⟨q, by simpa only [card_map] using hle, M, hM, ?_⟩
    filter_upwards [hb] with i hi
    have heq : multiplicity (S i) (fun w => ((x i w, y i w), proj (L' side i) J w)) =
        multiplicity (S i) (fun w => ((x i w, y i w), proj (L side i) (J.map e.toEmbedding) w)) := by
      apply Finset.sup_congr rfl
      intro w _
      apply congrArg Finset.card
      apply filter_congr
      intro z _
      simp only [Prod.mk.injEq]
      exact and_congr Iff.rfl (hproj side i J z w)
    exact heq.trans_le hi
  · filter_upwards [hrows] with i hi w hw
    have hsum (side : Bool) : (∑ j, (L' side i w j : (B.T i).G)) =
        ∑ j, (L side i w j : (B.T i).G) := by
      dsimp only [L']
      exact e.sum_comp (fun j => (L side i w j : (B.T i).G))
    simpa only [hsum] using hi w hw

end Green27.M4.Trail
