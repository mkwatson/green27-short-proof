import Staircase.ManyPower
import Staircase.ManyPeak
import Staircase.TrailMatches

/-! Each matched block determines one label on a common restriction.
Count the resulting unordered rows, including the empty-block case. -/
open Finset Filter Green27.Coincidence
namespace Green27.M4.Trail.ManyFold
noncomputable section

variable {h k H : ℕ} {α δ b e : ℝ} (B : World 0 α δ) {E : Expansion B.s B.T}
    (Q : Power E h k)

private theorem coherent (hb : 0 < b) (he : 0 ≤ e) (gap : b+16*e < α) (hd : 0 < δ)
    (S : Fin k → Fin h → Finset (Fin h × E.P))
    (matchings : ∀ j t, Matched Q.F.r Q.p b e Q.M (S j t) (Q.x j t)) :
    ∃ (i : ℕ) (label : Multiset (Fin h × E.P) → (B.T i).G), Function.Injective
      (fun j => univ.val.map (fun t => label (S j t).val)) := by
  classical
  let K := Fin k × Fin h
  let X (u : K) := Q.x u.1 u.2
  let P (u : K) := (S u.1 u.2).val
  let I := (univ : Finset (K × K)).filter (fun z => P z.1 = P z.2)
  have restrict (J : Finset (K × K)) (sub : J ⊆ I) :
      ∃ Z : ∀ i, Finset (Q.F.W i), (∀ i, Z i ⊆ Q.F.S i) ∧
        Reg B.s Z Q.F.L Q.F.d Q.F.r ∧
        ∀ z ∈ J, ∀ i, ∀ w ∈ Z i, Q.F.L i w (X z.1) = Q.F.L i w (X z.2) := by
    induction J using Finset.induction_on with
    | empty => exact ⟨Q.F.S,fun _ => Subset.refl _,Q.F.reg,by simp⟩
    | @insert z J hz ih =>
      obtain ⟨Z,subZ,reg,eq⟩ := ih ((subset_insert _ _).trans sub)
      have sp := (mem_filter.mp (sub (mem_insert_self ..))).2
      let u := z.1
      let v := z.2
      have same : S u.1 u.2 = S v.1 v.2 := Finset.val_injective sp
      let p (i) (w : Q.F.W i) := Q.F.L i w (X u) = Q.F.L i w (X v)
      rcases dense_or B.s Z p (fun i w => ¬ p i w)
        (Eventually.of_forall fun i w _ => Classical.em _) with ⟨Y,subY,den,good⟩|⟨Y,subY,den,bad⟩
      · refine ⟨Y,fun i => (subY i).trans (subZ i),reg.restrict subY den,?_⟩
        intro a ha i w hw
        rcases mem_insert.mp ha with rfl|ha
        · exact good i w hw
        exact eq a ha i w (subY i hw)
      have mv := matchings v.1 v.2
      rw [← same] at mv
      exact (cannot_match B hb he gap hd Q.F (Q.mem u.1 u.2) (Q.mem v.1 v.2)
        (Q.minus u.1 u.2) (Q.minus v.1 v.2) (Q.eqn u.1 u.2) (Q.eqn v.1 v.2)
        (matchings u.1 u.2) mv (fun i => (subY i).trans (subZ i)) (reg.restrict subY den) bad).elim
  obtain ⟨Z,_,reg,same⟩ := restrict I (Subset.refl _)
  obtain ⟨i,hi⟩ := reg.1.1.exists
  obtain ⟨w,_hw⟩ := card_pos.mp hi
  let value (u : K) := (Q.F.L i w (X u)).val
  let lab (m : Multiset (Fin h × E.P)) : (B.T i).G :=
    if ex : ∃ u, P u = m then value ex.choose else 0
  have key (u) : lab (P u) = value u := by
    have ex : ∃ v, P v = P u := ⟨u,rfl⟩
    unfold lab
    rw [dite_eq_left ex]
    have eq := same (ex.choose,u) (mem_filter.mpr ⟨mem_univ _,ex.choose_spec⟩) i w _hw
    exact congrArg Subtype.val eq
  have word (f : Fin h → (B.T i).G) :
      univ.val.map f = (↑(List.ofFn f) : Multiset (B.T i).G) := by
    simp
  have recover (j : Fin k) :
      univ.val.map (fun t => lab (S j t).val) =
        bag (fun t => Q.F.L i w (Q.x j t)) := by
    unfold bag
    rw [← word]
    exact Multiset.map_congr rfl fun t _ => key (j,t)
  refine ⟨i,lab,fun j l eq => Q.distinct i w ?_⟩
  exact (recover j).symm.trans (eq.trans (recover l))

private theorem empty_impossible (hk : 2 ≤ k) (hb : 0 < b) (he : 0 ≤ e)
    (gap : b+16*e < α) (hd : 0 < δ)
    (small : ∀ J, score Q.F.r Q.p b Q.M J ≤ e) : False := by
  have matchings (j t) : Matched Q.F.r Q.p b e Q.M ∅ (Q.x j t) := by
    constructor
    · simpa [Rank.info,Q.F.r.empty] using (mul_nonneg (by norm_num : (0:ℝ) ≤ 10) he)
    intro J _
    have z := (score_mono Q.F.r Q.p b (singleton_subset_iff.mpr (Q.mem j t)) J).trans (small J)
    unfold score at z
    rw [Q.F.r.info_symm,Q.F.r.info_eq,Q.full] at z
    simp only [image_empty,empty_union]
    linarith only [he,z]
  obtain ⟨_,_,inj⟩ := coherent B Q hb he gap hd (fun _ _ => ∅) matchings
  have eq : (⟨0,by omega⟩ : Fin k) = ⟨1,by omega⟩ := inj rfl
  exact Nat.zero_ne_one (congrArg Fin.val eq)

private theorem count (hb : 0 < b) (he : 0 ≤ e) (gap : b+16*e < α) (hd : 0 < δ)
    {d : ℕ} (pos : 0 < d) (U : Finset (Fin h × E.P))
    (S : Fin k → Fin h → Finset (Fin h × E.P))
    (card : ∀ j t, (S j t).card = d)
    (join : ∀ j, (univ.val.map (fun t => (S j t).val)).join = U.val)
    (matchings : ∀ j t, Matched Q.F.r Q.p b e Q.M (S j t) (Q.x j t)) :
    k ≤ blocks d h := by
  obtain ⟨_,lab,inj⟩ := coherent B Q hb he gap hd S matchings
  obtain ⟨F,cf,fill⟩ := partition_labels lab pos h U.val
  let f (j : Fin k) := univ.val.map (fun t => lab (S j t).val)
  have sub : univ.image f ⊆ F := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    have fit := fill (univ.val.map (fun t => (S j t).val)) (by simp) (by
      intro u hu
      obtain ⟨t,_,rfl⟩ := Multiset.mem_map.mp hu
      exact card j t) (join j)
    rwa [Multiset.map_map] at fit
  have c := (card_le_card sub).trans cf
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at c

set_option maxHeartbeats 1200000 in
/-- The degree of the partitions is selected from the near-minimal peaks.
It is below H because each root has rank at most one. -/
theorem capacity (hh : 0 < h) (hk : 2 ≤ k) (hb : 0 < b) (hH : 1 < b*H)
    (he : 0 < e) (hsmall : e < b) (gap : b+16*e < α) (hd : 0 < δ)
    (make : ∀ E : Expansion B.s B.T, Nonempty (Power E h k)) :
    ∃ d, 0 < d ∧ d < H ∧ k ≤ blocks d h := by
  classical
  have hpos : (0:ℝ) < h := by exact_mod_cast hh
  let : Nonempty (Expansion B.s B.T) := initial_expansion B.size
  have floor (E : Expansion B.s B.T) : e / h ≤ E.peak b := by
    by_contra! low
    obtain ⟨P⟩ := make E
    apply empty_impossible B P hk hb he.le gap hd
    intro J
    exact (P.ceiling b J).trans (by rw [mul_comm]; exact ((lt_div_iff₀ hpos).mp low).le)
  have below : BddBelow (Set.range (fun E : Expansion B.s B.T => E.peak b)) := by
    refine ⟨e/h,?_⟩
    rintro _ ⟨E,rfl⟩
    exact floor E
  obtain ⟨f,hf,_,d,pos,dh,near,τ,ht,stable⟩ :=
    near_minimal_peak_size (h:=H) (fun E : Expansion B.s B.T => E.points b) (fun E => E.peak b)
      (div_pos he hpos) floor (fun E => E.peak_attained b) (fun E => (E.empty_points b).le)
      (fun E J hJ => E.few b hb hH J hJ)
  let a := min (τ/2) (e/(1+2*h))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have at' : 2*a ≤ τ := by linarith only [show a ≤ τ/2 from min_le_left _ _]
  have ae : a+h*(2*a) ≤ e := by
    have l := (le_div_iff₀ (by positivity : (0:ℝ) < 1+2*h)).mp
      (show a ≤ e/(1+2*h) from min_le_right _ _)
    linarith only [l]
  obtain ⟨E,J,js,pe,sc⟩ := near (a / h) (div_pos ha hpos)
  obtain ⟨P⟩ := make E
  obtain ⟨U,cu,su⟩ := P.lift b J
  rw [js] at cu
  have high (W) : score P.F.r P.p b P.M W ≤ h*f+a := by
    apply (P.ceiling b W).trans
    have l := mul_le_mul_of_nonneg_left pe hpos.le
    rwa [mul_add,mul_div_cancel₀ _ hpos.ne'] at l
  have low : h*f-a ≤ score P.F.r P.p b P.M U := by
    rw [su]
    have l := mul_le_mul_of_nonneg_left sc hpos.le
    rwa [mul_sub,mul_div_cancel₀ _ hpos.ne'] at l
  have witness (j t) : ∃ W, f ≤ score P.F.r P.p b {P.x j t} W ∧
      ∀ V, score P.F.r P.p b {P.x j t} V ≤ score P.F.r P.p b {P.x j t} W := by
    have lower : f ≤ (P.output j t).peak b := by
      rw [hf]
      exact csInf_le below ⟨P.output j t,rfl⟩
    obtain ⟨W,hw⟩ := (P.output j t).peak_attained b
    exact ⟨W,lower.trans_eq hw.symm,fun V => ((P.output j t).le_peak b V).trans_eq hw.symm⟩
  have large (j t) (upper : ∀ V, score P.F.r P.p b {P.x j t} V ≤ f+a)
      (V) (hv : f-2*a ≤ score P.F.r P.p b {P.x j t} V) : d ≤ V.card := by
    apply stable (P.output j t) V
    · obtain ⟨W,hw⟩ := (P.output j t).peak_attained b
      exact hw.symm.trans_le ((upper W).trans (by linarith only [at',ha]))
    change f-τ ≤ score P.F.r P.p b {P.x j t} V
    linarith only [at',hv]
  choose S card join mt using fun j => peak_partition P.F.r P.p (P.x j) (P.mem j)
    (P.indep j) P.full ha.le hsmall ae high cu low (witness j) (large j)
  exact ⟨d,pos,dh,count B P hb he.le gap hd pos U S card join mt⟩

theorem sparse {α δ : ℝ} (hh : 2 ≤ h) (hk : 2 ≤ k)
    (hH : 0 < H) (tooMany : ∀ d, 0 < d → d < H → blocks d h < k)
    (hα : 1/(H:ℝ) < α) (hδ : 0 < δ) : SparseFor (law h k) α δ := by
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr hH
  obtain ⟨b,lo,hi⟩ := exists_between hα
  have hb := (one_div_pos.mpr hp).trans lo
  let e := min (b/2) ((α-b)/32)
  have he : 0 < e := lt_min (by positivity) (div_pos (by linarith) (by norm_num))
  have es : e < b := by linarith only [hb,show e ≤ b/2 from min_le_left _ _]
  have gap : b+16*e < α := by linarith only [hi,show e ≤ (α-b)/32 from min_le_right _ _]
  by_contra bad
  obtain ⟨B,rows⟩ := bad_world_for (law:=law h k) (extra:=law h k) (reduce h hk)
    (hb.trans hi) hδ bad
  have make (E : Expansion B.s B.T) : Nonempty (Power E h k) := by
    cases h with
    | zero => omega
    | succ m =>
      let D : Choices B.T (m+1) k := fun i => Classical.choice (rows i)
      exact produce E B.size D
  obtain ⟨d,dp,dh,dk⟩ := capacity B (by omega : 0 < h) hk hb ((div_lt_iff₀ hp).mp lo)
    he es gap hδ make
  exact (tooMany d dp dh).not_ge dk

/-- First open case. Fewer than three positions per input allow only
one or fifteen partitions, both strictly below sixteen. -/
theorem triple_sparse {α δ : ℝ} (hα : (1:ℝ)/3 < α) (hδ : 0 < δ) :
    SparseFor (law 3 16) α δ := by
  apply sparse (H:=3) (by decide) (by decide) (by decide) _ (by simpa using hα) hδ
  intro d hd dh
  rcases (show d = 1 ∨ d = 2 by omega) with rfl|rfl <;> decide

end
end Green27.M4.Trail.ManyFold
