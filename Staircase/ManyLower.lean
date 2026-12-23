import Staircase.ManyFinish
import Staircase.SparseIteration
import Staircase.TrailLimit

/-! All arities are governed by the same length. The size of the group
enters only through the Pascal inequality at that length. -/
open Finset Filter Real Green27.Coincidence Green27.Color
open scoped Pointwise
namespace Green27.M4.Trail.ManyFold
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A : Finset G} {h k : ℕ}

/-- Until the critical length, every partition with cheap offsets
passes the entire multiset quota to its representatives. -/
private theorem inherit_rows [Finite G] [NeZero k] (ha : A.Nonempty)
    (hh : 2 ≤ h) (hk : 2 ≤ k) (q : Uniform A h k) (hn : 4 ≤ A.card) (B : Parts A)
    (cheap : B.H (h+(h+1)) + 1 < width G) :
    law h k G A.card B.R B.E := by
  have large : 4 * (h • A).card ≤ A.card^(h+1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul hn card_nsmul_le
  apply make_rows_of_no_ravel B q large (Nat.le_self_pow (by omega) _)
  intro X hx Y hy r
  let s := width G - 1
  have hn0 : 0 ≤ B.H (h+(h+1)) := log_natCast_nonneg _
  have hw : 1 < width G := by exact_mod_cast (show (1:ℝ) < width G by linarith)
  have hs : 0 < s := by unfold s; omega
  have hs' : (s:ℝ)+1 = width G := by exact_mod_cast (show s+1 = width G by unfold s; omega)
  have upper : width G ≤ A.card^h := Nat.sInf_le (q.trivial_length ha hh hk)
  have fit : s • (X ∪ Y) ⊆ ball (A.card^(h+(h+1))) B.E := by
    apply (nsmul_subset_nsmul_left (union_subset hx hy)).trans
    rw [pow_add A.card h (h+1), ball, ball, ← mul_smul]
    exact nsmul_subset_nsmul_right (zero_signed _) (Nat.mul_le_mul_right _
      ((Nat.sub_le (width G) 1).trans upper))
  have few : E (X ∪ Y) s ≤ 2*profileConstant*s := by
    have l : E (X ∪ Y) s ≤ B.H (h+(h+1)) := log_mono fit
    have big : 1 ≤ 2*profileConstant := by linarith [profile_slack,boundedProfileConstant_ge]
    exact l.trans ((show B.H (h+(h+1)) ≤ s by linarith only [cheap,hs']).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) big))
  have : width G ≤ s := Nat.sInf_le (s:=lengths G) ⟨hs,X,Y,r,few⟩
  unfold s at this
  omega

end
end Green27.M4.Trail.ManyFold

namespace Green27.Coincidence
noncomputable section
open M4 M4.Trail M4.Trail.ManyFold

variable {h k : ℕ}

private lemma reaches (hh : 2 ≤ h) (k : ℕ) : ∃ d : ℕ, 0 < d ∧ k ≤ blocks d h := by
  let d := ThreeReps.height k
  have dp : 0 < d := (ThreeReps.height_spec k).1
  have inc : Monotone (blocks d) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [blocks]
    apply Nat.le_mul_of_pos_left
    apply Nat.choose_pos
    rw [Nat.mul_succ]
    omega
  exact ⟨d,dp,(height_quota k).trans (inc hh)⟩

/-- Zero in the constant case. When h < 2 and k > 1 the minimum does not
exist, and the law below uses the empty-set branch. -/
def exponent (h k : ℕ) : ℕ :=
  if ok : 2 ≤ h ∧ 2 ≤ k then Nat.find (reaches ok.1 k) else 0

theorem exponent_spec (hh : 2 ≤ h) (hk : 2 ≤ k) :
    IsLeast {d : ℕ | 0 < d ∧ k ≤ blocks d h} (exponent h k) := by
  rw [exponent,dite_eq_left (And.intro hh hk)]
  exact ⟨Nat.find_spec (reaches hh k),fun _ hd => Nat.find_min' (reaches hh k) hd⟩

theorem pair_exponent {k : ℕ} (hk : 2 ≤ k) : exponent 2 k = ThreeReps.height k := by
  have sp := exponent_spec (by decide : 2 ≤ 2) hk
  refine le_antisymm (sp.2 ⟨(ThreeReps.height_spec k).1,height_quota k⟩) ?_
  apply ThreeReps.height_min sp.1.1
  rw [← blocks_pair _ sp.1.1]
  exact Nat.mul_le_mul_left _ sp.1.2

theorem orderFactor_pos : 0 < orderFactor := by
  have : 0 < profileConstant := by linarith [profile_slack,boundedProfileConstant_ge]
  unfold orderFactor
  positivity

/-- A single finite law for every nontrivial quota. The threshold gives
a matching construction. Every admissible set bounds the same intrinsic
width, with a square-root cap for pairs that carries no exponent loss. -/
theorem coincidence_bound (hh : 2 ≤ h) (hk : 2 ≤ k) :
    ∃ M : ℝ, 0 < M ∧
      (∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
        1 < Nat.card G → 2*budget (exponent h k) h 0 + 3 ≤ (Nat.card G).minFac →
        ∃ A : Finset G, A.Nonempty ∧ Uniform A h k ∧ Profile (exponent h k) h 0 A ∧
          (A.card:ℝ) ≤ M * (log (Nat.card G).minFac)^(exponent h k)) ∧
      ∀ β : ℝ, 1/(exponent h k:ℝ) < β →
        ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G]
          (A : Finset G), A.Nonempty → Uniform A h k →
          width G ∈ lengths G ∧ log (Nat.card G).minFac ≤ orderFactor * width G ∧
            (width G : ℝ) ≤ min (↑(if h = 2 then K A.card else A.card^h) : ℝ)
              (C * ((max 4 A.card : ℕ) : ℝ)^β * log (2*↑(max 4 A.card : ℕ))^4) := by
  have sp := exponent_spec hh hk
  have prev (d : ℕ) (hd : 0 < d) (lt : d < exponent h k) : blocks d h < k :=
    lt_of_not_ge fun le => lt.not_ge (sp.2 (show 0 < d ∧ k ≤ blocks d h from ⟨hd,le⟩))
  obtain ⟨M,hM,build⟩ := common_upper (exponent h k) h 0 sp.1.1
  refine ⟨M,hM,?_,?_⟩
  · intro G _ _ _ ng hp
    obtain ⟨A,p,c⟩ := build G ng hp
    exact ⟨A,card_pos.mp ((by omega : 0 < h).trans_le p.size),p.uniform hh le_rfl sp.1.2,p,c⟩
  intro β hβ
  obtain ⟨α,hα,lt⟩ := exists_between hβ
  let δ := (β-α)/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr lt)
  have hα0 : 0 < α := (one_div_pos.mpr (Nat.cast_pos.mpr sp.1.1)).trans hα
  obtain ⟨C,hC,step⟩ := iterate_sparse_from (h+(h+1)) hα0 hδ (sparse hh hk sp.1.1 prev hα hδ)
  rw [show α+2*δ = β by unfold δ; ring] at step
  let C' := max ((4:ℝ)^h) C
  have hc : 0 < C' := lt_of_lt_of_le (by positivity : 0 < (4:ℝ)^h) (le_max_left _ _)
  refine ⟨C',hc,?_⟩
  intro G _ _ _ A ha q
  have easy := q.trivial_length ha hh hk
  have mem : width G ∈ lengths G := Nat.sInf_mem (s:=lengths G) ⟨_,easy⟩
  have raw : width G ≤ A.card^h := Nat.sInf_le easy
  refine ⟨mem,order_of_length mem,le_min (Nat.cast_le.mpr ?_) ?_⟩
  · split
    next e => subst h; exact pair_width ha q hk
    exact raw
  by_cases hn : 4 ≤ A.card
  · rw [max_eq_right hn]
    let : NeZero k := ⟨by omega⟩
    apply (step G A ha hn (width G) (inherit_rows ha hh hk q hn)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (by positivity)) (pow_nonneg
        (zero_le_one.trans (log_two_mul (by omega))) _)
  rw [max_eq_left (by omega : A.card ≤ 4)]
  have upper : (width G:ℝ) ≤ (4:ℝ)^h := by
    exact_mod_cast raw.trans (Nat.pow_le_pow_left (by omega : A.card ≤ 4) h)
  have hp : 1 ≤ ((4:ℕ):ℝ)^β := one_le_rpow (by norm_num) (hα0.trans lt).le
  have hl : 1 ≤ log (2*((4:ℕ):ℝ)) := log_two_mul (by decide)
  exact (upper.trans (le_max_left _ _ : (4:ℝ)^h ≤ C')).trans
    ((le_mul_of_one_le_right hc.le hp).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hl)))

theorem many_lower (hh : 2 ≤ h) (hk : 2 ≤ k) {ε : ℝ} (he : 0 < ε)
    (he' : ε < (exponent h k:ℝ)) :
    ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      P = (Nat.card G).minFac → ∀ A : Finset G, A.Nonempty → Uniform A h k →
        (log P)^((exponent h k:ℝ)-ε) ≤ A.card := by
  let D := (exponent h k:ℝ)
  have hp : 0 < D := Nat.cast_pos.mpr (exponent_spec hh hk).1.1
  let θ := D-ε
  have hθ : 0 < θ := sub_pos.mpr he'
  have hgap : 1/D < 1/θ := (div_lt_div_iff₀ hp hθ).mpr (by dsimp only [θ]; linarith only [he])
  obtain ⟨β,hβ,lt⟩ := exists_between hgap
  let γ := 1/θ-β
  have hγ : 0 < γ := sub_pos.mpr lt
  obtain ⟨_,_,_,lower⟩ := coincidence_bound hh hk
  obtain ⟨C,hC,bound⟩ := lower β hβ
  have fc := orderFactor_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_fourth_absorb (mul_pos hC fc) hγ)
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually_gt_atTop (orderFactor * (↑(max 4 N:ℕ) : ℝ)^h)]
    with p hpN G _ _ _ eq A ha q
  obtain ⟨_,lo,sz⟩ := bound G A ha q
  rw [← eq] at lo
  have hlarge : max 4 N ≤ A.card := by
    by_contra! small
    have raw : width G ≤ A.card^h := Nat.sInf_le (q.trivial_length ha hh hk)
    exact hpN.not_ge (lo.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast raw.trans (Nat.pow_le_pow_left small.le h)) fc.le))
  rw [max_eq_right (by omega : 4 ≤ A.card)] at sz
  have hbound := lo.trans (mul_le_mul_of_nonneg_left (sz.trans (min_le_right _ _)) fc.le)
  have hm : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  have up : log p ≤ (A.card:ℝ)^(1/θ) := calc
    _ ≤ orderFactor * (C * (A.card:ℝ)^β * log (2*A.card)^4) := hbound
    _ = (A.card:ℝ)^β * (C * orderFactor * log (2*A.card)^4) := by ring
    _ ≤ (A.card:ℝ)^β * (A.card:ℝ)^γ := mul_le_mul_of_nonneg_left (hN _ (by omega)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hm, show β+γ = 1/θ by dsimp only [γ]; ring]
  have hinv := Real.rpow_le_rpow (log_natCast_nonneg p) up hθ.le
  rw [← Real.rpow_mul hm.le, div_mul_cancel₀ 1 hθ.ne', Real.rpow_one] at hinv
  exact hinv

end
end Green27.Coincidence

/-! The original sparse-law criterion remains available to downstream proofs. -/
namespace Green27.M4.Trail.ManyFold
noncomputable section
variable {G : Type} [AddCommGroup G] [DecidableEq G] {A E : Finset G}
  {n h k : ℕ}

private theorem enlarge (hn : 4 ≤ n) (hs : E.card ≤ n) (j : ℕ) :
    log (ball (n^j) E).card ≤ ((j:ℝ)+1) * log (ball (n^16) E).card := by
  let Z := ball (n^16) E
  have cov : ball (n^4) E ⊆ Z + ball (n^0) ({0}:Finset G) := by
    intro x hx
    exact mem_add.mpr ⟨_,ball_mono (Nat.pow_le_pow_right (by omega) (by decide : 4 ≤ 16)) hx,
      _,zero_ball ..,add_zero _⟩
  have sub : E ⊆ ({0}:Finset G) + signed E := fun x hx =>
    mem_add.mpr ⟨0,mem_singleton_self _,x,mem_signed hx,zero_add _⟩
  have le := digit_cost hn (hs.trans (le_self_pow₀ (by omega) (by decide))) cov sub j
  have eq : signed ({0}:Finset G) = 0 := by ext x; simp [signed]
  have hz : log (ball (n^(j+(0+2))) ({0}:Finset G)).card = 0 := by simp [ball,eq]
  rwa [hz,zero_add] at le

def factor (t : ℕ) : ℝ := (↑(t*16 : ℕ) + (1:ℝ)) * t

private theorem long_chart [Finite G] (hn : 4 ≤ n) (hs : E.card ≤ n)
    (t : ℕ) (ht : 0 < t)
    (hp : 32*(log (ball (n^16) E).card+1)*log (2*n) <
      log (Nat.card G).minFac / factor t) :
    Nonempty (Chart E (n^t)) := by
  have le : n ≤ n^t := le_self_pow₀ (by omega) ht.ne'
  have hn' := hn.trans le
  have lu : log (ball ((n^t)^16) E).card + 1 ≤
      (↑(t*16 : ℕ) + (1:ℝ)) * (log (ball (n^16) E).card + 1) := by
    rw [← pow_mul]
    linarith only [enlarge hn hs (t*16), Nat.cast_nonneg (α:=ℝ) (t*16)]
  have lg : log (2*((n^t:ℕ):ℝ)) ≤ t * log (2*n) := by
    rw [← log_pow,Nat.cast_pow,mul_pow]
    apply log_le_log (by positivity)
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) ht.ne') (by positivity)
  have pos : 0 < factor t := by unfold factor; positivity
  have hp' := (lt_div_iff₀ pos).mp hp
  have lp : 0 ≤ log (2*((n^t:ℕ):ℝ)) :=
    log_nonneg (by exact_mod_cast (show 1 ≤ 2*n^t by omega))
  have hch : 32*(log (ball ((n^t)^16) E).card+1)*log (2*((n^t:ℕ):ℝ)) <
      log (Nat.card G).minFac := by
    apply lt_of_le_of_lt _ hp'
    calc
      _ ≤ 32*((↑(t*16 : ℕ) + (1:ℝ)) * (log (ball (n^16) E).card + 1)) * (t * log (2*n)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left lu (by norm_num)) lg lp (by positivity)
      _ = _ := by unfold factor; ring
  obtain ⟨coord⟩ := ball_chart hn' (hs.trans le) hch
  exact ⟨⟨coord.w,coord.inj,fun x hx => coord.add x
    (ball_mono (le_self_pow₀ (by omega) (by decide)) hx)⟩⟩

/-- A faithful integer model would force every representation of a
maximal letter's diagonal sum to use only that letter. -/
private theorem minFac_le_of_uniform [Finite G] (hh : 2 ≤ h) (hk : 2 ≤ k)
    (ha : A.Nonempty) (q : Uniform A h k) :
    (Nat.card G).minFac ≤ (2*(h+1))^(A.card+3) := by
  classical
  by_contra! large
  let V := insert 0 A
  have vcard : V.card ≤ A.card + 1 := card_insert_le 0 A
  have bound : (2*(h*1+1))^(V.card+2) < (Nat.card G).minFac := by
    simpa only [mul_one] using
      (Nat.pow_le_pow_right (by omega : 0 < 2*(h+1))
        (show V.card+2 ≤ A.card+3 by omega)).trans_lt large
  obtain ⟨w, faithful⟩ := chart_of_cover (a := fun x : A => x.val)
    (by omega : 0 < h) (by decide : 0 < 1) (show 0 ∈ V by simp [V])
    (fun x => by rw [one_nsmul]; exact mem_insert_of_mem x.prop) bound
  have inj := faithful.injective (by omega) Subtype.val_injective
  let : Nonempty A := ha.to_subtype
  let := Fintype.ofFinite G
  obtain ⟨x, _, maximal⟩ := univ.exists_max_image w univ_nonempty
  let diag := Multiset.replicate h x.val
  have hdiag : diag.sum ∈ h • A := by
    simpa only [diag, Multiset.card_replicate] using
      (sum_mem_letters (s := diag) (fun _ hy => (Multiset.eq_of_mem_replicate hy).symm ▸ x.prop))
  obtain ⟨W, hW, good⟩ := q _ hdiag
  obtain ⟨u, hu, v, hv, different⟩ := one_lt_card.mp (hk.trans hW)
  have unique (s) (hs : s ∈ W) : s = diag := by
    obtain ⟨card, sub, total⟩ := good _ hs
    let f := HFold.word s card
    have word : (↑(List.ofFn f) : Multiset G) = s := HFold.word_spec _ _
    have letter (i : Fin h) : f i ∈ A := by
      apply sub
      rw [← word]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
    let a (i : Fin h) : A := ⟨f i, letter i⟩
    have eq : diagram h (fun x : A => x.val) a (fun _ => x) := by
      change (∑ i, f i) = ∑ _i : Fin h, x.val
      calc
        _ = (↑(List.ofFn f) : Multiset G).sum := by simp [List.sum_ofFn]
        _ = diag.sum := (congrArg Multiset.sum word).trans total
        _ = _ := by simp [diag, Multiset.sum_replicate]
    rw [show diagram h (fun x : A => x.val) = diagram h w from faithful] at eq
    have all (i : Fin h) : a i = x := by
      apply inj
      apply le_antisymm (maximal _ (mem_univ _))
      by_contra! lt
      exact (sum_lt_sum (s := univ) (f := fun j => w (a j)) (g := fun _ => w x)
        (fun j _ => maximal _ (mem_univ _)) ⟨i, mem_univ _, lt⟩).ne eq
    refine Multiset.eq_replicate.mpr ⟨card, ?_⟩
    intro y hy
    rw [← word] at hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hy)
    exact congrArg Subtype.val (all i)
  exact different ((unique u hu).trans (unique v hv).symm)

theorem lower_of_sparse {D ε : ℝ} (hh : 2 ≤ h) (hk : 2 ≤ k) (hp : 0 < D)
    (ht : ∀ α δ : ℝ, 1/D < α → 0 < δ → SparseFor (law h k) α δ)
    (he : 0 < ε) (hed : ε < D) :
    ∀ᶠ p : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      p = (Nat.card G).minFac → ∀ A : Finset G, A.Nonempty → Uniform A h k →
      (log p)^(D-ε) ≤ A.card := by
  let : NeZero k := ⟨by omega⟩
  let θ := D-ε
  have hθ : 0 < θ := sub_pos.mpr hed
  have hgap : 1/D < 1/θ := (div_lt_div_iff₀ hp hθ).mpr (by dsimp only [θ]; linarith only [he])
  let gap := 1/θ - 1/D
  have hgap0 : 0 < gap := sub_pos.mpr hgap
  let α := 1/D + gap/4
  let δ := gap/8
  let β := α+2*δ
  let γ := 1/θ-β
  have hα : 1/D < α := by dsimp only [α]; linarith only [hgap0]
  have hα0 : 0 < α := (one_div_pos.mpr hp).trans hα
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hγ : 0 < γ := by dsimp only [γ,β,α,δ,gap]; linarith only [hgap]
  obtain ⟨C,hC,step⟩ := iterate_sparse hα0 hδ (ht α δ hα hδ)
  have fc : 0 < factor (h+1) := by unfold factor; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_fifth_absorb (mul_pos hC fc) hγ)
  have hlog := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop ((2*(h+1))^(max 4 N+3)+1),
    hlog.eventually_ge_atTop (0:ℝ)] with p hpN hp0 G _ _ _ eq A ha q
  have hlarge : max 4 N ≤ A.card := by
    by_contra! small
    have lim := (minFac_le_of_uniform hh hk ha q).trans
      (Nat.pow_le_pow_right (by omega : 0 < 2*(h+1)) (by omega : A.card+3 ≤ max 4 N+3))
    omega
  have hn : 4 ≤ A.card := by omega
  have hbound : log p / factor (h+1) ≤ C * ((A.card:ℝ)^β * log (2*A.card)^5) := by
    apply step G A ha hn
    intro B small
    rw [eq] at small
    obtain ⟨coord⟩ := long_chart hn B.size (h+1) (by omega) small
    apply make_rows B q _ coord
    rw [pow_succ']
    exact Nat.mul_le_mul hn card_nsmul_le
  have hm : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  have up : log p ≤ (A.card:ℝ)^(1/θ) := calc
    _ ≤ C * ((A.card:ℝ)^β * log (2*A.card)^5) * factor (h+1) := (div_le_iff₀ fc).mp hbound
    _ = (A.card:ℝ)^β * (C * factor (h+1) * log (2*A.card)^5) := by ring
    _ ≤ (A.card:ℝ)^β * (A.card:ℝ)^γ := mul_le_mul_of_nonneg_left (hN _ (by omega)) (by positivity)
    _ = _ := by rw [← Real.rpow_add hm, show β+γ = 1/θ by dsimp only [γ]; ring]
  have hinv := Real.rpow_le_rpow hp0 up hθ.le
  rw [← Real.rpow_mul hm.le, div_mul_cancel₀ 1 hθ.ne', Real.rpow_one] at hinv
  exact hinv

theorem triple_lower {ε : ℝ} (he : 0 < ε) (he3 : ε < 3) :
    ∀ᶠ p : ℕ in atTop, ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G],
      p = (Nat.card G).minFac → ∀ A : Finset G, A.Nonempty → Uniform A 3 16 →
      (log p)^(3-ε) ≤ A.card :=
  lower_of_sparse (by decide) (by decide) (by norm_num) (fun _ _ => triple_sparse) he he3

end
end Green27.M4.Trail.ManyFold
