import Staircase.ManyFinish
import Staircase.TrailLimit

/-! The chart must see components in hA. A fixed increase in the
radius exponent only costs a constant in the iteration. -/
open Finset Filter Real Green27.Coincidence
open scoped Pointwise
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
