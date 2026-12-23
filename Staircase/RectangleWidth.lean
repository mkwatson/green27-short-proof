import SpotProgram.Slices
import SpotProgram.ColorProfile
import Staircase.Optimum

/-! An intrinsic length of the group. Only the conversion from a rectangle
to an order bound requires finiteness of the ambient group. -/
namespace Green27.Color

open Finset Real
open scoped Pointwise

-- This is the coefficient used in the original explicit theorem.
-- Its degree and residual budget are the values before the independent port.
noncomputable def profileConstant : ℝ :=
  2 * (10 + log 4 + (4 * ((2:ℝ)^112)^(16*(9942+2))) *
    (3 + log (400000 * 8909824 * (2:ℝ)^112 + 2))) + 44800

noncomputable def orderFactor : ℝ :=
  2 * profileConstant * ((⌈exp (2*profileConstant)⌉₊:ℝ)+1)

noncomputable def primeLowerConstant : ℝ := ((2*orderFactor)^2)⁻¹

lemma profile_slack : boundedProfileConstant + 1 ≤ profileConstant := by
  have degree_le : degree finalDegree ≤ 16*(9942+2) := by
    norm_num [degree, finalDegree, Radius.exponent, Radius.bits, height]
  have rounds_le : (rounds finalDegree 112 : ℝ) ≤ 8909824 := by
    norm_num [rounds, finalDegree, Radius.exponent, Radius.bits, height]
  have hpow : ((2:ℝ)^112)^(degree finalDegree) ≤ ((2:ℝ)^112)^(16*(9942+2)) :=
    pow_le_pow_right₀ (by norm_num) degree_le
  have hlog : log (4096*(rounds finalDegree 112:ℝ)*(2:ℝ)^112+2) ≤
      log (400000*8909824*(2:ℝ)^112+2) := by
    apply log_le_log (by positivity)
    gcongr <;> norm_num
  have hpos : 0 ≤ log (4096*(rounds finalDegree 112:ℝ)*(2:ℝ)^112+2) := by
    apply log_nonneg
    have h : 0 ≤ 4096*(rounds finalDegree 112:ℝ)*(2:ℝ)^112 := by positivity
    linarith
  have haux : auxCost finalDegree 112 ≤ (4 * ((2:ℝ)^112)^(16*(9942+2))) *
    (3 + log (400000*8909824*(2:ℝ)^112+2)) := by
    unfold auxCost
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    apply mul_le_mul _ (add_le_add le_rfl hlog) (by linarith) (by positivity)
    exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  unfold boundedProfileConstant growthConstant profileConstant
  rw [show (3:ℝ)+1 = 4 by norm_num]
  linarith only [haux]

theorem primeLowerConstant_pos : 0 < primeLowerConstant := by
  have h : 0 < profileConstant := by linarith [profile_slack, boundedProfileConstant_ge]
  unfold primeLowerConstant orderFactor
  positivity

end Green27.Color

open Finset Real Green27.Color
open scoped Pointwise
namespace Green27.Coincidence
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]
    {A U V : Finset G} {h k s : ℕ}

/-- Every point of an ordered rectangle can be exchanged inside it. -/
def Ravel {G : Type*} [AddCommGroup G] (U V : Finset G) : Prop :=
  U.Nonempty ∧ V.Nonempty ∧
  ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c

def lengths (G : Type*) [AddCommGroup G] [DecidableEq G] : Set ℕ :=
  {s | 0 < s ∧ ∃ U V : Finset G, Ravel U V ∧ E (U ∪ V) s ≤ 2*profileConstant*s}

/-- Use only in the presence of a witness, as sInf of the empty set is zero. -/
def width (G : Type*) [AddCommGroup G] [DecidableEq G] := sInf (lengths G)

lemma Ravel.length (r : Ravel U V) (hs : 0 < s) (hu : U.card ≤ s) (hv : V.card ≤ s) :
    s ∈ lengths G := by
  refine ⟨hs,U,V,r,?_⟩
  have hn : (s • (U ∪ V)).Nonempty := (r.1.mono subset_union_left).nsmul
  have le := log_le_log (Nat.cast_pos.mpr (card_pos.mpr hn) : (0:ℝ) < (s • (U ∪ V)).card)
    (Nat.cast_le.mpr (small_sumsets hu hv))
  rw [Nat.cast_pow,log_pow,mul_comm] at le
  apply le.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8), profile_slack, boundedProfileConstant_ge]

/-- A quota gives a first witness by exchanging one summand with a letter. -/
theorem Uniform.ravel (q : Uniform A h k) (ha : A.Nonempty) (hk : 2 ≤ k) :
    Ravel A (h • A) := by
  refine ⟨ha,ha.nsmul,?_⟩
  intro a ha b hb
  obtain ⟨W,cw,good⟩ := q b hb
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (hk.trans cw)
  by_contra fail
  have fixed (w) (hw : w ∈ W) : w = Multiset.replicate h a := by
    obtain ⟨size,sub,tot⟩ := good _ hw
    refine Multiset.eq_replicate.mpr ⟨size,?_⟩
    intro x hx
    obtain ⟨w,rfl⟩ := Multiset.exists_cons_of_mem hx
    have mem : a+w.sum ∈ h • A := by
      have add := sum_mem_letters (s := a ::ₘ w) (by
        intro y hy
        rcases Multiset.mem_cons.mp hy with rfl | hy
        · exact ha
        exact sub y (by simp [hy]))
      rw [Multiset.card_cons] at size
      rwa [Multiset.sum_cons,Multiset.card_cons,size] at add
    by_contra diff
    rw [Multiset.sum_cons] at tot
    exact fail ⟨x,sub x (by simp),_,mem,by rw [← tot]; abel,Ne.symm diff⟩
  exact ne ((fixed _ hu).trans (fixed _ hv).symm)

theorem Uniform.trivial_length (q : Uniform A h k) (ha : A.Nonempty) (hh : 2 ≤ h) (hk : 2 ≤ k) :
    A.card^h ∈ lengths G := by
  have pos := card_pos.mpr ha
  exact (q.ravel ha hk).length (by positivity) (Nat.le_self_pow (by omega) _) card_nsmul_le

/-- The order conversion, independent of arity, quota and group size. -/
theorem order_of_length [Finite G] (hs : s ∈ lengths G) :
    log (Nat.card G).minFac ≤ orderFactor * s := by
  obtain ⟨hs,U,V,⟨hu,hv,r⟩,le⟩ := hs
  let L := ⌈exp (2*profileConstant)⌉₊
  have pos : (0:ℝ) < (s • (U ∪ V)).card :=
    Nat.cast_pos.mpr (card_pos.mpr ((hu.mono subset_union_left).nsmul))
  have card : ((s • (U ∪ V)).card:ℝ) ≤ (L:ℝ)^s := calc
    _ = exp (E (U ∪ V) s) := (exp_log pos).symm
    _ ≤ exp (2*profileConstant*s) := exp_le_exp.mpr le
    _ = (exp (2*profileConstant))^s := by rw [mul_comm (2*profileConstant),exp_nat_mul]
    _ ≤ (L:ℝ)^s := pow_le_pow_left₀ (exp_pos _).le (Nat.le_ceil _) _
  have hp := pascal_order hu hv r hs (L:=L) (by exact_mod_cast card)
  have l := log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _) : (0:ℝ) < (Nat.card G).minFac)
    (Nat.cast_le.mpr hp)
  rw [Nat.cast_pow,log_pow] at l
  refine l.trans ((mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)).trans_eq ?_)
  unfold orderFactor L
  push_cast
  ring

theorem Uniform.other_pair (q : Uniform A 2 k) (hk : 2 ≤ k) :
    ∀ a ∈ A, ∀ b ∈ A, ∃ u ∈ A, ∃ v ∈ A, a+b = u+v ∧
      ¬ ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
  intro a ha b hb
  obtain ⟨W,cw,good⟩ := q (a+b) (by rw [two_nsmul]; exact add_mem_add ha hb)
  obtain ⟨w,hw,v,hv,ne⟩ := one_lt_card.mp (hk.trans cw)
  by_contra bad
  have fixed (u) (hu : u ∈ W) : u = {a,b} := by
    obtain ⟨size,sub,tot⟩ := good _ hu
    obtain ⟨x,y,rfl⟩ := Multiset.card_eq_two.mp size
    have same : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
      by_contra h
      exact bad ⟨x,sub _ (by simp),y,sub _ (by simp),by simpa using tot.symm,h⟩
    rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact Multiset.pair_comm ..
  exact ne ((fixed w hw).trans (fixed v hv).symm)

/-- With two summands all quotas force an exit from any rectangle lacking
an internal exchange. A first closed rectangle, or the whole square,
already pays for the square-root scale. -/
theorem pair_width (ha : A.Nonempty) (q : Uniform A 2 k) (hk : 2 ≤ k) :
    width G ≤ K A.card := by
  let s := K A.card
  have hs : 0 < s := K_pos (card_pos.mpr ha)
  have closed {U V : Finset G} (hu : U.Nonempty) (hv : V.Nonempty)
      (su : U ⊆ A) (sv : V ⊆ A) (hc : ¬ HasExit A U V) : Ravel U V := by
    refine ⟨hu,hv,?_⟩
    intro a ha b hb
    obtain ⟨x,hx,y,hy,e,ne⟩ := q.other_pair hk a (su ha) b (sv hb)
    have inside : (x ∈ U ∧ y ∈ V) ∨ (y ∈ U ∧ x ∈ V) :=
      Classical.byContradiction fun bad => hc ⟨a,ha,b,hb,x,hx,y,hy,e,bad⟩
    rcases inside with ⟨l,r⟩ | ⟨l,r⟩
    · exact ⟨x,l,y,r,e,fun eq => ne (.inl ⟨eq,by rw [← eq] at e; exact add_left_cancel e⟩)⟩
    rw [add_comm x y] at e
    exact ⟨y,l,x,r,e,fun eq => ne (.inr ⟨eq,by rw [← eq] at e; exact add_left_cancel e⟩)⟩
  apply Nat.sInf_le (s := lengths G)
  by_cases escape : Escapes A s
  · refine ⟨hs,A,A,closed ha ha subset_rfl subset_rfl ?_,?_⟩
    · rintro ⟨a,_,b,_,u,hu,v,hv,_,bad⟩
      exact bad (.inl ⟨hu,hv⟩)
    rw [union_self]
    have h := bounded_few_profile G A ha escape.few s hs le_rfl
    have sp : (s:ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
    change E A s ≤ boundedProfileConstant*s*(2+log ((s:ℝ)/s)) at h
    rw [div_self sp, log_one,add_zero] at h
    exact h.trans (by nlinarith [profile_slack, Nat.cast_nonneg (α:=ℝ) s])
  change ¬ (∀ U ⊆ A, ∀ V ⊆ A, U.Nonempty → V.Nonempty →
      U.card < s → V.card < s → HasExit A U V) at escape
  push Not at escape
  obtain ⟨U,su,V,sv,hu,hv,lu,lv,hc⟩ := escape
  exact (closed hu hv su sv hc).length hs lu.le lv.le

end
end Green27.Coincidence
