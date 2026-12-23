import HFold.Moments

/-! Counting prescriptions in the two cases of Section 3. -/
namespace HFold
open Finset Green27.Walk
noncomputable section

variable {W ι : Type*} [Fintype W] [Fintype ι] [DecidableEq ι] {r k C : ℕ}

def flat (W : Type*) [Fintype W] [Nonempty W] : Law W where
  p _ := (Fintype.card W : ℝ)⁻¹
  positive _ := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  total := by simp [nsmul_eq_mul,Fintype.card_ne_zero]

def Twice {α β : Type*} (f : α → β) : Prop :=
  ∀ a b c, f a = f b → f a = f c → a = b ∨ a = c ∨ b = c

lemma twice_count {α β : Type*} [Fintype β] (S : Finset α) (f : α → β)
    (hf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, f a = f b → f a = f c →
      a = b ∨ a = c ∨ b = c) : S.card ≤ 2 * Fintype.card β := by
  classical
  rw [← card_univ]
  apply card_le_mul_card_image_of_maps_to (fun i _ => mem_univ (f i))
  intro y _
  let U := S.filter (fun i => f i = y)
  change U.card ≤ 2
  rcases U.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [e]
  rcases (U.erase a).eq_empty_or_nonempty with e|⟨b,hb⟩
  · have := card_erase_add_one ha
    rw [e,card_empty] at this
    omega
  obtain ⟨hne,hb⟩ := mem_erase.mp hb
  refine le_trans (card_le_card ?_) (card_le_two (a:=a) (b:=b))
  intro c hc
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨hc,ec⟩ := mem_filter.mp hc
  exact mem_insert.mpr ((hf c hc a ha b hb (ec.trans ea.symm) (ec.trans eb.symm)).elim
    Or.inl fun h => Or.inr (mem_singleton.mpr (h.resolve_right hne.symm)))

variable {J : Type*} [DecidableEq J]

def agreeSet (a : W → J → ι) (T : Finset J) (x : J → ι) :=
  univ.filter fun w => ∀ j ∈ T, a w j = x j

lemma agree {a : W → J → ι} {T : Finset J} {x : J → ι} {w : W}
    (hw : w ∈ agreeSet a T x) : ∀ j ∈ T, a w j = x j := (mem_filter.mp hw).2

theorem completions (a : W → Fin r → ι) (ha : Twice a)
    (T : Finset (Fin r)) (x : Fin r → ι) :
    (agreeSet a T x).card * Fintype.card ι ^ T.card ≤ 2 * Fintype.card ι ^ r := by
  let f := fun w (i : ↥(Tᶜ)) => a w i
  have same : ∀ u ∈ agreeSet a T x, ∀ v ∈ agreeSet a T x, f u = f v → a u = a v := by
    intro u hu v hv e
    funext j
    by_cases hj : j ∈ T
    · exact (agree hu j hj).trans (agree hv j hj).symm
    · exact congrFun e ⟨j,mem_compl.mpr hj⟩
  have le := twice_count (agreeSet a T x) f (fun u hu v hv w hw e d =>
    ha u v w (same u hu v hv e) (same u hu w hw d))
  rw [Fintype.card_fun,Fintype.card_coe] at le
  apply (Nat.mul_le_mul_right _ le).trans
  rw [mul_assoc,← pow_add,card_compl_add_card,Fintype.card_fin]

def Regular (a : W → J → ι) (k C : ℕ) : Prop :=
  ∀ T x, (agreeSet a T x).card * Fintype.card ι ^ T.card ≤ C * k ^ T.card * Fintype.card W

lemma regular_heavy (a : W → Fin r → ι) (ha : Twice a) (hc : 1 ≤ C)
    (hw : Fintype.card ι ^ r ≤ C * k * Fintype.card W) :
    Regular a k (2*C) := by
  intro T x
  by_cases e : T.card = 0
  · rw [e,pow_zero,pow_zero,mul_one,mul_one]
    exact (card_le_univ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  apply (completions a ha T x).trans
  calc
    _ ≤ 2 * (C * k * Fintype.card W) := Nat.mul_le_mul_left 2 hw
    _ ≤ _ := by
      rw [← mul_assoc,← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow e k))

lemma regular_light (a : W → Fin (r+1) → ι) (ha : Twice a) (hc : 1 ≤ C)
    (hw : Fintype.card ι ^ r ≤ C * Fintype.card W)
    (hk : Fintype.card ι ≤ k^2)
    (hl : ∀ u, k * (univ.filter fun w => ∃ j, a w j = u).card ≤ Fintype.card ι ^ r) :
    Regular a k (2*C) := by
  intro T x
  rcases lt_trichotomy T.card 1 with e|e|e
  · rw [show T.card = 0 by omega,pow_zero,pow_zero,mul_one,mul_one]
    exact (card_le_univ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    have sub : agreeSet a T x ⊆ univ.filter (fun w => ∃ j, a w j = x i) :=
      fun w h => mem_filter.mpr ⟨mem_univ _,i,agree h i hi⟩
    have t := (Nat.mul_le_mul_left k (card_le_card sub)).trans ((hl (x i)).trans hw)
    rw [e,pow_one,pow_one]
    calc
      _ ≤ (agreeSet a T x).card * k^2 := Nat.mul_le_mul_left _ hk
      _ = k * (k * (agreeSet a T x).card) := by ring
      _ ≤ k * (C * Fintype.card W) := Nat.mul_le_mul_left _ t
      _ ≤ _ := by nlinarith [Nat.zero_le (k * C * Fintype.card W)]
  · apply (completions a ha T x).trans
    have hk' : Fintype.card ι ≤ k^T.card := by
      by_cases hz : k = 0
      · simp [hz] at hk
        exact hk.le.trans (Nat.zero_le _)
      exact hk.trans (Nat.pow_le_pow_right (by omega) e)
    rw [pow_succ]
    exact (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hw hk')).trans_eq (by ring)

variable [Nonempty W] [Nonempty ι]

theorem Regular.spread [Fintype J] {a : W → J → ι} (ha : Regular a k C) :
    Many.Spread (flat W) (flat ι) a k C := by
  apply Many.spread_of_prob
  intro T x
  simp only [flat]
  rw [sum_const,nsmul_eq_mul,prod_const,inv_pow]
  have hw : 0 < (Fintype.card W : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hi : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hw (by positivity)]
  have e := ha T x
  unfold agreeSet at e
  norm_cast
  convert e using 1
  congr 2
  ext w
  simp

end
end HFold

namespace HFold
open Finset Green27.Walk
noncomputable section
variable {W ι : Type*} [Fintype W] [Fintype ι] [DecidableEq ι] {r k : ℕ} {C : ℝ}

def background (q : Law ι) (z : ι) : Law ι where
  p i := (q.p i + if i = z then 1 else 0) / 2
  positive i := by have := q.positive i; split <;> positivity
  total := by simp_rw [div_eq_mul_inv]; rw [← sum_mul,sum_add_distrib,q.total]; norm_num

lemma change_law (P : Law W) (q : Law ι) (z : ι) (a : W → Fin r → ι)
    (ha : Many.Spread P q a k C) :
    Many.Spread P (background q z) a k (2^r * C) := by
  intro T x
  have hit (u v : ι) : (background q z).hit u v ≤ 2 * q.hit u v := by
    by_cases e : u = v
    · subst u
      simp only [Law.hit,ite_true,background,inv_div]
      rw [div_eq_mul_inv]
      have h := q.positive v
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact inv_anti₀ h (le_add_of_nonneg_right
        (by split <;> norm_num : (0:ℝ) ≤ if v = z then 1 else 0))
    · simp [Law.hit,e]
  have hc : 0 ≤ C := by simpa [Law.const] using
    (show 0 ≤ C * (k:ℝ)^(∅ : Finset (Fin r)).card from
      le_trans (P.nonneg (fun _ => prod_nonneg fun _ _ => q.hit_nonneg _ _)) (ha ∅ x))
  calc
    _ ≤ P.mean (fun w => ∏ j ∈ T, 2 * q.hit (a w j) (x j)) :=
      P.mono fun w => prod_le_prod₀ (fun _ _ => (background q z).hit_nonneg _ _) (fun _ _ => hit _ _)
    _ = (2:ℝ)^T.card * P.mean (fun w => ∏ j ∈ T, q.hit (a w j) (x j)) := by
      simp only [prod_mul_distrib,prod_const,Law.mul_left]
    _ ≤ 2^r * (C * (k:ℝ)^T.card) :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by simpa using card_le_univ T))
        (ha T x) (P.nonneg (fun _ => prod_nonneg fun _ _ => q.hit_nonneg _ _)) (by positivity)
    _ = _ := (mul_assoc ..).symm

def pad (z : ι) (a : W → Fin r → ι) (w : W) : Fin (r+1) → ι := Fin.cons z (a w)

lemma pad_spread (P : Law W) (q : Law ι) (z : ι) (a : W → Fin r → ι)
    (hk : 1 ≤ k) (hc : 0 ≤ C) (ha : Many.Spread P (background q z) a k C) :
    Many.Spread P (background q z) (pad z a) k (2 * C) := by
  intro T x
  let U := univ.filter fun i : Fin r => i.succ ∈ T
  have hu : U.card ≤ T.card := card_le_card_of_injOn Fin.succ
    (fun _ hi => (mem_filter.mp hi).2) (Fin.succ_injective _).injOn
  let b := background q z
  have first : (if (0 : Fin (r+1)) ∈ T then b.hit z (x 0) else 1) ≤ 2 := by
    split
    · by_cases e : z = x 0
      · rw [← e]
        simp only [b,background,Law.hit,ite_true,inv_div]
        exact (div_le_iff₀ (by linarith [q.positive z] : 0 < q.p z + 1)).mpr
          (by linarith [q.positive z])
      · simp [Law.hit,e]
    · norm_num
  have bound (w : W) : (∏ i ∈ T, b.hit (pad z a w i) (x i)) ≤
      2 * ∏ j ∈ U, b.hit (a w j) (x j.succ) := by
    have aux : T = univ.filter (fun j => j ∈ T) := by ext; simp
    conv_lhs => rw [aux,prod_filter,Fin.prod_univ_succ]
    simp only [U,prod_filter,pad,Fin.cons_zero,Fin.cons_succ]
    exact mul_le_mul_of_nonneg_right first (prod_nonneg fun i _ => by
      split; exact b.hit_nonneg _ _; exact zero_le_one)
  apply (P.mono bound).trans
  rw [Law.mul_left,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ha U (fun j => x j.succ)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by exact_mod_cast hk) hu) hc)) (by norm_num)

end
end HFold
