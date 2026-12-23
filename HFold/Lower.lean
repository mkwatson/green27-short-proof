import HFold.CappedSums
import HFold.Bound
import SpotProgram.ColorFinish

open Finset Real Green27

namespace HFold

private theorem NoUniqueSumsH.extend {G : Type*} [AddCommGroup G] {A : Finset G}
    {h k : ℕ} (hu : NoUniqueSumsH h A) (hk : h ≤ k) : NoUniqueSumsH k A := by
  induction k, hk using Nat.le_induction with
  | base => exact hu
  | succ k _ ih =>
    intro s hs hm
    obtain ⟨a,ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < s.card)
    obtain ⟨r,rfl⟩ := Multiset.exists_cons_of_mem ha
    have memr : ∀ z ∈ r, z ∈ A := fun z hz => hm z (Multiset.mem_cons_of_mem hz)
    obtain ⟨t,ht,hm',he,ne⟩ := ih r (by simpa using hs) memr
    exact ⟨a ::ₘ t, by simp [ht], by simpa [hm', hm a (by simp)],
      by simpa only [Multiset.sum_cons] using congrArg (a+·) he,
      fun e => ne (Multiset.cons_inj_right a |>.mp e)⟩

theorem mh_lower_two (h : ℕ) (hh : 2 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ (mh h p : ℝ) := by
  obtain ⟨c,hc,lower⟩ := multiset_group_lower h (by omega)
  refine ⟨c,hc,64,?_⟩
  intro p hp large
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨A,he,sz,hu⟩ := prime_minimum p hp (by omega)
  have adm := ((noUniqueSumsH_two_iff A).mpr hu).extend (show 2 ≤ h by omega)
  obtain ⟨B,eq,hB,prop⟩ := Nat.sInf_mem (s := {n : ℕ | ∃ S : Finset (ZMod p),
    S.card = n ∧ 2 ≤ n ∧ NoUniqueSumsH h S}) ⟨m p,A,he,sz,adm⟩
  change B.card = mh h p at eq
  change 2 ≤ mh h p at hB
  rw [← eq]
  exact lower (ZMod p) B (card_pos.mp ((by decide : 0 < 2).trans_le (eq.symm ▸ hB))) prop p
    (by simp [Nat.card_zmod,hp.minFac_eq]) large

theorem mh_lower (h : ℕ) (hh : 3 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ ≤ p →
      c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ (mh h p : ℝ) :=
  mh_lower_two h (by omega)

theorem mh_prime (h : ℕ) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ), p.Prime → ∀ A : Finset (ZMod p),
      2 ≤ A.card → NoUniqueSumsH h A → log p ≤ C * √(A.card:ℝ) * log A.card := by
  obtain ⟨C,hC,upper⟩ := capped_log h hh
  refine ⟨2*C,by positivity,?_⟩
  intro p hp A ha hu
  letI : Fact p.Prime := ⟨hp⟩
  have ne : A.Nonempty := card_pos.mp (by omega)
  have h := upper (ZMod p) A (fun _ => h) (by intros; omega) (hu.capped ne)
  rw [Nat.card_zmod, hp.minFac_eq] at h
  have comp : log (2*(A.card:ℝ)) ≤ 2*log A.card := by
    rw [log_mul (by norm_num) (by positivity)]
    have le := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ A.card by exact_mod_cast ha)
    linarith
  exact (h.trans (mul_le_mul_of_nonneg_left comp (by positivity))).trans_eq (by ring)

end HFold
