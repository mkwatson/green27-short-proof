import HFold.Round

open Finset Green27 Green27.Walk
open scoped Pointwise
namespace HFold

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Recolouring two sites has at most four preimages. -/
lemma colour_count (a b : ι) (hne : a ≠ b) :
    Fintype.card (ι → Bool) ≤ 4 * (univ.filter fun c : ι → Bool =>
      c a = true ∧ c b = false).card := by
  let U := univ.filter fun c : ι → Bool => c a = true ∧ c b = false
  let paint (c : ι → Bool) (i : ι) := if i = a then true else if i = b then false else c i
  let enc (c : ι → Bool) : (Bool × Bool) × U :=
    ((c a,c b),⟨paint c,mem_filter.mpr ⟨mem_univ _,by simp [paint,hne.symm]⟩⟩)
  have hinj : Function.Injective enc := by
    intro c d he
    have h := congrArg (fun x : (Bool × Bool) × U => x.2.val) he
    funext i
    by_cases e : i = a
    · subst i; exact congrArg (fun x : (Bool × Bool) × U => x.1.1) he
    by_cases g : i = b
    · subst i; exact congrArg (fun x : (Bool × Bool) × U => x.1.2) he
    change paint c = paint d at h
    simpa [paint,e,g] using congrFun h i
  have t := Fintype.card_le_of_injective enc hinj
  rw [Fintype.card_prod,Fintype.card_coe] at t
  simpa only [Fintype.card_prod,Fintype.card_bool,show 2 * 2 = 4 by decide] using t

lemma cut (S : Finset ι) (f : ι → ι) (hf : ∀ i ∈ S, i ≠ f i) :
    ∃ T ⊆ S, S.card ≤ 4*T.card ∧ ∀ i ∈ T, f i ∉ T := by
  let good (c : ι → Bool) (i : ι) := c i = true ∧ c (f i) = false
  let red (c : ι → Bool) := S.filter (good c)
  obtain ⟨c,_,hc⟩ := univ.exists_max_image (fun d => (red d).card) univ_nonempty
  refine ⟨red c,filter_subset _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := ι → Bool))
    calc
      _ = ∑ _i ∈ S, Fintype.card (ι → Bool) := by simp
      _ ≤ ∑ i ∈ S, 4 * (univ.filter fun d => good d i).card :=
        sum_le_sum (fun i hi => colour_count _ _ (hf i hi))
      _ = 4 * ∑ d, (red d).card := by
        rw [← mul_sum]
        simp only [red,card_filter]
        rw [sum_comm]
      _ ≤ 4 * ∑ _d : ι → Bool, (red c).card :=
        Nat.mul_le_mul_left _ (sum_le_sum hc)
      _ = _ := by simp [mul_comm,mul_left_comm]
  · intro i hi h
    exact Bool.false_ne_true (((mem_filter.mp hi).2.2).symm.trans (mem_filter.mp h).2.1)

abbrev tableCost (h : ℕ) := 2^h * h.factorial * h

end HFold
