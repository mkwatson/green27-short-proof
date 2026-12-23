module

public import SpotProgram.InverseBoth
public import SpotProgram.PrimeLower

@[expose] public section

/-! A family of no-unique-sum sets simultaneously obstructs contained unions
of translated self-sums and external covers built from small bases. -/
namespace Spot.Inverse
open Finset Green27
open scoped Pointwise Classical
noncomputable section

variable {p : ℕ} {ι : Type*}

def translates (J : Finset ι) (t : ι → ZMod p) (C : ι → Finset (ZMod p)) :=
  J.biUnion fun i => {t i} + (C i+C i)

lemma absorb (J : Finset ι) (t : ι → ZMod p) (C : ι → Finset (ZMod p)) :
    ∃ B : Finset (ZMod p), B.card ≤ 2*∑ i ∈ J, (C i).card ∧ translates J t C ⊆ B+B := by
  let F i := ({t i} + C i) ∪ C i
  refine ⟨J.biUnion F,?_,?_⟩
  · rw [mul_sum]
    exact card_biUnion_le.trans (sum_le_sum fun i _ =>
      (card_union_le _ _).trans (by rw [card_singleton_add,two_mul]))
  intro w hw
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp hw
  obtain ⟨a,ha,v,hv,rfl⟩ := mem_add.mp h
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hv
  rw [← add_assoc]
  exact add_mem_add (mem_biUnion.mpr ⟨i,hi,mem_union_left _ (add_mem_add ha hx)⟩)
    (mem_biUnion.mpr ⟨i,hi,mem_union_right _ hy⟩)

lemma inside_size {A : Finset (ZMod p)} {k : ℕ}
    (h : ∀ t, ∀ C : Finset (ZMod p), (∀ x ∈ C, ∀ y ∈ C, t+(x+y) ∈ A) →
      (C+C).card ≤ k) (J : Finset ι) (t : ι → ZMod p) (C : ι → Finset (ZMod p))
    (hs : translates J t C ⊆ A) : (translates J t C).card ≤ J.card*k := by
  refine card_biUnion_le_card_mul J _ k ?_
  intro i hi
  rw [card_singleton_add]
  exact h (t i) (C i) (fun x hx y hy => hs (mem_biUnion.mpr
    ⟨i,hi,add_mem_add (mem_singleton_self _) (add_mem_add hx hy)⟩))

/-- The number of summands controls the size of a contained union, while
the sum of the base sizes controls the obstruction to an external union.
Both conclusions hold simultaneously for all finite families. -/
theorem unions (hp : p.Prime) (hl : 128^13 ≤ Nat.log 2 p) :
    ∃ m : ℕ, 128 ≤ m ∧ m^13 ≤ Nat.log 2 p ∧ Nat.log 2 p + 1 ≤ 2*m^13 ∧
      ∃ A : Finset (ZMod p), 0 ∈ A ∧ NoUniqueSums A ∧ A.card ≤ 266*(Nat.log 2 p)^2 ∧
        ∀ (J : Finset ℕ) (t : ℕ → ZMod p) (C : ℕ → Finset (ZMod p)),
          (translates J t C ⊆ A → (translates J t C).card ≤ J.card*(16250*m^24)) ∧
          (2*(∑ i ∈ J, (C i).card) ≤ m^14 → m^24 < 64*(A \ translates J t C).card) := by
  obtain ⟨m,hm,h₁,h₂,A,hz,ha,hs,hin,hout⟩ := both_obstructions hp hl
  refine ⟨m,hm,h₁,h₂,A,hz,ha,hs.trans (Nat.mul_le_mul_left _ ?_),?_⟩
  · rw [show 26=13*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left h₁ _
  intro J t C
  refine ⟨inside_size hin J t C,?_⟩
  intro hc
  obtain ⟨B,hb,h⟩ := absorb J t C
  exact (hout B (hb.trans hc)).trans_le
    (Nat.mul_le_mul_left _ (card_le_card (sdiff_subset_sdiff (Subset.refl A) h)))

open Real in
lemma lower_nat_log :
    ∃ L : ℕ, ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), A.Nonempty → NoUniqueSums A →
      (Nat.log 2 p)^2 ≤ L*A.card := by
  obtain ⟨c,hc,lower⟩ := Green27.Color.prime_lower
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  let d := c * log 2 ^ 2
  have hd : 0 < d := by unfold d; positivity
  refine ⟨⌈d⁻¹⌉₊,?_⟩
  intro p hp A hn ha
  have he : (Nat.log 2 p:ℝ) * log 2 ≤ log p := by
    have h := log_le_log (Nat.cast_pos.mpr (show 0 < 2^(Nat.log 2 p) by positivity))
      (Nat.cast_le.mpr (Nat.pow_log_le_self 2 hp.ne_zero))
    simpa only [Nat.cast_pow,log_pow,Nat.cast_ofNat] using h
  have hm : (Nat.log 2 p:ℝ)^2 ≤ (⌈d⁻¹⌉₊:ℝ)*A.card := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil (d⁻¹)) (by positivity))
    rw [le_inv_mul_iff₀ hd]
    calc
      _ = c * ((Nat.log 2 p:ℝ)*log 2)^2 := by unfold d; ring
      _ ≤ c * (log p)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) hc.le
      _ ≤ _ := lower p hp A hn ha
  exact_mod_cast hm

/-- For each fixed budget q, at all sufficiently large primes a single
example rules out both an inner 1/q fraction and a logarithmic cover.
No bound on the base sizes is needed in the inner assertion. -/
theorem no_dichotomy (q : ℕ) :
    ∃ P : ℕ, ∀ p ≥ P, p.Prime →
      ∃ A : Finset (ZMod p), 0 ∈ A ∧ NoUniqueSums A ∧ A.card ≤ 266*(Nat.log 2 p)^2 ∧
        ∀ (J : Finset ℕ) (t : ℕ → ZMod p) (C : ℕ → Finset (ZMod p)),
          (J.card ≤ q → translates J t C ⊆ A → q*(translates J t C).card < A.card) ∧
          ((∑ i ∈ J, (C i).card) ≤ q*Nat.log 2 p → ¬ A ⊆ translates J t C) := by
  obtain ⟨L,lower⟩ := lower_nat_log
  let M := 128+4*q+L*q*q*16250
  refine ⟨2^(2*M^13),?_⟩
  intro p h hp
  have hh := (Nat.le_log_iff_pow_le (by decide : 1 < 2) hp.ne_zero).mpr h
  have hl : 128^13 ≤ Nat.log 2 p := (Nat.pow_le_pow_left (show 128 ≤ M by unfold M; omega) 13).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hh)
  obtain ⟨m,hm,h₁,h₂,A,hz,ha,hs,hc⟩ := unions hp hl
  have ht : M < m := lt_of_not_ge fun e =>
    (show 2*M^13 < 2*m^13 by omega).not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _))
  have h₃ : L*q*q*16250 < m := by unfold M at ht; omega
  have h₄ : 4*q ≤ m := by unfold M at ht; omega
  refine ⟨A,hz,ha,hs,?_⟩
  intro J t C
  obtain ⟨hin,hout⟩ := hc J t C
  constructor
  · intro hj hi
    apply Nat.lt_of_mul_lt_mul_left (a:=L)
    calc
      _ ≤ L*(q*(q*(16250*m^24))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        ((hin hi).trans (Nat.mul_le_mul_right _ hj)))
      _ = L*q*q*16250*m^24 := by ring
      _ < m*m^24 := Nat.mul_lt_mul_of_pos_right h₃ (pow_pos (by omega) _)
      _ = m^25 := by ring
      _ ≤ m^26 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = (m^13)^2 := by rw [← pow_mul]
      _ ≤ (Nat.log 2 p)^2 := Nat.pow_le_pow_left h₁ 2
      _ ≤ _ := lower _ hp A ⟨_,hz⟩ ha
  intro he hall
  have hh' := hout ((Nat.mul_le_mul_left 2 (he.trans (Nat.mul_le_mul_left q
    (Nat.le_of_succ_le h₂)))).trans (by
      rw [show 2*(q*(2*m^13)) = 4*q*m^13 by ring]
      exact (Nat.mul_le_mul_right _ h₄).trans_eq (by ring)))
  rw [sdiff_eq_empty_iff_subset.mpr hall,card_empty,mul_zero] at hh'
  exact Nat.not_lt_zero _ hh'

end
end Spot.Inverse
