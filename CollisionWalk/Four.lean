import Staircase.TrailMain

open Finset Real Filter
namespace Green27.M4

def PrimeBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, p.Prime → ∀ A : Finset (ZMod p), A.Nonempty → Four A →
    log p ≤ C * (A.card : ℝ) ^ (2/5 : ℝ) * log (2*A.card)^5

def LowerBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in primesAtTop, ∀ A : Finset (ZMod p), A.Nonempty → Four A →
    c * (log p)^(5/2:ℝ) / (log (log p))^(25/2:ℝ) ≤ A.card

theorem invert {n x C : ℝ} (hn1 : 1 ≤ n) (hx : 1 ≤ log x) (hx' : 1 ≤ x)
    (hc : 0 < C) (he : x ≤ C * n^(2/5:ℝ) * log (2*n)^5) :
    min 1 (((4^5*C)^(5/2:ℝ))⁻¹) * x^(5/2:ℝ) / (log x)^(25/2:ℝ) ≤ n := by
  have hn : 0 < n := by linarith
  have hl : 0 < log x := by linarith
  have hx0 : 0 < x := by linarith
  rw [div_le_iff₀ (by positivity)]
  rcases le_total n (x^3) with h | h
  · have hr := log_le_log hn h
    rw [log_pow] at hr
    have hn' : log (2*n) ≤ 4 * log x := by
      rw [log_mul (by norm_num) hn.ne']
      norm_num at hr
      linarith [log_le_sub_one_of_pos (x := 2) (by norm_num)]
    have hu : x ≤ (4^5*C) * n^(2/5:ℝ) * (log x)^5 := by
      apply he.trans
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (log_nonneg (by linarith))
        hn' 5) (by positivity : 0 ≤ C * n^(2/5:ℝ))).trans
      exact le_of_eq (by ring)
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity :
      0 ≤ x^(5/2:ℝ))).trans
    rw [inv_mul_le_iff₀ (by positivity)]
    have hh := Real.rpow_le_rpow hx0.le hu (by norm_num : (0:ℝ) ≤ 5/2)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity)
      (by positivity), ← Real.rpow_mul hn.le, ← Real.rpow_natCast_mul hl.le,
      show (2/5:ℝ) * (5/2) = 1 by norm_num, Real.rpow_one,
      show ((5:ℕ):ℝ) * (5/2) = 25/2 by norm_num,mul_assoc] at hh
    exact hh
  · apply (mul_le_of_le_one_left (by positivity : 0 ≤ x^(5/2:ℝ)) (min_le_left _ _)).trans
    have h' : x^(5/2:ℝ) ≤ x^3 := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hx' (by norm_num)
    exact (h'.trans h).trans (le_mul_of_one_le_right hn.le (Real.one_le_rpow hx (by norm_num)))

theorem inversion (h : PrimeBound) : LowerBound := by
  obtain ⟨C,hc,h⟩ := h
  refine ⟨min 1 (((4^5*C)^(5/2:ℝ))⁻¹),by positivity,eventually_inf_principal.mpr ?_⟩
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop 1)]
    with p h1 h2 hp A ha h4
  exact invert (by exact_mod_cast (show 1 ≤ A.card from card_pos.mpr ha)) h2 h1 hc (h p hp A ha h4)


theorem four_prime : PrimeBound := by
  obtain ⟨_,_,_,lower⟩ := Coincidence.coincidence_bound (by decide : 2 ≤ 2) (by decide : 2 ≤ 4)
  obtain ⟨C,hC,bound⟩ := lower (2/5) (by
    rw [Coincidence.pair_exponent (by decide),Trail.height_four]
    norm_num)
  refine ⟨Color.orderFactor * C, mul_pos Coincidence.orderFactor_pos hC, ?_⟩
  intro p hp A ne four
  have : Fact p.Prime := ⟨hp⟩
  have q : AtLeast 4 A := four
  obtain ⟨_,lo,sz⟩ := bound (ZMod p) A ne q.uniform
  rw [Nat.card_zmod, hp.minFac_eq] at lo
  rw [max_eq_right (q.card_le ne)] at sz
  have h := lo.trans (mul_le_mul_of_nonneg_left (sz.trans (min_le_right _ _))
    Coincidence.orderFactor_pos.le)
  rw [← mul_assoc,← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (log_two_mul
    (show 2 ≤ A.card by have := q.card_le ne; omega)) (by decide))
    (mul_nonneg (mul_pos Coincidence.orderFactor_pos hC).le (by positivity)))

theorem four_lower : LowerBound := inversion four_prime

theorem AtLeast.four {G : Type*} [AddCommGroup G] {A : Finset G} {k : ℕ}
    (h : AtLeast k A) (hk : 4 ≤ k) : Four A := by
  intro a ha b hb
  obtain ⟨x,hx,he,hd⟩ := h a ha b hb
  let f : Fin 4 → Fin k := Fin.castLE hk
  have hf : Function.Injective f := fun _ _ h => Fin.ext (congrArg (fun i : Fin k => i.val) h)
  exact ⟨x ∘ f,fun j => hx (f j),fun j => he (f j),fun j l ne => hd _ _ (hf.ne ne)⟩

theorem many_of_four (h : LowerBound) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in primesAtTop, ∀ k : ℕ, 4 ≤ k →
      ∀ A : Finset (ZMod p), A.Nonempty → AtLeast k A →
        c * (log p)^(5/2:ℝ) / (log (log p))^(25/2:ℝ) ≤ A.card := by
  obtain ⟨c,hc,hh⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [hh] with p hp k hk A ha h
  exact hp A ha (h.four hk)


/-- The same constants work even if k varies with the prime. -/
theorem many_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ p : ℕ in primesAtTop, ∀ k : ℕ, 4 ≤ k →
      ∀ A : Finset (ZMod p), A.Nonempty → AtLeast k A →
        c * (log p)^(5/2:ℝ) / (log (log p))^(25/2:ℝ) ≤ A.card :=
  many_of_four four_lower

open Asymptotics
/-- The real infimum over nonempty sets with at least four representations
of every sum, in the notation of Green27.Order. -/
noncomputable def realMinimum (p : ℕ) : ℝ :=
  sInf {x : ℝ | ∃ A : Finset (ZMod p), A.Nonempty ∧ Four A ∧ x = A.card}

lemma four_univ (p : ℕ) [NeZero p] (hp : 7 ≤ p) : Four (univ : Finset (ZMod p)) := by
  classical
  intro a _ b _
  let f (x : ZMod p) := s(x,a+b-x)
  let U := univ.image f
  have hm : ∀ x ∈ univ, f x ∈ U := fun x hx => mem_image_of_mem _ hx
  have ht : (univ : Finset (ZMod p)).card ≤ 2*U.card := by
    rw [card_eq_sum_card_fiberwise hm]
    apply le_trans (b := ∑ _z ∈ U, 2)
    · apply sum_le_sum
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      apply (card_le_card (t := {x,a+b-x}) _).trans ((card_insert_le ..).trans (by simp))
      intro y hy
      have he := Sym2.eq_iff.mp (mem_filter.mp hy).2
      exact mem_insert.mpr (he.imp And.left (fun h => mem_singleton.mpr h.1))
    · simp [mul_comm]
  rw [card_univ,ZMod.card] at ht
  have hc : Fintype.card (Fin 4) ≤ Fintype.card U := by
    rw [Fintype.card_fin,Fintype.card_coe]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  have hx (i) : ∃ x, f x = (e i).val := by
    obtain ⟨x,_,h⟩ := mem_image.mp (e i).prop
    exact ⟨x,h⟩
  choose x h using hx
  refine ⟨fun i t => if t then a+b-x i else x i,fun _ _ => mem_univ _,?_,?_⟩
  · intro i; simp
  · intro i j hn hh
    apply hn
    apply e.injective
    apply Subtype.ext
    rw [← h,← h]
    exact Sym2.eq_iff.mpr hh

theorem order_of_lower (h : LowerBound) :
    (fun p : ℕ => (log p)^(5/2:ℝ) / (log (log p))^(25/2:ℝ)) =O[primesAtTop] realMinimum := by
  obtain ⟨c,hc,h⟩ := h
  refine isBigO_iff.mpr ⟨c⁻¹,?_⟩
  have ht := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_inf_principal.mp h,eventually_ge_atTop 7,
    ht.eventually (eventually_ge_atTop 1)] with p hh h7 h1 hp
  let : NeZero p := ⟨by omega⟩
  change 1 ≤ log p at h1
  have hl := log_nonneg h1
  have h0 := zero_le_one.trans h1
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (log p)^(5/2:ℝ) / (log (log p))^(25/2:ℝ)),
    le_inv_mul_iff₀ hc,← mul_div_assoc]
  apply le_trans _ (le_abs_self (realMinimum p) |>.trans_eq (Real.norm_eq_abs _).symm)
  apply le_csInf
  · exact ⟨_,univ,univ_nonempty,four_univ p h7,rfl⟩
  rintro _ ⟨A,ha,hA,rfl⟩
  exact hh hp A ha hA

/-- The lower bound on the four-representation minimum along primes. -/
theorem green_27_four :
    (fun p : ℕ => (Real.log p)^(5/2:ℝ) / (Real.log (Real.log p))^(25/2:ℝ))
      =O[primesAtTop] realMinimum :=
  order_of_lower four_lower

end Green27.M4
