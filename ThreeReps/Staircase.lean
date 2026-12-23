import ThreeReps.StaircaseCore

/-! Multiset counting and a uniform constant for every step. -/
open Finset Real
open scoped Pointwise
namespace ThreeReps

/-- Stars and bars counts multisets of centres, even when the sums collide. -/
lemma count_centres {G : Type*} [AddCommGroup G] [DecidableEq G] (B : Finset G) (h : ℕ) :
    (h • B).card ≤ (B.card + h - 1).choose h := by
  classical
  let F : Sym B h → G := fun s => (s.toMultiset.map Subtype.val).sum
  have cover : h • B ⊆ univ.image F := by
    intro x hx
    obtain ⟨f, hf⟩ := mem_nsmul.mp hx
    refine mem_image.mpr ⟨Sym.mk (↑(List.ofFn f)) (by simp), mem_univ _, ?_⟩
    change (Multiset.map (fun b : B => (b : G)) ↑(List.ofFn f)).sum = x
    simpa [List.map_ofFn, Function.comp_def] using hf
  refine (card_le_card cover).trans (card_image_le.trans ?_)
  rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

lemma box_sum (p r h : ℕ) : h • box p r ⊆ box p (h*r) := by
  induction h with
  | zero =>
    intro x hx
    simp at hx
    simp [hx, box]
  | succ h ih =>
    rw [succ_nsmul, Nat.succ_mul]
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp (ih ha)
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
    obtain ⟨ul, ur⟩ := mem_Icc.mp hu
    obtain ⟨vl, vr⟩ := mem_Icc.mp hv
    rw [← Int.cast_add]
    exact in_box (by omega) (by omega)

lemma count_cover {p r h : ℕ} {C B : Finset (ZMod p)} (hc : C ⊆ B + box p r) :
    (h • C).card ≤ (B.card + h - 1).choose h * (2*(h*r)+1) := by
  have sub : h • C ⊆ h • B + h • box p r := by
    rw [← smul_add]
    exact nsmul_subset_nsmul_left hc
  exact (card_le_card sub).trans (card_add_le.trans
    (Nat.mul_le_mul (count_centres B h) ((card_le_card (box_sum p r h)).trans (card_box p _))))

lemma exp_le_central (n : ℕ) : 2^n ≤ Nat.centralBinom n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos n)
    rw [Nat.succ_mul_centralBinom_succ, pow_succ]
    calc
      _ = 2 * (n+1) * 2^n := by rw [Nat.succ_eq_add_one]; ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

private lemma has_step (k : ℕ) : ∃ h : ℕ, 1 ≤ h ∧ 2*k ≤ Nat.centralBinom h :=
  ⟨2*k+1, by omega, le_trans (by have := Nat.lt_two_pow_self (n := 2*k+1); omega)
    (exp_le_central _)⟩

/-- Least positive h for which the central binomial coefficient is at least 2k. -/
noncomputable def height (k : ℕ) := Nat.find (has_step k)

theorem height_spec (k : ℕ) : 1 ≤ height k ∧ 2*k ≤ Nat.centralBinom (height k) :=
  Nat.find_spec (has_step k)

theorem height_min {k h : ℕ} (hh : 1 ≤ h) (hk : 2*k ≤ Nat.centralBinom h) :
    height k ≤ h := Nat.find_min' (has_step k) ⟨hh, hk⟩

lemma height_bounds {k : ℕ} (hk : 2 ≤ k) :
    2 ≤ height k ∧ 2^(height k - 1) ≤ 2*k-1 ∧ 2*k ≤ 4^height k := by
  obtain ⟨hh, hc⟩ := height_spec k
  have h2 : 2 ≤ height k := by
    by_contra! h
    rw [show height k = 1 by omega, show Nat.centralBinom 1 = 2 by decide] at hc
    omega
  refine ⟨h2, ?_, hc.trans (Nat.centralBinom_le_four_pow _)⟩
  have prev : Nat.centralBinom (height k - 1) < 2*k := by
    by_contra! h
    have := height_min (by omega) h
    omega
  exact (exp_le_central _).trans (by omega)

/-- Finite bound before relaxing the binomial coefficient. -/
theorem staircase_finite {k p : ℕ} (hk : 2 ≤ k) (hp : 2*k-1 ≤ p) :
    ∃ C : Finset (ZMod p), 0 ∈ C ∧ KReps k (height k • C) ∧
      (height k • C).card ≤ (2 * Nat.log 2 p).choose (height k) *
        (5 * height k * 4^height k) := by
  let m := k-1
  have dm : 2*m+1 = 2*k-1 := by omega
  obtain ⟨C, B, L, h0, hd, hc, hb, hl⟩ := core_cover (m := m) (p := p) (by omega)
  rw [dm] at hd hl
  obtain ⟨hh, lo, hi⟩ := height_bounds hk
  have depth : height k - 1 + L ≤ Nat.log 2 p := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ lo).trans hl
  refine ⟨C, h0, sumset_reps (height_spec k).2 hd, (count_cover hc).trans ?_⟩
  apply Nat.mul_le_mul (Nat.choose_le_choose _ (by omega))
  calc
    2*(height k*(5*m+1))+1 ≤ height k * (2*(5*m+1)+1) := by nlinarith
    _ ≤ height k * (5*4^height k) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

noncomputable def coefficient (h : ℕ) : ℝ :=
  5 * h * (8 / log 2)^h / h.factorial

lemma relax_count (p h : ℕ) :
    (((2 * Nat.log 2 p).choose h * (5 * h * 4^h) : ℕ) : ℝ) ≤
      coefficient h * (log p)^h := by
  have hl : (Nat.log 2 p : ℝ) ≤ log p / log 2 := by
    simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb p 2
  rw [Nat.cast_mul]
  calc
    _ ≤ ((↑(2 * Nat.log 2 p : ℕ) : ℝ)^h / h.factorial) *
        ↑(5 * h * 4^h : ℕ) :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div _ _) (by positivity)
    _ ≤ ((2 * (log p / log 2))^h / h.factorial) * ↑(5 * h * 4^h : ℕ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      gcongr
    _ = _ := by
      unfold coefficient
      push_cast
      rw [show 8 / log 2 = 2 * (1 / log 2) * 4 by ring]
      simp only [div_eq_mul_inv, mul_pow]
      ring

theorem staircase_witness {k p : ℕ} (hk : 2 ≤ k) (hp : 2*k-1 ≤ p) :
    ∃ C : Finset (ZMod p), 0 ∈ C ∧ KReps k (height k • C) ∧
      ((height k • C).card : ℝ) ≤ coefficient (height k) * (log p)^height k := by
  obtain ⟨C, h0, hr, hc⟩ := staircase_finite hk hp
  exact ⟨C, h0, hr, (Nat.cast_le.mpr hc).trans (relax_count p _)⟩

theorem minimum_attained {k p : ℕ} (hk : 2 ≤ k) (hp : 2*k-1 ≤ p) :
    ∃ A : Finset (ZMod p), A.card = M k p ∧ A.Nonempty ∧ KReps k A := by
  obtain ⟨C, h0, hr, _⟩ := staircase_finite hk hp
  exact Nat.sInf_mem
    (s := {n : ℕ | ∃ A : Finset (ZMod p), A.card = n ∧ A.Nonempty ∧ KReps k A})
    ⟨_, _, rfl, ⟨0, zero_mem_nsmul h0⟩, hr⟩

theorem staircase_explicit {k p : ℕ} (hk : 2 ≤ k) (hp : 2*k-1 ≤ p) :
    (M k p : ℝ) ≤ coefficient (height k) * (log p)^height k := by
  obtain ⟨C, h0, hr, hc⟩ := staircase_witness hk hp
  have hmin : M k p ≤ (height k • C).card := Nat.sInf_le ⟨_, rfl, ⟨0, zero_mem_nsmul h0⟩, hr⟩
  exact (Nat.cast_le.mpr hmin).trans hc

lemma coefficient_bound (h : ℕ) :
    coefficient h ≤ 5 * (8 / log 2) * exp (8 / log 2) := by
  have lp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  cases h with
  | zero =>
    simp [coefficient]
    positivity
  | succ n =>
    calc
      _ = 5 * (8 / log 2) * ((8 / log 2)^n / n.factorial) := by
        rw [coefficient, Nat.factorial_succ, Nat.cast_mul, pow_succ]
        have hn : (↑(n+1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n)
        (by positivity)

/-- One absolute constant for every k and every admissible modulus. -/
theorem staircase :
    ∃ K : ℝ, 0 < K ∧ ∀ k p : ℕ, 2 ≤ k → 2*k-1 ≤ p →
      (M k p : ℝ) ≤ K * (log p)^height k := by
  have lp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨5 * (8 / log 2) * exp (8 / log 2), by positivity, ?_⟩
  intro k p hk hp
  have hlog : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  exact (staircase_explicit hk hp).trans
    (mul_le_mul_of_nonneg_right (coefficient_bound _) (pow_nonneg hlog _))

theorem M_one (p : ℕ) : M 1 p = 1 := by
  let S := {n : ℕ | ∃ A : Finset (ZMod p), A.card = n ∧ A.Nonempty ∧ KReps 1 A}
  have h : 1 ∈ S := by
    refine ⟨{0}, by simp, by simp, ?_⟩
    intro t ht
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp ht
    apply card_pos.mpr
    exact ⟨_, mem_image_of_mem _ (mem_filter.mpr ⟨ha, by rwa [add_sub_cancel_left]⟩)⟩
  obtain ⟨A, ha, hn, _⟩ := Nat.sInf_mem (s := S) ⟨1, h⟩
  exact le_antisymm (Nat.sInf_le h) (ha ▸ card_pos.mpr hn : 1 ≤ sInf S)

/-- All positive k on the requested prime range, including the singleton case. -/
theorem staircase_prime :
    ∃ K : ℝ, 0 < K ∧ ∀ k p : ℕ, 1 ≤ k → p.Prime → 2*k-1 ≤ p →
      (M k p : ℝ) ≤ K * (log p)^height k := by
  obtain ⟨K, hK, bound⟩ := staircase
  have lp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨max K (log 2)⁻¹, hK.trans_le (le_max_left ..), ?_⟩
  intro k p hk prime hp
  have hlog : log 2 ≤ log p := Real.log_le_log (by norm_num) (by exact_mod_cast prime.two_le)
  rcases eq_or_lt_of_le hk with he | he
  · subst k
    have eq : height 1 = 1 := le_antisymm (height_min le_rfl (by decide)) (height_spec 1).1
    rw [M_one, Nat.cast_one, eq, pow_one]
    exact le_trans (by rw [inv_mul_cancel₀ lp.ne'] : (1 : ℝ) ≤ (log 2)⁻¹ * log 2)
      (mul_le_mul (le_max_right ..) hlog lp.le (hK.trans_le (le_max_left ..)).le)
  · exact (bound k p he hp).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (pow_nonneg (lp.le.trans hlog) _))

theorem height_ten : height 10 = 3 := by
  have hi : height 10 ≤ 3 := height_min (by decide) (by decide)
  have lo := (height_spec 10).2
  by_contra! ne
  have bad := lo.trans (Nat.centralBinom_strictMono.monotone (show height 10 ≤ 2 by omega))
  exact (by decide : ¬ 2*10 ≤ Nat.centralBinom 2) bad

/-- A single triple sumset handles the entire first three steps. -/
theorem staircase_ten {p : ℕ} (hp : 19 ≤ p) :
    ∃ C : Finset (ZMod p), 0 ∈ C ∧ (∀ k ≤ 10, KReps k (3 • C)) ∧
      ((3 • C).card : ℝ) ≤ coefficient 3 * (log p)^3 := by
  have w := staircase_witness (k := 10) (p := p) (by decide) hp
  rw [height_ten] at w
  obtain ⟨C, h0, hr, hc⟩ := w
  exact ⟨C, h0, fun _ hk t ht => hk.trans (hr t ht), hc⟩

end ThreeReps
