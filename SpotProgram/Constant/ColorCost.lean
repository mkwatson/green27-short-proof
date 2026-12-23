module

public import SpotProgram.Constant.ColorScale
public import SpotProgram.Constant.SumCounts
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Summable endpoint cost at one resolution. -/

namespace Green27.Constant

open Finset Real
open scoped Pointwise

noncomputable section

def Shorter {G : Type*} [AddCommGroup G] [DecidableEq G] (A : Finset G) (k t : ℕ) : Prop :=
  1 ≤ t ∧ t ≤ k ∧ ∀ s, 1 ≤ s → s ≤ t → E A s ≤ E A t * √((s : ℝ) / t)

def psi (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ 2 * ((√2)⁻¹) ^ j

theorem dyadic_tail (C : ℝ) :
    ∃ J : ℕ, 10 ≤ J ∧ ∀ s : Finset ℕ, (∀ i ∈ s, J ≤ i) → C * ∑ j ∈ s, psi j ≤ 1 / 4 := by
  let r : ℝ := (√2)⁻¹
  have hr₀ : 1 < √(2 : ℝ) := by
    simpa using Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) < 2 by norm_num)
  have hr : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg (by dsimp [r]; positivity)]
    exact inv_lt_one_of_one_lt₀ hr₀
  have h₀ : Summable (fun j : ℕ => r ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 0 hr
  have h₁ : Summable (fun j : ℕ => (j : ℝ) * r ^ j) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h₂ := summable_pow_mul_geometric_of_norm_lt_one 2 hr
  have hsum : Summable psi := by
    refine ((h₂.add (h₁.mul_left 2)).add h₀).congr ?_
    intro j
    dsimp [psi, r]
    ring
  obtain ⟨s₀, hs₀⟩ := summable_iff_vanishing_norm.mp (hsum.mul_left C)
    (1 / 4) (by norm_num)
  refine ⟨max 10 (s₀.sup id + 1), le_max_left _ _, ?_⟩
  intro s hs
  have hd : Disjoint s s₀ := by
    apply Finset.disjoint_left.mpr
    intro j hj hj₀
    have hup : j ≤ s₀.sup id := Finset.le_sup (f := id) hj₀
    have hlow := (le_max_right 10 (s₀.sup id + 1)).trans (hs j hj)
    omega
  rw [Finset.mul_sum]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using (hs₀ s hd).le)

end
end Green27.Constant

namespace Green27.Constant.Color
open Finset Real Tableaux
open scoped Pointwise Classical
noncomputable section

def rounds (b j : ℕ) := 6*((b+2)*j)
def degree (b : ℕ) := 16*(b+2)
def coefficient (b : ℕ) : ℝ := 12*(6*((b:ℝ)+2)+1)^2

variable {b j N t k q : ℕ}

/-- Six applications of the aggregate contraction more than halve
the total number of active positions. -/
theorem rounds_enough (hj : 1 ≤ j) (hN : N ≤ (2^j)^b*t) :
    2*7^(rounds b j)*N ≤ 8^(rounds b j)*slots t (2^j) := by
  let l := (b+2)*j
  have hf : 2^l * 7^(rounds b j) ≤ 8^(rounds b j) := by
    unfold rounds
    rw [pow_mul (7:ℕ) 6, pow_mul (8:ℕ) 6, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide : 2*7^6 ≤ (8:ℕ)^6) _
  have hs : t ≤ 2^j * slots t (2^j) :=
    (show t ≤ 28*t by omega).trans (Nat.lt_mul_div_succ _ (by positivity : 0 < 2^j)).le
  calc
    _ ≤ (2^j)*7^(rounds b j)*((2^j)^b*(2^j * slots t (2^j))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right (n:=2) (by decide) hj))
        (hN.trans (Nat.mul_le_mul_left _ hs))
    _ = 2^l * 7^(rounds b j) * slots t (2^j) := by
      rw [show 2^l = (2^j:ℕ)^(b+2) by unfold l; rw [mul_comm, pow_mul]]
      rw [pow_add (2^j:ℕ) b]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ hf

theorem load_le (hj : 1 ≤ j) (hN : N ≤ (2^j)^b*t) :
    2*(2^(rounds b j+1)*N) ≤ (2^j)^(degree b)*t := by
  have hh : rounds b j + 2 + j*b ≤ j*(degree b) := by
    unfold rounds degree
    nlinarith
  calc
    _ ≤ 2*(2^(rounds b j+1)*((2^j)^b*t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hN)
    _ = 2^(rounds b j+2+j*b)*t := by
      rw [pow_add (2:ℕ) (rounds b j+2), pow_mul (2:ℕ) j b,pow_succ (2:ℕ) (rounds b j+1)]
      ring
    _ ≤ _ := by
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hh)

theorem slots_ratio (hq : 0 < q) (ht : q ≤ t) :
    √((slots t q:ℝ)/t) ≤ 6/√(q:ℝ) := by
  have htp : 0 < (t:ℝ) := Nat.cast_pos.mpr (hq.trans_le ht)
  have hqp : 0 < (q:ℝ) := Nat.cast_pos.mpr hq
  have hle : slots t q*q ≤ 29*t := by
    unfold slots
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self (28*t) q
    omega
  have hreal : (slots t q:ℝ)*q ≤ 6^2*(t:ℝ) := by
    norm_num
    exact_mod_cast (show slots t q*q ≤ 36*t by omega)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt hqp.le]
  exact (div_le_div_iff₀ htp hqp).mpr hreal

theorem rounds_le (b j : ℕ) : (rounds b j : ℝ) + 1 ≤
    (6 * ((b : ℝ) + 2) + 1) * ((j : ℝ) + 1) := by
  unfold rounds
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) b,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (Nat.cast_nonneg (α := ℝ) j)]

theorem cost_pos (b : ℕ) : 0 < coefficient b := by unfold coefficient; positivity

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A B X P : Finset G}
  {d m : ℕ}

theorem endpoint_cost (hs : Shorter A k t) (hB : B ⊆ A) (hb : 0 ∈ B)
    (hj : 128 ≤ 2^j) (ht : 2^j ≤ t) (b : ℕ) :
    (2*((rounds b j:ℝ)+1)^2)*E B (slots t (2^j)) ≤ coefficient b * psi j * E A t := by
  let s := slots t (2^j)
  have h1 : E B s ≤ E A s :=
    Real.log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hb⟩)))
      (Nat.cast_le.mpr (card_le_card (nsmul_subset_nsmul_left hB)))
  have h2 := h1.trans (hs.2.2 _ (slots_pos t (2^j))
    (slots_le hj hs.1))
  have he : 0 ≤ E A t := log_natCast_nonneg _
  have hh := h2.trans (mul_le_mul_of_nonneg_left (slots_ratio (by positivity) ht) he)
  have h3 := pow_le_pow_left₀ (show 0 ≤ (rounds b j:ℝ)+1 by positivity) (rounds_le b j) 2
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2)) hh
    (log_natCast_nonneg _) (by positivity)).trans
  have hroot : √(((2 ^ j : ℕ) : ℝ)) = (√2) ^ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    rw [← pow_mul, Nat.mul_comm j 2, pow_mul, Real.sq_sqrt (by norm_num)]
  unfold coefficient psi
  rw [hroot, div_eq_mul_inv, ← inv_pow]
  exact le_of_eq (by ring)

/-- A common log estimate for the two ways to record the errors. -/
theorem count_log {l s u v : ℕ} {R : Finset G} (hb : 0 ∈ B) (hp : 0 ∈ P)
    (hR : 0 ∈ R) (hz : 0 ∈ X)
    (hh : (N • X).card ≤ 2 * ((s • B).card ^ ((l+1)*(l+2)) *
        ((u • P).card * (v • R).card))) :
    E X N ≤ ((l:ℝ)+1)*(l+2) * E B s + E P u + E R v + log 2 := by
  have ha : 0 < ((s • B).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hb⟩))
  have hu : 0 < ((u • P).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hp⟩))
  have hv : 0 < ((v • R).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hR⟩))
  have hh' := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hz⟩)))
    (Nat.cast_le (α:=ℝ) |>.mpr hh)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow] at hh'
  rw [log_mul (by norm_num) (by exact (mul_pos (pow_pos ha _) (mul_pos hu hv)).ne'),
    log_mul (pow_pos ha _).ne' (mul_pos hu hv).ne',log_pow,log_mul hu.ne' hv.ne'] at hh'
  push_cast at hh'
  unfold E
  linarith only [hh']

/-- The only objects charged outside the endpoint term are prescribed
row errors and the small auxiliary alphabet selected in each round. -/
theorem estimate (h : Offers B X P d m) (he : -P = P) (hp : 0 ∈ P)
    (hb : 0 ∈ B) (hB : B ⊆ A) (hx : X ⊆ B-B) (hz : 0 ∈ X)
    (hd : 0 < d) (hc : B.card ≤ slots t (2^j)*d)
    (hs : Shorter A k t) (hj : 128 ≤ 2^j) (ht : 2^j ≤ t)
    (hN : N ≤ (2^j)^b*t) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ rounds b j*m ∧
      E X N ≤ coefficient b * psi j * E A t + E P (2^(rounds b j+1)*N) +
        E (tags (rounds b j) R) (10*N) + log 2 := by
  have hj' : 1 ≤ j := by by_contra! h'; rw [show j=0 by omega] at hj; norm_num at hj
  obtain ⟨R,hR,hr,hh⟩ := h.tagged he hp hb hd hc (slots_pos _ _) hx (rounds_enough hj' hN)
  refine ⟨R,hR,hr,?_⟩
  have hl := count_log hb hp (tags_zero _ _) hz hh
  have hc' := endpoint_cost hs hB hb hj ht b
  have hdiff := mul_le_mul_of_nonneg_right
    (show ((rounds b j:ℝ)+1)*(rounds b j+2) ≤ 2*((rounds b j:ℝ)+1)^2 by
      nlinarith only [Nat.cast_nonneg (α:=ℝ) (rounds b j),sq_nonneg (rounds b j:ℝ)])
    (show 0 ≤ E B (slots t (2^j)) from log_natCast_nonneg _)
  linarith only [hl,hc',hdiff]

theorem mono_E (ha : 0 ∈ A) (hB : B ⊆ A) (h : N ≤ t) : E B N ≤ E A t := by
  by_cases hn : (N • B).Nonempty
  · exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr hn))
      (Nat.cast_le.mpr (card_le_card (nsmul_subset_nsmul hB ha h)))
  · simpa only [E,not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,log_zero] using
      log_natCast_nonneg (t • A).card

theorem repeat_E {r : ℕ} (hb : 0 ∈ B) (hn : N ≤ r*t) : E B N ≤ (r:ℝ)*E B t := by
  apply (mono_E hb (Subset.refl _) hn).trans
  unfold E
  rw [Nat.mul_comm r t,mul_nsmul,← Real.log_pow]
  exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul (Nonempty.nsmul ⟨0,hb⟩))))
    (by exact_mod_cast card_nsmul_le)

def auxCost (b j : ℕ) : ℝ :=
  20 * (3 + log ((rounds b j:ℝ)*(28*(rounds b j:ℝ)*((2^j:ℕ):ℝ)+1)+2))

theorem aux_nonneg (b j : ℕ) : 0 ≤ auxCost b j := by
  unfold auxCost
  have := Real.log_nonneg (show 1 ≤ (rounds b j:ℝ)*(28*(rounds b j:ℝ)*((2^j:ℕ):ℝ)+1)+2 by
    have : 0 ≤ (rounds b j:ℝ)*(28*(rounds b j:ℝ)*((2^j:ℕ):ℝ)+1) := by positivity
    linarith)
  positivity

theorem aux_bound {R : Finset G} (hR : 0 ∈ R) (ht : 0 < t) (hk : t ≤ k)
    (hN : N ≤ 2*t)
    (hr : (R.erase 0).card ≤ rounds b j*(2*(7*cap k t (2^j)))) :
    E (tags (rounds b j) R) (10*N) ≤ auxCost b j * t + 40*t*log ((k:ℝ)/t) := by
  apply (repeat_E (tags_zero _ _) (show 10*N ≤ 20*t by omega)).trans
  have hr' : R.card*t ≤ (28*rounds b j*2^j+1)*k^2 := by
    have hkt : t ≤ k^2 := hk.trans (by
      simpa using (Nat.pow_le_pow_right (n:=k) (by omega) (by decide : 1 ≤ (2:ℕ))))
    have hh : t ≤ 2^j*k^2 := hkt.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have hcap : cap k t (2^j)*t ≤ 2*(2^j*k^2) := by
      unfold cap
      rw [Nat.succ_mul]
      have := Nat.div_mul_le_self (2^j*k^2) t
      omega
    calc
      _ ≤ (rounds b j*(2*(7*cap k t (2^j)))+1)*t :=
        Nat.mul_le_mul_right t (by rw [← card_erase_add_one hR]; exact Nat.add_le_add_right hr _)
      _ = 14*rounds b j*(cap k t (2^j)*t) + t := by ring
      _ ≤ 14*rounds b j*(2*(2^j*k^2)) + k^2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hcap) hkt
      _ = _ := by ring
  let l := rounds b j
  have htK : t ≤ k^2 := hk.trans (Nat.le_self_pow (by decide) _)
  have htags : (tags l R).card*t ≤ (l*(28*l*2^j+1)+1)*k^2 := calc
    _ ≤ (l*R.card+1)*t := Nat.mul_le_mul_right _ (tags_card _ _)
    _ = l*(R.card*t)+t := by ring
    _ ≤ l*((28*l*2^j+1)*k^2)+k^2 := Nat.add_le_add (Nat.mul_le_mul_left _ hr') htK
    _ = _ := by ring
  let C : ℝ := (l:ℝ)*(28*l*((2^j:ℕ):ℝ)+1)+1
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hh : 1 ≤ (k:ℝ)/t := (one_le_div ht').mpr (by exact_mod_cast hk)
  have hc : 1 ≤ C := le_add_of_nonneg_left (by positivity)
  have hR' : ((tags l R).card:ℝ) ≤ C*t*((k:ℝ)/t)^2 := by
    rw [show C*t*((k:ℝ)/t)^2 = C*k^2/t by field_simp]
    apply (le_div_iff₀ ht').mpr
    unfold C
    exact_mod_cast htags
  refine (mul_le_mul_of_nonneg_left (representatives_exact _ ht hc hh hR')
    (Nat.cast_nonneg _)).trans ?_
  unfold C l auxCost
  rw [add_assoc _ (1:ℝ) 1,show (1:ℝ)+1=2 by norm_num]
  push_cast
  linarith only [Nat.cast_nonneg (α:=ℝ) t]

end
end Green27.Constant.Color
