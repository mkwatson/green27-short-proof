module

public import SpotProgram.PairWeights.RadiusCost

@[expose] public section

/-!
# Compressing the cover from the dyadic layout

PROVED. The number of candidate centers and the accumulated marks fit the
gauge bounds. The weights in the packing estimate give one polynomial
bound per shift alphabet.
-/

namespace Green27.PairWeights.Color

open Finset Real Atlas Tableaux
open scoped Pointwise

theorem compress {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}
    {N t J k : ℕ} {d : First A N} (s : Layout d t J) (reg : Window N t J)
    (ha : 0 ∈ A) (hj : 10 ≤ J) (hk : 0 < k) (hu : FewClosed A k (K N)) (hcard : A.card ≤ K N*k) :
    ∃ (P Q : Finset G) (n : ℕ → ℕ),
      (P.card : ℝ) ≤ gauge N ^ 110 ∧ (Q.card : ℝ) ≤ 3*t*((K N : ℝ)/t)^2 ∧
      (∀ j ∈ Ico J (top N), n j ≤ (2^j)^(Radius.exponent 128)) ∧
      A ⊆ Q + Radius.volume 128 (top N) • (early d + signed P) +
        2 • signed s.X + ∑ j ∈ Ico J (top N), n j • shifts d t j := by
  classical
  let r : ℕ := 128
  let x := gauge N
  let D := density (K N) t
  have hx : 0 < x := lt_of_lt_of_le zero_lt_one reg.one
  have hxD : x^128 ≤ D := reg.k_lower.trans reg.k_le_d
  have hD : 2 ≤ D := by
    have hlarge : (2 : ℝ) ≤ x := (by norm_num : (2 : ℝ) ≤ 128).trans reg.large
    exact hlarge.trans ((le_self_pow₀ reg.one (by decide : 128 ≠ 0)).trans hxD)
  have htarget (j : ℕ) (hjn : j < top N) :
      ((Radius.targets s (j+1)).card : ℝ) ≤ 20*x^160 := by
    have hscale := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ)^j) (reg.scale hjn).2 3
    calc
      ((Radius.targets s (j+1)).card : ℝ)
          ≤ 10 * (D * ((2 : ℝ)^j)^3) := by
            exact Radius.counts s j
      _ ≤ 10 * ((2*x^130) * (x^10)^3) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul reg.d_upper hscale (by positivity) (by positivity)
      _ = 20*x^160 := by ring
  have hsize : ((Radius.base s).W.card : ℝ) ≤
      (∑ j ∈ range (top N), ((Radius.targets s (j+1)).card : ℝ)) + 1 := by
    have hn : (Radius.base s).W.card ≤ (∑ j ∈ range (top N), (Radius.targets s (j+1)).card) + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)
    exact_mod_cast hn
  have hW : ((Radius.base s).W.card : ℝ) ≤ x^164 := by
    have hsum : (∑ j ∈ range (top N), ((Radius.targets s (j+1)).card : ℝ)) ≤
        (top N : ℝ) * (20*x^160) := by
      calc
        _ ≤ ∑ _j ∈ range (top N), (20*x^160) :=
          sum_le_sum (fun j hj' => htarget j (mem_range.mp hj'))
        _ = _ := by simp [nsmul_eq_mul]
    have hx3 : (61 : ℝ) ≤ x^3 := (by norm_num : (61 : ℝ) ≤ 128^3).trans
      (pow_le_pow_left₀ (by norm_num) reg.large 3)
    have hxpow : (1 : ℝ) ≤ x^161 := one_le_pow₀ reg.one
    calc
      ((Radius.base s).W.card : ℝ) ≤ (top N : ℝ) * (20*x^160) + 1 :=
        hsize.trans (add_le_add hsum le_rfl)
      _ ≤ 3*x*(20*x^160) + 1 :=
        add_le_add (mul_le_mul_of_nonneg_right reg.levels (by positivity)) le_rfl
      _ = 60*x^161 + 1 := by ring
      _ ≤ 61*x^161 := by linarith only [hxpow]
      _ ≤ x^3*x^161 := mul_le_mul_of_nonneg_right hx3 (by positivity)
      _ = x^164 := by ring
  let u := ⌈x^82⌉₊
  have hub : x^82 ≤ (u:ℝ) := Nat.le_ceil _
  have hwn : (Radius.base s).W.card ≤ u^2 := by
    have hle := pow_le_pow_left₀ (pow_nonneg hx.le 82) hub 2
    rw [← pow_mul] at hle
    exact_mod_cast hW.trans hle
  have hup : 0 < u := Nat.ceil_pos.mpr (pow_pos hx _)
  obtain ⟨P,Q,hP,hQ,hA⟩ := Radius.packing_bound hk hcard hu hup hwn (Radius.first s ha)
  have hweight : Radius.weight (Radius.base s) (top N) ≤ D/4 := by
    have hgeom : (∑ i ∈ range (top N), 1/(2:ℝ)^i) ≤ 2 := by
      simp only [← one_div_pow]
      exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
        tsum_geometric_two
    calc
      _ ≤ ∑ i ∈ range (top N), D/8 * (1/(2:ℝ)^i) := by
        apply sum_le_sum
        intro i _
        rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
        have hp : (((2:ℝ)^i)^3)*(2:ℝ)^i ≤ 256^i := by
          rw [← pow_succ,← pow_mul,mul_comm i,pow_mul]
          exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
        calc
          _ ≤ 10*(D*((2:ℝ)^i)^3)*2^i :=
            mul_le_mul_of_nonneg_right (Radius.counts s i) (by positivity)
          _ = (10*D)*(((2:ℝ)^i)^3*2^i) := by ring
          _ ≤ (10*D)*256^i := mul_le_mul_of_nonneg_left hp (by linarith only [hD])
          _ ≤ D/8 * 256^(i+1) := by
            rw [pow_succ]
            have := mul_nonneg (show 0 ≤ D by linarith only [hD]) (show 0 ≤ (256:ℝ)^i by positivity)
            linarith
      _ = D/8 * (∑ i ∈ range (top N), 1/(2:ℝ)^i) := (mul_sum _ _ _).symm
      _ ≤ D/8 * 2 := mul_le_mul_of_nonneg_left hgeom (by linarith only [hD])
      _ = D/4 := by ring
  have hQ' : (Q.card:ℝ) ≤ 3*D := by
    simp only [Radius.excess,Radius.full,Nat.zero_sub,Nat.cast_zero,zero_div,add_zero] at hQ
    have hkD : (K N:ℝ) ≤ D := reg.k_le_d
    linarith only [hQ,hweight,hD,hkD]
  have hbudget : (P.card : ℝ) ≤ x^110 := by
    have hur : (u:ℝ) ≤ 2*x^82 := by
      have h1 : (1:ℝ) ≤ x^82 := one_le_pow₀ reg.one
      have h2 : (u:ℝ) < x^82+1 := Nat.ceil_lt_add_one (pow_nonneg hx.le _)
      linarith
    have hx27 : (49152:ℝ) ≤ x^27 := (by norm_num : (49152:ℝ) ≤ 128^27).trans
      (pow_le_pow_left₀ (by norm_num) reg.large 27)
    calc
      (P.card:ℝ) ≤ (top N:ℝ) * (128*(64*(u:ℝ))) := by exact_mod_cast hP
      _ ≤ (3*x) * (128*(64*(2*x^82))) := by
        exact mul_le_mul reg.levels (by gcongr) (by positivity) (by positivity)
      _ = 49152*x^83 := by ring
      _ ≤ x^27*x^83 := mul_le_mul_of_nonneg_right hx27 (by positivity)
      _ = x^110 := by ring
  have ht : (0 : ℝ) < t := by exact_mod_cast (show 0 < t from reg.tpos)
  have hqeq : 3*D = 3*(t : ℝ)*((K N : ℝ)/t)^2 := by
    dsimp [D, density]
    field_simp
  let lengths (j : ℕ) := Radius.price (Radius.power r) (top N) J j*2
  refine ⟨P, Q, lengths, hbudget, hQ'.trans_eq hqeq, ?_, ?_⟩
  · intro j hj'
    exact Radius.polynomial r (top N) J j (by have := (mem_Ico.mp hj').1; omega)
  · have hcover := hA.trans (add_subset_add (Subset.refl Q) (Radius.total_bound s P r reg.j_lt))
    simpa only [add_assoc] using hcover

end Green27.PairWeights.Color
