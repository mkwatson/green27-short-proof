import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Compactness.Compact

open Filter
open scoped Topology

namespace Green27.M4.Trail

/-- A growing reference sequence and an ultrafilter extending the tail filter. -/
structure Scale where
  m : ℕ → ℕ
  large : ∀ i, 2 ≤ m i
  grows : Tendsto m atTop atTop
  U : Ultrafilter ℕ
  free : (U : Filter ℕ) ≤ atTop

namespace Scale

/-- A positive sequence has exponent `d` when its normalized logarithm tends to `d`. -/
def Has (s : Scale) (f : ℕ → ℕ) (d : ℝ) : Prop :=
  (∀ᶠ i in (s.U : Filter ℕ), 0 < f i) ∧
    Tendsto (fun i => Real.log (f i) / Real.log (s.m i)) (s.U : Filter ℕ) (𝓝 d)

noncomputable def ofGrowth (m : ℕ → ℕ) (large : ∀ i, 2 ≤ m i)
    (grows : Tendsto m atTop atTop) : Scale where
  m := m
  large := large
  grows := grows
  U := Ultrafilter.of atTop
  free := Ultrafilter.of_le _

private lemma one_lt_base (s : Scale) (i : ℕ) : (1 : ℝ) < s.m i := by
  exact_mod_cast (show 1 < s.m i from (by decide : 1 < 2).trans_le (s.large i))

private lemma log_base_pos (s : Scale) (i : ℕ) : 0 < Real.log (s.m i) :=
  Real.log_pos (s.one_lt_base i)

theorem self (s : Scale) : s.Has s.m 1 := by
  refine ⟨Eventually.of_forall fun i => (by decide : 0 < 2).trans_le (s.large i), ?_⟩
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  exact (div_self (s.log_base_pos i).ne').symm

theorem const (s : Scale) {c : ℕ} (hc : 0 < c) : s.Has (fun _ => c) 0 := by
  refine ⟨Eventually.of_forall fun _ => hc, ?_⟩
  have hbase : Tendsto (fun i => Real.log (s.m i)) (s.U : Filter ℕ) atTop :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp s.grows)).mono_left s.free
  simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
    (tendsto_inv_atTop_zero.comp hbase).const_mul (Real.log (c : ℝ))

namespace Has

variable {s : Scale} {f g : ℕ → ℕ} {d e : ℝ}

theorem mul (hf : s.Has f d) (hg : s.Has g e) : s.Has (fun i => f i * g i) (d + e) := by
  refine ⟨?_, (hf.2.add hg.2).congr' ?_⟩
  · filter_upwards [hf.1, hg.1] with i hfi hgi
    exact Nat.mul_pos hfi hgi
  · filter_upwards [hf.1, hg.1] with i hfi hgi
    change Real.log (f i) / Real.log (s.m i) + Real.log (g i) / Real.log (s.m i) =
      Real.log ((f i * g i : ℕ) : ℝ) / Real.log (s.m i)
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hfi.ne') (by exact_mod_cast hgi.ne'), add_div]

theorem pow (hf : s.Has f d) (n : ℕ) : s.Has (fun i => f i ^ n) ((n : ℝ) * d) := by
  induction n with
  | zero => simpa using s.const (c := 1) (by decide)
  | succ n ih => simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using ih.mul hf

theorem mono (hf : s.Has f d) (hg : s.Has g e) (hle : ∀ᶠ i in (s.U : Filter ℕ), f i ≤ g i) :
    d ≤ e := by
  apply le_of_tendsto_of_tendsto hf.2 hg.2
  filter_upwards [hf.1, hle] with i hfi hi
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (Nat.cast_pos.mpr hfi) (Nat.cast_le.mpr hi)) (s.log_base_pos i).le

theorem lower (hf : s.Has f d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (s.U : Filter ℕ), (s.m i : ℝ) ^ (d - ε) ≤ (f i : ℝ) := by
  filter_upwards [hf.1, hf.2.eventually (lt_mem_nhds (sub_lt_self d hε))] with i hi hlog
  have hb : (0 : ℝ) < s.m i := zero_lt_one.trans (s.one_lt_base i)
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hb _) (Nat.cast_pos.mpr hi)).mp
  rw [Real.log_rpow hb]
  exact (le_div_iff₀ (s.log_base_pos i)).mp hlog.le

theorem upper (hf : s.Has f d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (s.U : Filter ℕ), (f i : ℝ) ≤ (s.m i : ℝ) ^ (d + ε) := by
  filter_upwards [hf.1, hf.2.eventually (gt_mem_nhds (lt_add_of_pos_right d hε))] with i hi hlog
  have hb : (0 : ℝ) < s.m i := zero_lt_one.trans (s.one_lt_base i)
  apply (Real.log_le_log_iff (Nat.cast_pos.mpr hi) (Real.rpow_pos_of_pos hb _)).mp
  rw [Real.log_rpow hb]
  exact (div_le_iff₀ (s.log_base_pos i)).mp hlog.le

end Has

/-- Polynomially bounded positive sequences have a normalized exponent along the ultrafilter. -/
theorem exists_has (s : Scale) {f : ℕ → ℕ} {C : ℕ}
    (hpos : ∀ᶠ i in (s.U : Filter ℕ), 0 < f i)
    (hbound : ∀ᶠ i in (s.U : Filter ℕ), f i ≤ (s.m i) ^ C) : ∃ d, s.Has f d := by
  let rate (i : ℕ) := Real.log (f i) / Real.log (s.m i)
  have hrange : ∀ᶠ i in (s.U : Filter ℕ), rate i ∈ Set.Icc (0 : ℝ) (C : ℝ) := by
    filter_upwards [hpos, hbound] with i hi hbi
    refine ⟨div_nonneg (Real.log_natCast_nonneg _) (s.log_base_pos i).le, ?_⟩
    change Real.log (f i) / Real.log (s.m i) ≤ (C : ℝ)
    rw [div_le_iff₀ (s.log_base_pos i), ← Real.log_pow]
    exact Real.log_le_log (Nat.cast_pos.mpr hi) (by exact_mod_cast hbi)
  let image := Ultrafilter.map rate s.U
  have himage : (image : Filter ℝ) ≤ Filter.principal (Set.Icc (0 : ℝ) (C : ℝ)) := by
    rw [show (image : Filter ℝ) = Filter.map rate (s.U : Filter ℕ) from Ultrafilter.coe_map _ _,
      Filter.le_principal_iff]
    exact hrange
  obtain ⟨d, _, hd⟩ := isCompact_Icc.ultrafilter_le_nhds image himage
  refine ⟨d, hpos, ?_⟩
  change Filter.map rate (s.U : Filter ℕ) ≤ 𝓝 d
  simpa only [image, Ultrafilter.coe_map] using hd

end Scale

end Green27.M4.Trail
