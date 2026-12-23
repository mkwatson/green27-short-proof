import Staircase.TrailMultiplicity
import Staircase.TrailScale
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open Finset Filter

namespace Green27.M4.Trail

section Finite

variable {W V A B : Type*} [DecidableEq A] [DecidableEq B]

def joinSet (S : Finset W) (T : Finset V) (f : W → A) (g : V → A) : Finset (W × V) :=
  (S ×ˢ T).filter fun p => f p.1 = g p.2

private def fibre (S : Finset W) (f : W → A) (a : A) : Finset W :=
  S.filter fun w => f w = a

/-- The two partners of a row independently match its first and second labels. -/
def triples (S : Finset W) (f : W → A) (g : W → B) : Finset (W × W × W) :=
  (S.sigma fun w => fibre S f (f w) ×ˢ fibre S g (g w)).map
    (Equiv.sigmaEquivProd W (W × W)).toEmbedding

@[simp] theorem mem_triples {S : Finset W} {f : W → A} {g : W → B} {w u v : W} :
    (w, u, v) ∈ triples S f g ↔ w ∈ S ∧ u ∈ S ∧ v ∈ S ∧ f w = f u ∧ g w = g v := by
  simp [triples, mem_map_equiv, fibre, and_assoc, and_left_comm, and_comm, eq_comm]

private theorem card_triples (S : Finset W) (f : W → A) (g : W → B) :
    (triples S f g).card = ∑ w ∈ S, (fibre S f (f w)).card * (fibre S g (g w)).card := by
  simp only [triples, card_map, card_sigma, card_product]

theorem triples_card_upper (S : Finset W) (f : W → A) (g : W → B) :
    (triples S f g).card ≤ S.card * (multiplicity S f * multiplicity S g) := by
  rw [card_triples]
  calc
    _ ≤ ∑ _w ∈ S, multiplicity S f * multiplicity S g := by
      apply sum_le_sum
      intro w hw
      exact Nat.mul_le_mul (le_sup (f := fun w => (fibre S f (f w)).card) hw)
        (le_sup (f := fun w => (fibre S g (g w)).card) hw)
    _ = _ := by simp [nsmul_eq_mul]

private def smallRows (S : Finset W) (f : W → A) : Finset W :=
  S.filter fun w => 4 * (S.image f).card * (fibre S f (f w)).card < S.card

private theorem smallRows_card (S : Finset W) (f : W → A) :
    4 * (smallRows S f).card ≤ S.card := by
  by_cases hs : S.Nonempty
  · let K := (S.image f).card
    let bad := smallRows S f
    have hb : bad ⊆ S := filter_subset _ _
    have hK : 0 < K := card_pos.mpr (hs.image f)
    have hsum : bad.card = ∑ a ∈ S.image f, (fibre bad f a).card :=
      card_eq_sum_card_fiberwise (f := f) fun w hw => mem_image_of_mem _ (hb hw)
    have hsmall (a : A) : 4 * K * (fibre bad f a).card ≤ S.card := by
      by_cases h : (fibre bad f a).Nonempty
      · obtain ⟨w, hw⟩ := h
        obtain ⟨hwbad, he⟩ := mem_filter.mp hw
        have hl : 4 * K * (fibre S f (f w)).card < S.card := (mem_filter.mp hwbad).2
        rw [he] at hl
        exact (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ hb))).trans hl.le
      · rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero]
        exact Nat.zero_le _
    have hmul : K * (4 * bad.card) ≤ K * S.card := by
      calc
        _ = (4 * K) * bad.card := by ring
        _ = ∑ a ∈ S.image f, (4 * K) * (fibre bad f a).card := by rw [← mul_sum, ← hsum]
        _ ≤ ∑ _a ∈ S.image f, S.card := sum_le_sum fun a _ => hsmall a
        _ = _ := by simp [K, nsmul_eq_mul]
    exact Nat.le_of_mul_le_mul_left hmul hK
  · simp [smallRows, not_nonempty_iff_eq_empty.mp hs]

theorem triples_card_lower (S : Finset W) (f : W → A) (g : W → B) :
    S.card ^ 3 ≤ 32 * (triples S f g).card * (S.image f).card * (S.image g).card := by
  classical
  let bf := smallRows S f
  let bg := smallRows S g
  let good := S.filter fun w => w ∉ bf ∧ w ∉ bg
  have hgood : good ⊆ S := filter_subset _ _
  have hcover : S ⊆ good ∪ (bf ∪ bg) := by
    intro w hw
    by_cases hf : w ∈ bf
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl hf)))
    by_cases hg : w ∈ bg
    · exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inr hg)))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hw, hf, hg⟩))
  have hcount : S.card ≤ good.card + bf.card + bg.card := by
    calc
      _ ≤ (good ∪ (bf ∪ bg)).card := card_le_card hcover
      _ ≤ good.card + (bf ∪ bg).card := card_union_le _ _
      _ ≤ _ := by rw [Nat.add_assoc]; exact Nat.add_le_add_left (card_union_le _ _) _
  have hhalf : S.card ≤ 2 * good.card := by
    have hf : 4 * bf.card ≤ S.card := smallRows_card S f
    have hg : 4 * bg.card ≤ S.card := smallRows_card S g
    omega
  let C := 16 * (S.image f).card * (S.image g).card
  have hpoint (w : W) (hw : w ∈ good) :
      S.card ^ 2 ≤ C * ((fibre S f (f w)).card * (fibre S g (g w)).card) := by
    obtain ⟨hwS, hnf, hng⟩ := mem_filter.mp hw
    have hf : S.card ≤ 4 * (S.image f).card * (fibre S f (f w)).card :=
      le_of_not_gt fun h => hnf (mem_filter.mpr ⟨hwS, h⟩)
    have hg : S.card ≤ 4 * (S.image g).card * (fibre S g (g w)).card :=
      le_of_not_gt fun h => hng (mem_filter.mpr ⟨hwS, h⟩)
    rw [sq]
    exact (Nat.mul_le_mul hf hg).trans_eq (by dsimp only [C]; ring)
  have hsum : good.card * S.card ^ 2 ≤ C * (triples S f g).card := by
    calc
      _ = ∑ _w ∈ good, S.card ^ 2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ w ∈ good, C * ((fibre S f (f w)).card * (fibre S g (g w)).card) :=
        sum_le_sum hpoint
      _ ≤ ∑ w ∈ S, C * ((fibre S f (f w)).card * (fibre S g (g w)).card) :=
        sum_le_sum_of_subset_of_nonneg hgood fun _ _ _ => Nat.zero_le _
      _ = _ := by rw [← mul_sum, ← card_triples]
  calc
    S.card ^ 3 = S.card * (S.card ^ 2) := by ring
    _ ≤ (2 * good.card) * (S.card ^ 2) := Nat.mul_le_mul_right _ hhalf
    _ = 2 * (good.card * S.card ^ 2) := by ring
    _ ≤ 2 * (C * (triples S f g).card) := Nat.mul_le_mul_left _ hsum
    _ = _ := by dsimp only [C]; ring

private theorem triples_card_le_cube (S : Finset W) (f : W → A) (g : W → B) :
    (triples S f g).card ≤ S.card ^ 3 := by
  calc
    _ ≤ S.card * (multiplicity S f * multiplicity S g) := triples_card_upper S f g
    _ ≤ S.card * (S.card * S.card) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul (multiplicity_le_card S f) (multiplicity_le_card S g))
    _ = _ := by ring

end Finite

/-- The triple join has the exponent predicted by the two maximal fibre bounds. -/
theorem triples_has (s : Scale) {W A B : ℕ → Type}
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (S : ∀ i, Finset (W i)) (f : ∀ i, W i → A i) (g : ∀ i, W i → B i)
    {d a b : ℝ} (hS : s.Has (fun i => (S i).card) d)
    (hf : s.Has (fun i => ((S i).image (f i)).card) a)
    (hg : s.Has (fun i => ((S i).image (g i)).card) b)
    (hmf : s.Has (fun i => multiplicity (S i) (f i)) (d - a))
    (hmg : s.Has (fun i => multiplicity (S i) (g i)) (d - b)) :
    s.Has (fun i => (triples (S i) (f i) (g i)).card) (3 * d - a - b) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (d + 1)
  have hpositive : ∀ᶠ i in (s.U : Filter ℕ), 0 < (triples (S i) (f i) (g i)).card := by
    filter_upwards [hS.1] with i hi
    obtain ⟨w, hw⟩ := card_pos.mp hi
    exact card_pos.mpr ⟨(w, w, w), mem_triples.mpr ⟨hw, hw, hw, rfl, rfl⟩⟩
  have hbound : ∀ᶠ i in (s.U : Filter ℕ), (triples (S i) (f i) (g i)).card ≤ (s.m i) ^ (N * 3) := by
    filter_upwards [hS.upper (by norm_num : (0 : ℝ) < 1)] with i hi
    have hbase : (1 : ℝ) ≤ s.m i := by
      exact_mod_cast (show 1 ≤ s.m i from (by decide : 1 ≤ 2).trans (s.large i))
    have hpow : (S i).card ≤ (s.m i) ^ N := by
      have h := hi.trans (Real.rpow_le_rpow_of_exponent_le hbase hN.le)
      rw [Real.rpow_natCast] at h
      exact_mod_cast h
    rw [pow_mul]
    exact (triples_card_le_cube (S i) (f i) (g i)).trans (Nat.pow_le_pow_left hpow 3)
  obtain ⟨c, hc⟩ := s.exists_has hpositive hbound
  have hlo := (hS.pow 3).mono (((s.const (c := 32) (by decide)).mul hc).mul hf |>.mul hg)
    (Eventually.of_forall fun i => triples_card_lower (S i) (f i) (g i))
  have hhi := hc.mono (hS.mul (hmf.mul hmg))
    (Eventually.of_forall fun i => triples_card_upper (S i) (f i) (g i))
  have he : c = 3 * d - a - b := by
    norm_num at hlo
    linarith
  simpa only [he] using hc

end Green27.M4.Trail
