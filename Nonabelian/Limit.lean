import Nonabelian.Quota
import Mathlib.Topology.Sets.VietorisTopology
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Sequences

/-! A compact limit space that remembers exceptional configurations.
The experiment coordinates and the further tests can be chosen freely.
The cardinality cost is a single coordinate shared by all tests. -/

open TopologicalSpace Set
open scoped Classical ENNReal
namespace Green27.Product.Limits
noncomputable section

/-- One exceptional point can destroy the quota of a large subgroup. -/
theorem one_point {G : Type} [Group G] (H : Subgroup G) (A : Finset G)
    (members : ∀ a, a ∈ A ↔ a ∈ H) (big : 2 < A.card) {e : G} (out : e*e ∉ H) :
    NUS A ∧ ¬NUS (insert e A) := by
  constructor
  · intro x hx y hy
    have gap : ∃ u ∈ A, u ≠ x ∧ u ≠ y := by
      by_contra! h
      have small : A ⊆ ({x,y} : Finset G) := by
        intro u hu
        by_cases eq : u = x
        · simp [eq]
        simp [h u hu eq]
      exact big.not_ge ((Finset.card_le_card small).trans (by
        simpa using Finset.card_insert_le x ({y} : Finset G)))
    obtain ⟨u,hu,nx,ny⟩ := gap
    have hv := H.mul_mem (H.inv_mem ((members _).mp hu))
      (H.mul_mem ((members _).mp hx) ((members _).mp hy))
    refine ⟨u,hu,_,(members _).mpr hv,(mul_inv_cancel_left _ _).symm,?_⟩
    rintro (⟨eq,_⟩|⟨_,eq⟩)
    · exact nx eq.symm
    exact ny eq.symm
  intro bad
  obtain ⟨u,hu,v,hv,eq,d⟩ := bad e (Finset.mem_insert_self ..) e (Finset.mem_insert_self ..)
  rcases Finset.mem_insert.mp hu with rfl|hu
  · exact d (.inl ⟨rfl,mul_left_cancel eq⟩)
  rcases Finset.mem_insert.mp hv with rfl|hv
  · exact d (.inl ⟨mul_right_cancel eq,rfl⟩)
  exact out (eq.symm ▸ H.mul_mem ((members _).mp hu) ((members _).mp hv))

abbrev Index := (ℕ × ℕ) ⊕ ℕ
abbrev Point := (Index → Bool) × (ℕ → unitInterval) × ℝ≥0∞
abbrev Spectrum := NonemptyCompacts Point

theorem compact_space : CompactSpace Spectrum := inferInstance

def penalty (b : Bool) : ℝ≥0∞ := if b then 0 else ⊤
def cost (i : Index) (p : Point) := max (penalty (p.1 i)) p.2.2

theorem continuous_cost (i : Index) : Continuous (cost i) := by
  have h : Continuous penalty := continuous_of_discreteTopology
  exact (h.comp ((continuous_apply i).comp continuous_fst)).max
    (continuous_snd.comp continuous_snd)

/-- A missing witness has value infinity. -/
def read (i : Index) (K : Spectrum) := sInf (cost i '' (K : Set Point))

lemma attains (i : Index) (K : Spectrum) :
    ∃ p ∈ K, read i K = cost i p ∧ ∀ q ∈ K, cost i p ≤ cost i q :=
  K.isCompact.exists_sInf_image_eq_and_le K.nonempty (continuous_cost i).continuousOn

/-- Continuous on the entire Vietoris space, including at missing tests. -/
theorem continuous_read (i : Index) : Continuous (read i) := by
  rw [OrderTopology.continuous_iff]
  intro a
  constructor
  · have e : read i ⁻¹' Ioi a =
        {K : Spectrum | (K : Set Point) ⊆ cost i ⁻¹' Ioi a} := by
      ext K
      obtain ⟨p,hp,eq,lo⟩ := attains i K
      change a < read i K ↔ ∀ ⦃x⦄, x ∈ K → a < cost i x
      rw [eq]
      exact ⟨fun h x hx => h.trans_le (lo x hx),fun h => h hp⟩
    rw [e]
    exact NonemptyCompacts.isOpen_subsets_of_isOpen (isOpen_Ioi.preimage (continuous_cost i))
  have e : read i ⁻¹' Iio a =
      {K : Spectrum | ((K : Set Point) ∩ (cost i ⁻¹' Iio a)).Nonempty} := by
    ext K
    obtain ⟨p,hp,eq,lo⟩ := attains i K
    change read i K < a ↔ ∃ x ∈ K, cost i x < a
    rw [eq]
    exact ⟨fun h => ⟨p,hp,h⟩,fun ⟨x,hx,h⟩ => (lo x hx).trans_lt h⟩
  rw [e]
  exact NonemptyCompacts.isOpen_inter_nonempty_of_isOpen (isOpen_Iio.preimage (continuous_cost i))

open Filter Topology in
/-- One subsequence works for all the tests, in particular for all arities and quotas. -/
theorem simultaneous_limit (S : ℕ → Spectrum) :
    ∃ (K : Spectrum) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (S ∘ φ) atTop (𝓝 K) ∧
      ∀ i : Index, Tendsto (fun n => read i (S (φ n))) atTop (𝓝 (read i K)) := by
  obtain ⟨K,φ,hφ,lim⟩ := CompactSpace.tendsto_subseq S
  exact ⟨K,φ,hφ,lim,fun i => ((continuous_read i).tendsto K).comp lim⟩

variable {G : Type} [Group G] [Finite G]

def scale (G : Type) [Group G] [Finite G] (A : Finset G) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.log A.card / Real.log (Real.log (Nat.card G).minFac))

variable (test : ℕ → Finset G → Prop) (sample : Finset G → ℕ → unitInterval)

def mark (A : Finset G) : Point :=
  ⟨Sum.elim (fun hk => decide (Quota A hk.1 hk.2)) (fun j => decide (test j A)),
    sample A, scale G A⟩

def spectrum : Spectrum where
  carrier := mark test sample '' {A | A.Nonempty}
  isCompact' := ((Set.toFinite _).image _).isCompact
  nonempty' := ⟨_,{1},Finset.singleton_nonempty _,rfl⟩

/-- On a finite group this is exactly the infimum of the normalized
logarithmic sizes of the nonempty witnesses. Use P ≥ 3 for this scale. -/
theorem quota_read (h k : ℕ) :
    read (.inl (h,k)) (spectrum test sample) =
      sInf (scale G '' {A | A.Nonempty ∧ Quota A h k}) := by
  let i : Index := .inl (h,k)
  have eval (A : Finset G) :
      cost i (mark test sample A) = if Quota A h k then scale G A else ⊤ := by
    by_cases q : Quota A h k <;> simp [cost,mark,i,penalty,q]
  apply le_antisymm
  · apply le_sInf
    rintro _ ⟨A,⟨ne,q⟩,rfl⟩
    exact sInf_le ⟨mark test sample A,⟨A,ne,rfl⟩,(eval A).trans (ite_eq_left q)⟩
  apply le_sInf
  rintro _ ⟨_,⟨A,ne,rfl⟩,rfl⟩
  rw [eval A]
  split
  · exact sInf_le ⟨A,⟨ne,by assumption⟩,rfl⟩
  exact le_top

end
end Green27.Product.Limits
