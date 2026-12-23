module

public import SpotProgram.PairWeights.RadiusDescend
public import SpotProgram.PairWeights.ShiftNet

@[expose] public section

/-! The cover-number thresholds give nested alphabets, so one shift
alphabet suffices at each level. Only level zero uses residual rows. -/
namespace Green27.PairWeights.Radius
open Finset Tableaux Atlas
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} {N J t : ℕ} {d : First A N}

def targets (s : Layout d t J) : ℕ → Finset G
  | 0 => {0}
  | i+1 => if i ∈ Ico J (top N) then s.names i else ∅

lemma counts (s : Layout d t J) (i : ℕ) :
    ((targets s (i+1)).card:ℝ) ≤ 10*(density (K N) t * ((2:ℝ)^i)^3) := by
  rw [targets]
  split
  · exact s.count _ (by assumption)
  · simp [density]
    positivity

def index (J i : ℕ) := max J (i-1)

def radius (s : Layout d t J) (i : ℕ) :=
  early d + (if i = 0 then signed s.X else 0) + 2 • shifts d t (index J i)

def base (s : Layout d t J) : Base G where
  W := insert 0 ((range (top N)).biUnion fun k => targets s (k+1))
  F := targets s
  Z := radius s
  names := by
    rintro (_|k) x hx
    · exact mem_insert.mpr (.inl (mem_singleton.mp hx))
    · have ht : k < top N := by
        rw [targets] at hx
        split at hx
        · exact (mem_Ico.mp (by assumption : k ∈ Ico J (top N))).2
        · simp at hx
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨k,mem_range.mpr ht,hx⟩)
  bottom := rfl
  pad i := by
    have hz : 0 ∈ (if i = 0 then signed s.X else 0) := by
      split
      · exact Color.signed_zero _
      · simp
    have hf : 0 ∈ shifts d t (index J i) := Color.signed_zero _
    simpa only [radius,zero_add] using add_mem_add
      (add_mem_add (early_zero d) hz) (zero_mem_nsmul (n:=2) hf)
  sym i := by
    simp only [radius,neg_add,early_neg,← neg_nsmul,shifts,Color.symm]
    split <;> simp [Color.symm]
  anti := by
    intro i j hij
    have hl : index J i ≤ index J j := max_le_max_left _ (Nat.sub_le_sub_right hij 1)
    apply add_subset_add _ (nsmul_subset_nsmul_left (shifts_anti d t hl))
    apply add_subset_add (Subset.refl _)
    split_ifs <;> first | exact Subset.refl _ | omega | exact singleton_subset_iff.mpr (Color.signed_zero _)

lemma names_inside (s : Layout d t J) (ha : 0 ∈ A) : (base s).W ⊆ A := by
  refine insert_subset ha (biUnion_subset.mpr fun i _ => ?_)
  rw [targets]
  split
  · exact s.inside _
  exact empty_subset _

lemma full (s : Layout d t J) : packing (base s) (top N) 0 = 0 := by
  let b := base s
  obtain ⟨T,hp,ht⟩ := largest b (top N) 0
  have hz (x : G) (hx : x ∈ T) : ∃ i ≤ top N, x ∈ b.F i := by
    rcases mem_insert.mp (hp.sub hx) with rfl|hh
    · exact ⟨0,Nat.zero_le _,by rw [b.bottom]; simp⟩
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hh
    exact ⟨i+1,mem_range.mp hi,hx'⟩
  rw [show base s = b from rfl,← ht]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨i,hi,hx'⟩ := hz _ hx
  apply hp.out _ hx
  exact ⟨i,hi,x,hx',by simpa using (zero_mem_nsmul (n:=2) (b.pad i))⟩

lemma first (s : Layout d t J) (ha : 0 ∈ A) : Layer (base s) A (top N) 0 := by
  refine ⟨by simp,by simp,names_inside s ha,fun y hy => Or.inr ?_⟩
  let x := (d.p.f y).val
  have he : y-x ∈ early d := by
    apply nsmul_subset_nsmul (Subset.refl _) (Net.errors_zero d.p.zero d.p.r)
      (show 1 ≤ (8:ℕ) by decide)
    simpa [x] using d.p.offset y hy
  rcases s.forms _ (d.full y hy) with hx|⟨k,hk,z,hz,hx⟩
  · refine ⟨0,Nat.zero_le _,0,mem_singleton_self _,?_⟩
    change y-0 ∈ radius s 0
    rw [sub_zero,radius,ite_eq_left rfl]
    apply subset_add_left _ (zero_mem_nsmul (Color.signed_zero _))
    rw [← sub_add_cancel y x]
    exact add_mem_add he (Color.mem_signed hx)
  · refine ⟨k+1,(mem_Ico.mp hk).2,z,show z ∈ targets s (k+1) by simp [targets,hk,hz],?_⟩
    change y-z ∈ radius s (k+1)
    rw [radius, ite_eq_right (Nat.succ_ne_zero _), add_zero, index, Nat.add_sub_cancel,
        max_eq_right (mem_Ico.mp hk).1, ← sub_add_sub_cancel y x z]
    exact add_mem_add he hx

end
end Green27.PairWeights.Radius
