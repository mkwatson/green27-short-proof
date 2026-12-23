module

public import SpotProgram.Constant.Net

@[expose] public section

/-!
# Minimal covers with a cost for adding marks

A reduction removing at least 1/40 of the centers may enlarge the error
radius by a polynomial factor. Pay only for the centers actually removed. Such reductions have logarithmic depth.
N bounds the number of centers including zero. The whole set may have up to N² points.
-/
namespace Green27.Constant.Net
open Finset Real
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S P Q M X : Finset G}
  {r D n N : ℕ} {a x y : G}

def errors (P : Finset G) (r : ℕ) := r • P - r • P

lemma errors_eq (P : Finset G) (r : ℕ) : errors P r = r • (P-P) := by
  simp only [errors, sub_eq_add_neg, nsmul_add, neg_nsmul]

lemma errors_symm (P : Finset G) (r : ℕ) : -errors P r = errors P r := by
  simp only [errors, neg_sub]

lemma errors_zero (h : 0 ∈ P) (r : ℕ) : 0 ∈ errors P r := by
  have hzero : 0 ∈ r • P := zero_mem_nsmul h
  simpa [errors] using sub_mem_sub hzero hzero

def factor (n : ℕ) := sep n + 3

theorem factor_pos (n : ℕ) : 0 < factor n := Nat.zero_lt_succ _

theorem factor_log_upper (hN : 0 < N) (hn : n ≤ N^2) :
    log (factor n) ≤ 4 + 2*log N := by
  have hsq : 1 ≤ N^2 := one_le_pow₀ hN
  have hf : factor n ≤ 16 * N^2 := by unfold factor sep reach; omega
  have hh : log (factor n) ≤ log ((16 * N^2 : ℕ) : ℝ) :=
    log_le_log (by exact_mod_cast factor_pos n) (by exact_mod_cast hf)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have h16 : log 16 ≤ 4 := by
    calc
      log 16 ≤ log ((2 : ℝ)^4) := log_le_log (by norm_num) (by norm_num)
      _ = 4 * log 2 := by rw [log_pow]; norm_num
      _ ≤ 4 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast at hh
  rw [log_mul (by norm_num) (pow_ne_zero _ hNr.ne'), log_pow] at hh
  norm_num at hh
  linarith only [hh, h16]

lemma separate_sub (E : Finset G) (n : ℕ) (h : 0 ∈ P) :
    sep n • E ⊆ 2 • (reach n • E + (P-P)) := by
  have hz : (0:G) ∈ P-P := by simpa using sub_mem_sub h h
  rw [sep,add_nsmul,← two_nsmul]
  exact nsmul_subset_nsmul_left (subset_add_left _ hz)

theorem widen (hr : 1 ≤ r) (hp : P ⊆ Q) (hz : 0 ∈ P)
    (ha : a-x ∈ errors P r) (hx : x-y ∈ 2 • (reach n • errors P r + (Q-Q))) :
    a-y ∈ errors Q (r * factor n) := by
  rw [nsmul_add,two_nsmul (reach n • errors P r),← add_nsmul] at hx
  have h₁ : r*(1+sep n) + 2 ≤ r * factor n := by
    simp only [factor, Nat.mul_add, Nat.mul_one]
    omega
  have h₀ : (0:G) ∈ Q-Q := by simpa using sub_mem_sub (hp hz) (hp hz)
  obtain ⟨u,hu,v,hv,he⟩ := mem_add.mp hx
  have h := add_error (show a-x ∈ 1 • errors P r by simpa using ha) hu
  rw [errors_eq, ← mul_nsmul] at h
  rw [errors_eq]
  apply nsmul_subset_nsmul (Subset.refl _) h₀ h₁
  rw [add_nsmul]
  rw [← sub_add_sub_cancel a x y,← he,← add_assoc]
  exact add_mem_add (nsmul_subset_nsmul_left (sub_subset_sub hp hp) h) hv

structure Cover (A S : Finset G) (D N : ℕ) where
  P : Finset G
  r : ℕ
  r_pos : 1 ≤ r
  sub : S ⊆ A
  fits : (insert 0 S).card ≤ N
  zero : 0 ∈ P
  marked : P ⊆ A
  span : ∀ a ∈ A, ∃ x ∈ S, a-x ∈ errors P r
  depth : log r ≤ 40*log (factor A.card)*(log N - log S.card)
  budget : D*P.card + 4*S.card ≤ D + 4*N

def Cover.cost (p : Cover A S D N) (M : Finset G) :=
  reach A.card • errors p.P p.r + ((p.P ∪ M) - (p.P ∪ M))

lemma Cover.zero_cost (p : Cover A S D N) (M : Finset G) : 0 ∈ p.cost M := by
  have h : (0:G) ∈ p.P ∪ M := mem_union_left _ p.zero
  simpa [cost] using add_mem_add (zero_mem_nsmul (n:=reach A.card) (errors_zero p.zero p.r))
    (sub_mem_sub h h)

def Stable (p : Cover A S D N) : Prop :=
  ∀ M ⊆ A, ∀ X ⊆ S, D*M.card + 4*X.card ≤ 4*S.card → (∀ x ∈ S, ∃ y ∈ X, x-y ∈ 2 • p.cost M) →
      39*S.card < 40*X.card

private theorem shrink {v w : ℕ} (hw : 0 < w) (hc : 40*w ≤ 39*v) :
    1 ≤ 40*(log v-log w) := by
  have hv : 0 < (v:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw' : 0 < (w:ℝ) := Nat.cast_pos.mpr hw
  have hx := log_le_sub_one_of_pos (div_pos hw' hv)
  rw [log_div hw'.ne' hv.ne'] at hx
  have hh : (w:ℝ)/v ≤ 39/40 := by
    rw [div_le_div_iff₀ hv (by norm_num : (0:ℝ)<40),mul_comm _ (40:ℝ)]
    exact_mod_cast hc
  linarith

/-- An admissible starting cover, allowing a separate size parameter. -/
def Start (A : Finset G) (D N : ℕ) : Prop :=
  N ≤ A.card^2 ∧ A.card ≤ N^2 ∧ ∃ S, Nonempty (Cover A S D N)

theorem start_full (ha : 0 ∈ A) (D : ℕ) : Start A D A.card := by
  refine ⟨Nat.le_self_pow (by decide) _,Nat.le_self_pow (by decide) _,A,⟨⟨{0},1,le_rfl,Subset.refl _,
    by rw [insert_eq_of_mem ha],mem_singleton_self _,singleton_subset_iff.mpr ha,
    fun a h => ⟨a,h,by simpa using errors_zero (mem_singleton_self (0:G)) 1⟩,?_,?_⟩⟩⟩ <;> simp

theorem stable_cover (ha : 0 ∈ A) (init : Start A D N) :
    ∃ S, ∃ p : Cover A S D N, Stable p := by
  let F := A.powerset.filter (fun S => Nonempty (Cover A S D N))
  obtain ⟨U,⟨q⟩⟩ := init.2.2
  obtain ⟨S,hS,hmin⟩ := F.exists_min_image card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr q.sub,⟨q⟩⟩⟩
  obtain ⟨p⟩ := (mem_filter.mp hS).2
  refine ⟨S,p,?_⟩
  intro M hm X hx hcost h
  by_contra! hs
  have hx' : 0 < X.card := by
    obtain ⟨a,ha',_⟩ := p.span 0 ha
    obtain ⟨b,hb,_⟩ := h _ ha'
    exact card_pos.mpr ⟨b,hb⟩
  have hc : Nonempty (Cover A X D N) := by
    refine ⟨⟨p.P ∪ M,p.r * factor A.card,Nat.mul_pos p.r_pos (factor_pos _),hx.trans p.sub,
      (card_le_card (insert_subset_insert 0 hx)).trans p.fits,mem_union_left _ p.zero,
      union_subset p.marked hm,?_,?_,?_⟩⟩
    · intro a ha'
      obtain ⟨x,hx',he⟩ := p.span _ ha'
      obtain ⟨y,hy,hc⟩ := h _ hx'
      exact ⟨y,hy,widen p.r_pos subset_union_left p.zero he hc⟩
    · have hr := mul_le_mul_of_nonneg_left (shrink hx' hs) (log_natCast_nonneg (factor A.card))
      have hr0 : (p.r : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.r_pos).ne'
      have hf0 : (factor A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (factor_pos _)).ne'
      rw [Nat.cast_mul, log_mul hr0 hf0]
      nlinarith only [p.depth,hr]
    · have hu := Nat.mul_le_mul_left D (card_union_le p.P M)
      rw [Nat.mul_add] at hu
      have := p.budget
      omega
  have := hmin X (mem_filter.mpr ⟨mem_powerset.mpr (hx.trans p.sub),hc⟩)
  omega

end
end Green27.Constant.Net
