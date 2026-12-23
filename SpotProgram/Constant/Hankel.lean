module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Push

/-!
# Hankel minors for non-unique rectangular sums

No indicator assumption on the coefficients is needed. The result is a
minimum-rank bound for a linear space of truncated translation matrices.
-/

@[expose] public section
open Finset
open scoped Pointwise
namespace Green27.Constant.Hankel

variable {G F : Type*} [AddCommGroup G] [DecidableEq G] [Field F]
  {U V : Finset G} {m n : ℕ} {f : G → F} {a b u : G}

def Closed (U V : Finset G) : Prop :=
  ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ U, ∃ d ∈ V, a + b = c + d ∧ a ≠ c

def Minimal (U V : Finset G) : Prop :=
  Closed U V ∧ ∀ X ⊂ U, X.Nonempty → ∀ Y ⊆ V, Y.Nonempty → ¬ Closed X Y

def Live (U V : Finset G) (m n : ℕ) (f : G → F) : Prop :=
  ∃ x ∈ m • U, ∃ y ∈ n • V, f (x+y) ≠ 0

def Minor (U V : Finset G) (m n : ℕ) (f : G → F) (q : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Fintype.card I = q ∧
    ∃ (x y : I → G), (∀ i, x i ∈ m • U) ∧ (∀ i, y i ∈ n • V) ∧
      (Matrix.of fun i j => f (x i + y j)).det ≠ 0

private lemma single (h : Live U V m n f) : Minor U V m n f 1 := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  refine ⟨Fin 1,inferInstance,inferInstance,Fintype.card_fin _,fun _ => x,fun _ => y,
    fun _ => hx, fun _ => hy, ?_⟩
  rw [Matrix.det_fin_one]
  exact hxy

private lemma extend {x : G} (hx : x ∈ m • U) (ha : a ∈ U) : x+a ∈ (m+1) • U := by
  rw [succ_nsmul]
  exact add_mem_add hx ha

/-- The zero off-diagonal block lets us multiply two nonzero minors. -/
private lemma join {r s : ℕ} (ha : a ∈ U) (hb : b ∈ V)
    (hz : ∀ x ∈ m • U, ∀ y ∈ n • V, f (a+b+(x+y)) = 0)
    (h₁ : Minor U V m (n+1) (fun z => f (a+z)) r)
    (h₂ : Minor U V (m+1) n (fun z => f (b+z)) s) :
    Minor U V (m+1) (n+1) f (r+s) := by
  obtain ⟨I,fi,di,hi,x,y,hx,hy,hxy⟩ := h₁
  obtain ⟨J,fj,dj,hj,v,w,hv,hw,hvw⟩ := h₂
  let X : I ⊕ J → G := Sum.elim (fun i => x i + a) v
  let Y : I ⊕ J → G := Sum.elim y (fun j => w j + b)
  refine ⟨I ⊕ J,inferInstance,inferInstance,by rw [Fintype.card_sum,hi,hj],X,Y,?_,?_,?_⟩
  · rintro (i|j)
    · exact extend (hx i) ha
    · exact hv j
  · rintro (i|j)
    · exact hy i
    · exact extend (hw j) hb
  · have eq : (Matrix.of fun i j => f (X i + Y j)) =
        Matrix.fromBlocks (Matrix.of fun i j => f (a+(x i+y j))) 0
          (Matrix.of fun i j => f (v i+y j)) (Matrix.of fun i j => f (b+(v i+w j))) := by
      ext i j
      rcases i with i|i <;> rcases j with j|j <;>
        simp only [Matrix.of_apply, X, Y, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
      · congr 1; abel
      · rw [show x i + a + (w j + b) = a+b+(x i+w j) by abel]
        exact hz _ (hx i) _ (hw j)
      · congr 1; abel
    rw [eq, Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hxy hvw

/-- No rank cancellation is possible, even for arbitrary coefficients in
the field and overlapping representations of many different totals. -/
theorem large_minor (h : Minimal U V) (hu : u ∈ U)
    (hf : Live U V m n f)
    (hzero : ∀ l, m = l+1 → ∀ x ∈ l • U, ∀ y ∈ n • V, f (u+(x+y)) = 0) :
    Minor U V m n f ((m+n).choose m) := by
  classical
  induction m generalizing n f with
  | zero => simpa using single hf
  | succ m ih =>
    induction n generalizing f with
    | zero => simpa using single hf
    | succ n ih' =>
      let X := U.filter fun a => Live U V m (n+1) (fun z => f (a+z))
      let Y := V.filter fun b => Live U V (m+1) n (fun z => f (b+z))
      obtain ⟨x,hx,y,hy,hxy⟩ := hf
      rw [succ_nsmul] at hx hy
      obtain ⟨i,hi,c,hc,rfl⟩ := mem_add.mp hx
      obtain ⟨j,hj,d,hd,rfl⟩ := mem_add.mp hy
      have hX : X.Nonempty :=
        ⟨c,mem_filter.mpr ⟨hc,i,hi,j+d,extend hj hd,by
          change f (c+(i+(j+d))) ≠ 0
          rwa [show c+(i+(j+d)) = i+c+(j+d) by abel]⟩⟩
      have hY : Y.Nonempty :=
        ⟨d,mem_filter.mpr ⟨hd,i+c,extend hi hc,j,hj,by
          change f (d+(i+c+j)) ≠ 0
          rwa [show d+(i+c+j) = i+c+(j+d) by abel]⟩⟩
      have hproper : X ⊂ U := by
        refine ⟨filter_subset _ _,fun hs => ?_⟩
        obtain ⟨v,hv,w,hw,hvw⟩ := (mem_filter.mp (hs hu)).2
        exact hvw (hzero m rfl v hv w hw)
      have hbad := h.2 X hproper hX Y (filter_subset _ _) hY
      unfold Closed at hbad
      obtain ⟨a,ha⟩ := not_forall.mp hbad
      obtain ⟨ha,hh⟩ := not_imp.mp ha
      obtain ⟨b,hb⟩ := not_forall.mp hh
      obtain ⟨hb,fail⟩ := not_imp.mp hb
      obtain ⟨haU,ha'⟩ := mem_filter.mp ha
      obtain ⟨hbV,hb'⟩ := mem_filter.mp hb
      have hz : ∀ v ∈ m • U, ∀ w ∈ n • V, f (a+b+(v+w)) = 0 := by
        intro v hv w hw
        by_contra ne
        obtain ⟨r,hr,s,hs,e,ne'⟩ := h.1 a haU b hbV
        rw [e] at ne
        apply fail
        refine ⟨r,mem_filter.mpr ⟨hr,v,hv,w+s,extend hw hs,?_⟩,
          s,mem_filter.mpr ⟨hs,v+r,extend hv hr,w,hw,?_⟩,e,ne'⟩
        · change f (r+(v+(w+s))) ≠ 0
          rwa [show r+(v+(w+s)) = r+s+(v+w) by abel]
        · change f (s+(v+r+w)) ≠ 0
          rwa [show s+(v+r+w) = r+s+(v+w) by abel]
      have hl := ih ha' (by
        rintro l rfl v hv w hw
        rw [show a+(u+(v+w)) = u+(v+a+w) by abel]
        exact hzero _ rfl _ (extend hv haU) _ hw)
      have hr := ih' hb' (by
        intro l he v hv w hw
        rw [show b+(u+(v+w)) = u+(v+(w+b)) by abel]
        exact hzero _ he _ hv _ (extend hw hbV))
      rw [show m+1+(n+1) = (m+n+1)+1 by omega, Nat.choose_succ_succ]
      rw [show m+(n+1) = m+n+1 by omega] at hl
      rw [show m+1+n = m+n+1 by omega] at hr
      exact join haU hbV hz hl hr

/-- The rectangular Hankel matrix of a nonzero functional killing the
specified predecessor has rank at least the corresponding binomial. -/
theorem rank_lower (h : Minimal U V) (hu : u ∈ U)
    (hf : Live U V m n f)
    (hzero : ∀ l, m = l+1 → ∀ x ∈ l • U, ∀ y ∈ n • V, f (u+(x+y)) = 0) :
    (m+n).choose m ≤ (Matrix.of fun (i : ↥(m • U)) (j : ↥(n • V)) =>
      f (i.val + j.val)).rank := by
  obtain ⟨I,fi,di,hi,x,y,hx,hy,hxy⟩ := large_minor h hu hf hzero
  let M := Matrix.of fun (i : ↥(m • U)) (j : ↥(n • V)) => f (i.val + j.val)
  let r : I → ↥(m • U) := fun i => ⟨x i,hx i⟩
  let c : I → ↥(n • V) := fun j => ⟨y j,hy j⟩
  have hd : (M.submatrix r c).det ≠ 0 := hxy
  exact hi.ge.trans ((Matrix.rank_of_det_ne_zero hd).ge.trans (M.rank_submatrix_le r c))

/-- Over the three-element field a single functional tests all missing
predecessors at once. The two-block version uses n = m. -/
theorem saturate (h : Minimal U V) (hu : u ∈ U) (_hm : 0 < m)
    (hsize : (m • U).card < (m+n).choose m) :
    ∀ z ∈ m • U + n • V, z-u ∈ (m-1) • U + n • V := by
  classical
  let f : G → ZMod 3 := fun z => if z-u ∈ (m-1) • U + n • V then 0 else 1
  have hz : ∀ l, m = l+1 → ∀ x ∈ l • U, ∀ y ∈ n • V, f (u+(x+y)) = 0 := by
    intro l eq x hx y hy
    simp [f,eq,add_mem_add hx hy]
  intro z he
  by_contra hmiss
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp he
  have hl : Live U V m n f := ⟨x,hx,y,hy,by simp [f,hmiss]⟩
  have hr := rank_lower h hu hl hz
  have hub := hr.trans (Matrix.rank_le_card_height _)
  rw [Fintype.card_coe] at hub
  exact hsize.not_ge hub

/-- Saturation forces a full orbit. Only the preferred side needs a
small degree-m space. -/
theorem order {p : ℕ} [Fact p.Prime] {B C : Finset (ZMod p)}
    (hB : B.Nonempty) (hC : C.Nonempty) (h : Closed B C) (hm : 0 < m)
    (hsize : (m • B).card < (m+n).choose m) :
    p ≤ (m • B + n • C).card := by
  classical
  let family : Set (Finset (ZMod p)) :=
    {U | U ⊆ B ∧ U.Nonempty ∧ ∃ V ⊆ C, V.Nonempty ∧ Closed U V}
  obtain ⟨U,⟨hUB,hU,V,hVC,hV,hUV⟩,hmin⟩ :=
    Finset.isWellFounded_ssubset.has_min family ⟨B,Subset.rfl,hB,C,Subset.rfl,hC,h⟩
  have hsmall : Minimal U V := ⟨hUV,fun X hX hx Y hY hy hxy =>
    hmin X ⟨hX.1.trans hUB,hx,Y,hY.trans hVC,hy,hxy⟩ hX⟩
  obtain ⟨v,hv⟩ := hV
  obtain ⟨w,hw⟩ := hU
  obtain ⟨r,hr,_,_,_,hwr⟩ := hUV w hw v hv
  have hs := saturate hsmall hw hm
    (lt_of_le_of_lt (card_le_card (nsmul_subset_nsmul_left hUB)) hsize)
  let S := m • U + n • V
  let z := m • w + n • v
  have orbit (i : ℕ) : z + i • (r-w) ∈ S := by
    induction i with
    | zero =>
      simpa [z,S] using add_mem_add (nsmul_mem_nsmul (n:=m) hw) (nsmul_mem_nsmul (n:=n) hv)
    | succ i ih =>
      have he := add_mem_add (hs _ ih) hr
      rw [add_right_comm, ← succ_nsmul, Nat.sub_add_cancel hm] at he
      rw [succ_nsmul, ← add_assoc, show z+i • (r-w)+(r-w) = z+i • (r-w)-w+r by abel]
      exact he
  have hall : univ ⊆ S := by
    intro x _
    let t := (x-z)/(r-w)
    have he := orbit t.val
    rw [nsmul_eq_mul, ZMod.natCast_zmod_val, show z + t * (r-w) = x by
      rw [show t = (x-z)/(r-w) from rfl, div_mul_cancel₀ _ (sub_ne_zero.mpr hwr.symm)]
      abel] at he
    exact he
  have hc := card_le_card (hall.trans (add_subset_add
    (nsmul_subset_nsmul_left (n:=m) hUB) (nsmul_subset_nsmul_left (n:=n) hVC)))
  simpa only [card_univ, ZMod.card] using hc

end Green27.Constant.Hankel
