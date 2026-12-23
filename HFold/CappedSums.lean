import HFold.Generators
import Staircase.Chart
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Collisions for bounded-multiplicity multisets in finite abelian groups. -/
open Finset Real Green27
open scoped Pointwise
namespace HFold
variable {G : Type} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} {r : G → ℕ} {h : ℕ} {s t : Multiset G}

def Admissible (h : ℕ) (r : G → ℕ) (A : Finset G) (s : Multiset G) : Prop :=
  s.card = h ∧ (∀ x ∈ s, x ∈ A) ∧ ∀ x, s.count x ≤ r x

/-- Require at least one allowed input, so the condition cannot hold vacuously. -/
def Capped (h : ℕ) (r : G → ℕ) (A : Finset G) : Prop :=
  (∃ s, Admissible h r A s) ∧ ∀ s, Admissible h r A s →
    ∃ t, Admissible h r A t ∧ t.sum = s.sum ∧ t ≠ s

omit [AddCommGroup G] in
private lemma surplus (hc : s.card = t.card) (hne : s ≠ t) :
    ∃ x, t.count x < s.count x := by
  by_contra! no
  exact hne (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.mpr no) hc.ge)

omit [AddCommGroup G] in
private lemma swap_in (hs : Admissible h r A s) (ht : Admissible h r A t)
    {x y : G} (hx : t.count x < s.count x) (hy : s.count y < t.count y) :
    Admissible h r A (y ::ₘ s.erase x) := by
  have mx := Multiset.count_pos.mp (Nat.zero_lt_of_lt hx)
  have my := Multiset.count_pos.mp (Nat.zero_lt_of_lt hy)
  refine ⟨?_,?_,?_⟩
  · rw [Multiset.card_cons,← Multiset.card_cons x,Multiset.cons_erase mx,hs.1]
  · intro z hz
    rcases Multiset.mem_cons.mp hz with rfl|hz
    · exact ht.2.1 _ my
    · exact hs.2.1 _ (Multiset.mem_of_le (Multiset.erase_le _ _) hz)
  intro z
  have le := Multiset.count_le_of_le z (Multiset.erase_le x s)
  by_cases he : z = y
  · subst z
    rw [Multiset.count_cons_self]
    exact (Nat.succ_le_succ le).trans (hy.trans_le (ht.2.2 y))
  · rw [Multiset.count_cons_of_ne he]
    exact le.trans (hs.2.2 z)

/-- A swap in opposite surplus coordinates respects all individual caps. -/
lemma Capped.balanced [Finite G] (hu : Capped h r A) :
    ∃ B ⊆ h • A, B.Nonempty ∧ ∀ x ∈ B, ∃ a ∈ B, ∃ b ∈ B, a+b = x+x ∧ a ≠ x := by
  classical
  let _ := Fintype.ofFinite G
  let B := (h • A).filter fun x => ∃ s, Admissible h r A s ∧ s.sum = x
  have mem {u} (a : Admissible h r A u) : u.sum ∈ B := by
    refine mem_filter.mpr ⟨?_,u,a,rfl⟩
    simpa [Table.total,a.1] using total_in id u A a.2.1
  obtain ⟨s,hs⟩ := hu.1
  refine ⟨B,filter_subset _ _,⟨_,mem hs⟩,?_⟩
  intro z hz
  obtain ⟨u,ha,rfl⟩ := (mem_filter.mp hz).2
  obtain ⟨v,hb,e,hne⟩ := hu.2 u ha
  obtain ⟨x,hx⟩ := surplus (ha.1.trans hb.1.symm) hne.symm
  obtain ⟨y,hy⟩ := surplus (hb.1.trans ha.1.symm) hne
  have mx := Multiset.count_pos.mp (Nat.zero_lt_of_lt hx)
  have my := Multiset.count_pos.mp (Nat.zero_lt_of_lt hy)
  let a := (y ::ₘ u.erase x).sum
  let b := (x ::ₘ v.erase y).sum
  have ua : a ∈ B := mem (swap_in ha hb hx hy)
  have vb : b ∈ B := mem (swap_in hb ha hy hx)
  have ux : x + (u.erase x).sum = u.sum := by rw [← Multiset.sum_cons,Multiset.cons_erase mx]
  have vy : y + (v.erase y).sum = u.sum := by rw [← Multiset.sum_cons,Multiset.cons_erase my,e]
  refine ⟨a,ua,b,vb,?_,?_⟩
  · simp only [a,b,Multiset.sum_cons]
    rw [show y + (u.erase x).sum + (x + (v.erase y).sum) =
      x + (u.erase x).sum + (y + (v.erase y).sum) by abel,ux,vy]
  · intro eq
    have yx : y = x := add_right_cancel ((Multiset.sum_cons _ _).symm.trans (eq.trans ux.symm))
    rw [yx] at hy
    exact hx.not_ge hy.le

variable [Finite G]

lemma Capped.exits (hu : Capped h r A) (hh : 2 ≤ h) (hr : ∀ x ∈ A, 1 ≤ r x)
    (hp : (2*h)^(h*K A.card) < (Nat.card G).minFac) : Table.Exits A h (K A.card) := by
  apply Table.exits_of_distinct hh _ hp
  intro u hc ha nd
  have cap (x : G) : u.count x ≤ r x := by
    by_cases hx : x ∈ u
    · exact (Multiset.nodup_iff_count_le_one.mp nd x).trans (hr x (ha x hx))
    · rw [Multiset.count_eq_zero.mpr hx]; exact Nat.zero_le _
  obtain ⟨v,hv,he,ne⟩ := hu.2 u ⟨hc,ha,cap⟩
  exact ⟨v,hv.1,hv.2.1,he,ne⟩

/-- A midpoint replacement in every fibre precludes an injective integer model. -/
private theorem midpoint_obstruction {B V : Finset G} {L : ℕ} (hL : 0 < L)
    (hV : 0 ∈ V) (ne : B.Nonempty) (cover : B ⊆ L • V)
    (hq : ∀ x ∈ B, ∃ a ∈ B, ∃ b ∈ B, a+b = x+x ∧ a ≠ x) :
    (Nat.card G).minFac ≤ (2*(2*L+1))^(V.card+2) := by
  by_contra! pbig
  let v (x : B) := x.val
  obtain ⟨w,hw⟩ := Coincidence.chart_of_cover (by decide : 0 < 2) hL hV
    (fun x : B => cover x.property) pbig
  have inj := hw.injective (by decide : 0 < 2) (show Function.Injective v from Subtype.val_injective)
  letI : Nonempty B := ne.to_subtype
  obtain ⟨x,_,max⟩ := (univ : Finset B).exists_max_image w univ_nonempty
  obtain ⟨a,ha,b,hb,e,neq⟩ := hq x.val x.property
  let a' : B := ⟨a,ha⟩
  let b' : B := ⟨b,hb⟩
  have e' : Coincidence.diagram 2 v ![a',b'] ![x,x] := by
    simpa [Coincidence.diagram,Coincidence.total,Fin.sum_univ_two,v,a',b'] using e
  rw [show Coincidence.diagram 2 v = Coincidence.diagram 2 w from hw] at e'
  have he : w a'+w b' = w x+w x := by
    simpa [Coincidence.diagram,Coincidence.total,Fin.sum_univ_two] using e'
  have lt : w a' < w x := lt_of_le_of_ne (max _ (mem_univ _))
    (fun e => neq (congrArg Subtype.val (inj e)))
  exact (add_lt_add_of_lt_of_le lt (max _ (mem_univ _))).ne he

private lemma chart_radius (h d n : ℕ) (hn : 1 ≤ n) :
    2*(2*(h*(2*n^d))+1) ≤ (2*n)^(h+d+4) := by
  have base : 8*h+2 ≤ 2^(h+4) := by
    rw [pow_add]
    nlinarith only [show h ≤ 2^h from Nat.lt_two_pow_self.le,
      show 1 ≤ 2^h from Nat.one_le_pow _ _ (by decide : 1 ≤ 2)]
  calc
    _ ≤ (8*h+2)*n^d := by nlinarith only [Nat.one_le_pow d n hn]
    _ ≤ 2^(h+4) * n^(h+d+4) :=
      Nat.mul_le_mul base (Nat.pow_le_pow_right hn (by omega))
    _ ≤ _ := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

/-- Uniform in the group and the caps, including the distinct-summand case. -/
theorem capped_log (h : ℕ) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G]
      (A : Finset G) (r : G → ℕ), (∀ x ∈ A, 1 ≤ r x) → Capped h r A →
      log (Nat.card G).minFac ≤ C * √(A.card:ℝ) * log (2*A.card) := by
  obtain ⟨c,d,gen⟩ := sparse_of_exits h hh
  let e := h+d+4
  let C : ℝ := 1 + 4*h*log (2*h) + ((c:ℝ)+2)*e
  have lpos : 0 ≤ log (2*(h:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*h by omega))
  refine ⟨C,by unfold C; positivity,?_⟩
  intro G _ _ _ A r hr hu
  obtain ⟨s,hs⟩ := hu.1
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by rw [hs.1]; omega)
  have ne : A.Nonempty := ⟨x,hs.2.1 x hx⟩
  have hn := card_pos.mpr ne
  have hp : (0:ℝ) < (Nat.card G).minFac := Nat.cast_pos.mpr (Nat.minFac_pos _)
  have lg : 1/2 ≤ log (2*(A.card:ℝ)) := by
    have h1 : (1:ℝ) ≤ A.card := by exact_mod_cast hn
    linarith [log_two_gt_d9,log_le_log (by norm_num : (0:ℝ) < 2)
      (by linarith : (2:ℝ) ≤ 2*A.card)]
  have lg' : 0 ≤ log (2*(A.card:ℝ)) := by linarith
  rcases le_or_gt (Nat.card G).minFac ((2*h)^(h*K A.card)) with small|large
  · have le := log_le_log hp (Nat.cast_le.mpr small)
    rw [Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at le
    have ck : 4*(h:ℝ)*log (2*h) ≤ C := by unfold C; linarith [show 0 ≤ ((c:ℝ)+2)*e by positivity]
    calc
      _ ≤ _ := le
      _ ≤ h * (2 * √(A.card:ℝ)) * log (2*h) := by gcongr; exact K_le hn
      _ = (4*h*log (2*(h:ℝ))) * √(A.card:ℝ) * (1/2) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨V,hV,vs,cov⟩ := gen G A ne (hu.exits hh hr large)
  obtain ⟨B,sub,bne,diag⟩ := hu.balanced
  let L := h*(2*A.card^d)
  have incl : B ⊆ L • V := by
    unfold L
    rw [mul_smul]
    exact sub.trans (nsmul_subset_nsmul_left cov)
  have order := midpoint_obstruction (by unfold L; positivity) hV.1 bne incl diag
  have cnt := order.trans (Nat.pow_le_pow_left (chart_radius h d _ hn) _)
  have le := log_le_log hp (Nat.cast_le.mpr cnt)
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_mul] at le
  norm_num only [Nat.cast_ofNat] at le
  have sone : 1 ≤ √(A.card:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  have coeff : (V.card:ℝ)+2 ≤ ((c:ℝ)+2)*√(A.card:ℝ) := by
    nlinarith only [vs, sone]
  have ck : ((c:ℝ)+2)*e ≤ C := le_add_of_nonneg_left (by positivity)
  calc
    _ ≤ _ := le
    _ ≤ (((c:ℝ)+2) * √(A.card:ℝ)) * (e * log (2*A.card)) := by
      exact mul_le_mul_of_nonneg_right coeff (mul_nonneg (Nat.cast_nonneg e) lg')
    _ = (((c:ℝ)+2)*e) * √(A.card:ℝ) * log (2*A.card) := by ring
    _ ≤ _ := by gcongr

private theorem numeric_reduction (C : ℝ) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ (P n : ℕ), 64 ≤ P → 1 ≤ n →
      log P ≤ C * √(n:ℝ) * log (2*(n:ℝ)) →
      c * (log P / log (log P))^2 ≤ n := by
  let c := min 1 ((3*C)^2)⁻¹
  refine ⟨c, by unfold c; positivity, ?_⟩
  intro P n hP hn key
  let x := log (P:ℝ)
  let l := log x
  have hx : 4 ≤ x := by
    have e := log_le_log (by norm_num : (0:ℝ) < 64) (by exact_mod_cast hP : (64:ℝ) ≤ P)
    rw [show (64:ℝ) = 2^6 by norm_num, log_pow] at e
    norm_num at e
    linarith [log_two_gt_d9]
  have hp : 0 < x := by linarith
  have hl : 1 ≤ l := by
    have e := log_le_log (by norm_num : (0:ℝ) < 4) hx
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at e
    norm_num at e
    change 1 ≤ log x
    linarith [log_two_gt_d9]
  have hl0 : 0 < l := by linarith
  have hc0 : 0 ≤ c := by unfold c; positivity
  change c * (x/l)^2 ≤ n
  rcases le_or_gt (x^2) (n:ℝ) with big | small
  · have div : x/l ≤ x := div_le_self hp.le hl
    calc
      _ ≤ c*x^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) div 2) hc0
      _ ≤ x^2 := mul_le_of_le_one_left (sq_nonneg x) (min_le_left _ _)
      _ ≤ _ := big
  have log_bound : log (2*(n:ℝ)) ≤ 3*l := by
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have e := log_le_log hn0 small.le
    rw [log_pow] at e
    rw [log_mul (by norm_num) hn0.ne']
    norm_num at e
    have ll : 1 ≤ log x := hl
    change log 2 + log (n:ℝ) ≤ 3 * log x
    linarith only [e, ll, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have up : x / l ≤ (3*C) * √(n:ℝ) := by
    apply (div_le_iff₀ hl0).mpr
    calc
      x ≤ C * √(n:ℝ) * log (2*(n:ℝ)) := key
      _ ≤ C * √(n:ℝ) * (3*l) := mul_le_mul_of_nonneg_left log_bound (by positivity)
      _ = _ := by ring
  have sq_up := pow_le_pow_left₀ (by positivity : 0 ≤ x/l) up 2
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)] at sq_up
  calc
    _ ≤ ((3*C)^2)⁻¹ * (x/l)^2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    _ ≤ ((3*C)^2)⁻¹ * ((3*C)^2*n) := mul_le_mul_of_nonneg_left sq_up (by positivity)
    _ = _ := by field_simp

/-- The lower bound on the original alphabet size for P ≥ 64. -/
theorem capped_lower (h : ℕ) (hh : 2 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [AddCommGroup G] [Finite G] [DecidableEq G]
      (A : Finset G) (r : G → ℕ), (∀ x ∈ A, 1 ≤ r x) → Capped h r A →
      ∀ P : ℕ, P = (Nat.card G).minFac → 64 ≤ P →
      c * (log P / log (log P))^2 ≤ A.card := by
  obtain ⟨C,hC,bound⟩ := capped_log h hh
  obtain ⟨c,hc,num⟩ := numeric_reduction C hC
  refine ⟨c,hc,?_⟩
  intro G _ _ _ A r hr hu P he hp
  obtain ⟨s,hs⟩ := hu.1
  obtain ⟨x,hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < s.card by rw [hs.1]; omega)
  have hn := card_pos.mpr (show A.Nonempty from ⟨x,hs.2.1 x hx⟩)
  exact num P _ hp hn (he.symm ▸ bound G A r hr hu)

/-- Cap one, stated directly for the sums of h-element subsets. -/
theorem restricted_lower (h : ℕ) (hh : 2 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [AddCommGroup G] [Finite G] (A : Finset G),
      h ≤ A.card →
      (∀ S ∈ A.powersetCard h, ∃ T ∈ A.powersetCard h, T ≠ S ∧ (∑ x ∈ T, x) = ∑ x ∈ S, x) →
      ∀ P : ℕ, P = (Nat.card G).minFac → 64 ≤ P →
      c * (log P / log (log P))^2 ≤ A.card := by
  classical
  obtain ⟨c,hc,bound⟩ := capped_lower h hh
  refine ⟨c,hc,?_⟩
  intro G _ _ A ha hu
  apply bound G A (fun _ => 1) (fun _ _ => le_rfl)
  have fit (S : Finset G) (hs : S ∈ A.powersetCard h) : Admissible h (fun _ => 1) A S.val :=
    ⟨(mem_powersetCard.mp hs).2,fun _ hx => (mem_powersetCard.mp hs).1 hx,
      Multiset.nodup_iff_count_le_one.mp S.nodup⟩
  obtain ⟨S,hS,n⟩ := exists_subset_card_eq ha
  refine ⟨⟨_,fit S (mem_powersetCard.mpr ⟨hS,n⟩)⟩,?_⟩
  intro s hs
  let U : Finset G := ⟨s,Multiset.nodup_iff_count_le_one.mpr hs.2.2⟩
  obtain ⟨T,hT,ne,eq⟩ := hu U (mem_powersetCard.mpr ⟨fun x hx => hs.2.1 x hx,hs.1⟩)
  exact ⟨T.val,fit T hT,T.sum_val.trans (eq.trans U.sum_val.symm),
    fun e => ne (Finset.val_inj.mp e)⟩

theorem NoUniqueSumsH.capped (hu : NoUniqueSumsH h A) (ne : A.Nonempty) :
    Capped h (fun _ => h) A := by
  have fit (s : Multiset G) (hs : s.card = h) (hm : ∀ x ∈ s, x ∈ A) :
      Admissible h (fun _ => h) A s :=
    ⟨hs,hm,fun x => (Multiset.count_le_card _ _).trans_eq hs⟩
  obtain ⟨a,ha⟩ := ne
  refine ⟨⟨_,fit (Multiset.replicate h a) (Multiset.card_replicate _ _)
    (fun x hx => (Multiset.eq_of_mem_replicate hx).symm ▸ ha)⟩,?_⟩
  intro s hs
  obtain ⟨t,ht,hm,e,nt⟩ := hu s hs.1 hs.2.1
  exact ⟨t,fit t ht hm,e,nt⟩

/-- The unrestricted multiset theorem now holds over composite groups too. -/
theorem multiset_group_lower (h : ℕ) (hh : 2 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type) [AddCommGroup G] [Finite G]
      (A : Finset G), A.Nonempty → NoUniqueSumsH h A →
      ∀ P : ℕ, P = (Nat.card G).minFac → 64 ≤ P →
      c * (log P / log (log P))^2 ≤ A.card := by
  classical
  obtain ⟨c,hc,bound⟩ := capped_lower h hh
  refine ⟨c,hc,?_⟩
  intro G _ _ A ne hu
  exact bound G A (fun _ => h) (by intros; omega) (hu.capped ne)

end HFold
