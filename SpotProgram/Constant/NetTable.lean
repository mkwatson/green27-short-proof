module

public import SpotProgram.Constant.NetThin

@[expose] public section

/-! The full table obtained from a minimum cover. At most 4K representatives
are set aside. They can be included at all levels of the cover. -/

namespace Green27.Constant.Net
open Finset Real Tableaux
open scoped Pointwise Classical
noncomputable section

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A S : Finset G}
  {k D N c : ℕ}

structure Labels (A : Finset G) (D N : ℕ) where
  S : Finset G
  f : G → S
  P : Finset G
  r : ℕ
  r_pos : 1 ≤ r
  sub : S ⊆ A
  fits : (insert 0 S).card ≤ N
  enough : N ≤ A.card^2
  zero : 0 ∈ P
  marked : P ⊆ A
  offset : ∀ a ∈ A, a - (f a).val ∈ errors P r
  depth : log r ≤ (4 + 2*log N)*(40*log N + 1)
  raw_depth : log r ≤ log (factor A.card)*(40*(log N - log S.card) + 1)
  budget : D*P.card ≤ D+4*N

structure Prepared (A : Finset G) (D k N : ℕ) where
  p : Labels A D N
  I : Finset p.S
  roots : Finset p.S
  T : Table p.S
  full : ∀ a ∈ A, p.f a ∈ I ∪ roots
  small : roots.card ≤ 16*k
  sizes : I = ∅ ∨ (k ≤ I.card ∧ 10*p.S.card ≤ 11*I.card)
  table : TableBounds I Subtype.val T (8 • errors p.P p.r)
  err : Finset G
  suberr : err ⊆ 8 • errors p.P p.r
  negerr : -err = err
  apart : ∀ i ∈ I, ∀ j ∈ I, i.val-j.val ∈ err + err → i = j
  exceptions : ∀ i ∈ I, ∃ X : Finset p.S, 18*X.card ≤ I.card ∧
    (∀ u, (sources I err i u \ X).card ≤ D) ∧
    (∀ y ∈ I.erase i, y ∉ X → ∀ b, y ∈ sources I err i (T i y b))

theorem thicken {P : Finset G} {r n : ℕ} (h : 0 ∈ P) :
    reach n • errors P r ⊆ 8 • errors P (r * factor n) := by
  have hzero : (0 : G) ∈ P-P := by simpa using sub_mem_sub h h
  have hreach : reach n ≤ factor n := by unfold factor sep; omega
  rw [errors_eq P r, errors_eq P (r * factor n), ← mul_nsmul, ← mul_nsmul]
  apply nsmul_subset_nsmul (Subset.refl _) hzero
  calc
    r * reach n ≤ r * factor n := Nat.mul_le_mul_left r hreach
    _ ≤ (r * factor n) * 8 := by omega

theorem prepare (ha : 0 ∈ A) (init : Start A D N) (hk : 0 < k) (hu : FewClosed A k c)
    (hcard : A.card ≤ c*k) :
    Nonempty (Prepared A D c N) := by
  obtain ⟨S,p,hp'⟩ := stable_cover ha init
  let E := errors p.P p.r
  have hE : 0 ∈ E := errors_zero p.zero _
  have hn : -E = E := errors_symm _ _
  obtain ⟨J,hd,hc⟩ := pack S E hE hn A.card
  obtain ⟨x,hx,_⟩ := p.span _ ha
  have h (a : G) : ∃ i : S, a ∈ A → i ∈ J ∧ a-i.val ∈ errors p.P (p.r * factor A.card) := by
    by_cases ha' : a ∈ A
    · obtain ⟨b,hb,he⟩ := p.span _ ha'
      obtain ⟨j,hj,hj'⟩ := hc ⟨b,hb⟩
      refine ⟨j,fun _ => ⟨hj,widen p.r_pos (Subset.refl _) p.zero he ?_⟩⟩
      exact separate_sub E A.card p.zero hj'
    exact ⟨⟨x,hx⟩,fun h' => (ha' h').elim⟩
  choose f hf using h
  have hraw : log (p.r * factor A.card : ℕ) ≤ log (factor A.card)*(40*(log N - log S.card) + 1) := by
    have hr0 : (p.r : ℝ) ≠ 0 := (Nat.cast_pos.mpr p.r_pos).ne'
    have hf0 : (factor A.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (factor_pos _)).ne'
    rw [Nat.cast_mul, log_mul hr0 hf0]
    linarith only [p.depth]
  have ht : log (p.r * factor A.card : ℕ) ≤ (4 + 2*log N)*(40*log N + 1) := by
    have hN : 0 < N := (card_pos.mpr (insert_nonempty 0 S)).trans_le p.fits
    have hpos := log_natCast_nonneg N
    have h1 := mul_nonneg (log_natCast_nonneg (factor A.card)) (log_natCast_nonneg S.card)
    have hr : log (p.r * factor A.card : ℕ) ≤ log (factor A.card)*(40*log N + 1) := by
      linarith only [hraw,h1]
    exact hr.trans (mul_le_mul_of_nonneg_right (factor_log_upper hN init.2.1) (by positivity))
  let a : Labels A D N := ⟨S,f,p.P,p.r * factor A.card,Nat.mul_pos p.r_pos (factor_pos _),
    p.sub,p.fits,init.1,p.zero,p.marked,fun _ h => (hf _ h).2,ht,hraw,(Nat.le_add_right _ _).trans p.budget⟩
  let err := reach A.card • E
  have herr : err ⊆ 8 • errors a.P a.r := thicken p.zero
  have hneg : -err = err := by
    change -(reach A.card • E) = _
    rw [← neg_nsmul,hn]
  by_cases hs : J.card ≤ 16*c
  · refine ⟨⟨a,∅,J,fun i _ _ => i,fun y hy => mem_union_right _ (hf _ hy).1,
      hs,.inl rfl,⟨?_,?_⟩,err,herr,hneg,?_,?_⟩⟩ <;> simp
  let I := inputs A E J k
  have hI : I ⊆ J := filter_subset _ _
  have hr : (J \ I).card ≤ c := few_roots hn hd hk hcard
  have hJ := many_centers hp' hc
  have hlen : c ≤ I.card ∧ 10*S.card ≤ 11*I.card := by
    rw [card_sdiff_of_subset hI] at hr
    omega
  obtain ⟨T,hT,hne⟩ := make hE hn hu p.span p.sub hd (eq:=show I = _ from rfl)
  refine ⟨⟨a,I,J \ I,T,?_,by omega,.inr hlen,?_,err,herr,hneg,?_,
    sparse hp' (by rw [card_sdiff_of_subset hI] at hr; omega) hlen.2 hT hne⟩⟩
  · intro y hy
    have hj := (hf y hy).1
    by_cases hi : f y ∈ I
    · exact mem_union_left _ hi
    exact mem_union_right _ (mem_sdiff.mpr ⟨hj,hi⟩)
  · exact ⟨fun i hi j hj => herr (hT.equation i hi j hj),hT.unique⟩
  · intro i hi j hj he
    apply hd i (hI hi) j (hI hj)
    rw [sep,add_nsmul]
    exact he

end
end Green27.Constant.Net
