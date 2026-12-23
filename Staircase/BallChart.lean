import Staircase.Chart
import Staircase.M4Cost

/-! Convert slow growth of an offset ball into a real additive coordinate
in an arbitrary finite abelian group. -/
open Finset Real Green27.M4
open scoped Pointwise
namespace Green27.Coincidence
variable {G : Type} [AddCommGroup G] [DecidableEq G] {E V : Finset G} {n : ℕ}

private lemma ball_subset (h : V ⊆ E) (i : ℕ) : ball i V ⊆ ball i E :=
  ball_inclusion (fun _ hx => mem_signed (h hx))

/-- Add a direction as long as it supplies a disjoint translate. -/
theorem ball_generators (hs : E.card ≤ n) :
    ∃ V ⊆ E, 2^V.card ≤ (ball n E).card ∧ E ⊆ ball (2*n) V := by
  let S := E.powerset.filter fun W => 2^W.card ≤ (ball W.card W).card
  have ne : S.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
    simpa using card_pos.mpr (show (ball 0 (∅ : Finset G)).Nonempty from ⟨_,zero_ball ..⟩)⟩⟩
  obtain ⟨V,hv,mx⟩ := S.exists_max_image Finset.card ne
  obtain ⟨sub,rich⟩ := mem_filter.mp hv
  have ve := mem_powerset.mp sub
  have vn := (card_le_card ve).trans hs
  have le : ball V.card V ⊆ ball n E := (ball_subset ve _).trans (ball_mono vn)
  refine ⟨V,ve,rich.trans (card_le_card le),?_⟩
  intro x hx
  by_cases xv : x ∈ V
  · have := card_pos.mpr (show V.Nonempty from ⟨_,xv⟩)
    exact ball_mono (by omega) (ball_one xv)
  by_contra bad
  let T := ball V.card V
  have dis : Disjoint T (T.image (· + x)) := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy'
    have h := ball_sub hy hz
    rw [add_sub_cancel_left] at h
    exact bad (ball_mono (by omega) h)
  have inc : T ⊆ ball V.card (insert x V) := ball_subset (subset_insert _ _) _
  have cov : T ∪ T.image (· + x) ⊆ ball (V.card+1) (insert x V) := by
    intro y hy
    rcases mem_union.mp hy with h|h
    · exact ball_mono (by omega) (inc h)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ball_add (inc hz) (ball_one (mem_insert_self ..))
  have up : insert x V ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (insert_subset hx ve),?_⟩
    rw [card_insert_of_notMem xv,pow_succ]
    apply le_trans _ (card_le_card cov)
    rw [card_union_of_disjoint dis,card_image_of_injective _ (add_left_injective x)]
    change 2^V.card*2 ≤ (ball V.card V).card + (ball V.card V).card
    omega
  have := mx _ up
  rw [card_insert_of_notMem xv] at this
  omega

private lemma real_chart [Finite G] {L M : ℕ} (hl : 0 < M)
    (cover : ball (L+1) E ⊆ M • V) (z : 0 ∈ V)
    (hp : (2*(2*M+1))^(V.card+2) < (Nat.card G).minFac) :
    Nonempty (Chart E L) := by
  let _ := Fintype.ofFinite G
  let a (x : G) := if x ∈ ball (L+1) E then x else 0
  have fix {x} (hx : x ∈ ball (L+1) E) : a x = x := by simp [a,hx]
  have az := fix (zero_ball ..)
  have fe {x} (hx : x ∈ E) : a x = x := fix (ball_mono (by omega) (ball_one hx))
  have mem (x) : a x ∈ M • V := by
    unfold a; split
    · exact cover ‹_›
    exact zero_mem_nsmul z
  obtain ⟨w,eq⟩ := chart_of_cover (by decide : 0 < 2) hl z mem hp
  have iff (x y u v) : a x + a y = a u + a v ↔ w x + w y = w u + w v := by
    have e : diagram 2 a ![x,y] ![u,v] = diagram 2 w ![x,y] ![u,v] := by
      rw [show diagram 2 a = _ from eq]
    simpa [diagram,total,Fin.sum_univ_two] using (Iff.of_eq e)
  refine ⟨⟨fun x => ((w x - w 0 : ℤ) : ℝ),?_,?_⟩⟩
  · intro x hx y hy he
    dsimp only at he
    have ew : w x - w 0 = w y - w 0 := by exact_mod_cast he
    have e := (iff x 0 y 0).mpr (by omega)
    simpa [fe hx,fe hy] using e
  intro x hx y hy
  have e := (iff (x+y) 0 x y).mp (by
    rw [fix (ball_add hx (ball_one hy)),az,fix (ball_mono (by omega) hx),fe hy,add_zero])
  exact_mod_cast (show w (x+y)-w 0 = (w x-w 0)+(w y-w 0) by omega)

/-- A logarithmic loss in the chart suffices for all staircase exponents. -/
theorem ball_chart [Finite G] (hn : 4 ≤ n) (hs : E.card ≤ n)
    (hp : 32 * (log (ball (n^16) E).card + 1) * log (2*n) < log (Nat.card G).minFac) :
    Nonempty (Chart E (n^4)) := by
  obtain ⟨V,_,small,cover⟩ := ball_generators hs
  let M := (n^4+1)*(2*n)
  have inc : ball (n^4+1) E ⊆ M • signed V :=
    (ball_subset cover _).trans (balls_mul ..)
  apply real_chart (by unfold M; positivity) inc (zero_signed _)
  by_contra! bad
  have base : 2*(2*M+1) ≤ (2*n)^8 := by
    have hl := Nat.one_le_pow 4 n (by omega)
    calc
      _ ≤ 32*n^5 := by unfold M; nlinarith [Nat.one_le_pow 5 n (by omega)]
      _ ≤ _ := by
        rw [mul_pow]
        exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by omega) (by decide))
  have le := log_le_log (Nat.cast_pos.mpr (Nat.minFac_pos _) : (0:ℝ) < (Nat.card G).minFac)
    (Nat.cast_le.mpr (bad.trans (Nat.pow_le_pow_left base _)))
  rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,Nat.cast_mul,Nat.cast_ofNat] at le
  have mono : n ≤ n^16 := le_self_pow₀ (by omega) (by decide)
  have sz := small.trans (card_le_card (ball_mono (E:=E) mono))
  have lg := log_le_log (by positivity : (0:ℝ) < 2^V.card)
    (show (2:ℝ)^V.card ≤ (ball (n^16) E).card by exact_mod_cast sz)
  rw [log_pow] at lg
  have c : (signed V).card ≤ 2*V.card+1 := by
    have a := card_insert_le 0 (V ∪ -V)
    have b := card_union_le V (-V)
    rw [card_neg] at b
    unfold signed; omega
  have size : (((signed V).card + 2 : ℕ) : ℝ) ≤ 4*(log (ball (n^16) E).card+1) := by
    have r : ((signed V).card:ℝ) ≤ 2*V.card+1 := by exact_mod_cast c
    push_cast
    have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at l
    nlinarith
  have pos : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by exact_mod_cast (show 1 ≤ 2*n by omega))
  push_cast at le size
  exact hp.not_ge (le.trans (by nlinarith only [mul_le_mul_of_nonneg_right size pos]))

end Green27.Coincidence
