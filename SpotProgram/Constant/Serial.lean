module

public import SpotProgram.Constant.Preselect

@[expose] public section

/-!
# Serial cancellation

Finish the current weight before processing any of its backwards edges.
Halving the unused list repeatedly costs one pair of endpoint batches
per halving. The next weight receives at most half the input length, so
the weighted error budget per weight is just the original length.
-/

namespace Green27.Constant.Color
open Finset Real
open scoped Pointwise Classical
noncomputable section
variable {G ι : Type*} [AddCommGroup G] [DecidableEq G] [DecidableEq ι]
  {B X P : Finset G} {x : ι → G} {I : Finset ι} {d k l N : ℕ}

private lemma peel_weight (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B)
    (hd : 0 < d) (hc : B.card ≤ k*d)
    (hx : ∀ i ∈ I, x i ∈ B-B) (hs : ∀ i ∈ I, Supply B P d (x i))
    (hl : I.card ≤ 2^l*k) :
    ∃ T ⊆ I, 2*T.card ≤ I.card ∧ ∃ b ∈ (l+1) • (k • (B-B)),
      ∃ e ∈ I.card • P, ∑ i ∈ I, x i = b + e + 2 • (∑ i ∈ T, x i) := by
  have hz : 0 ∈ B-B := by simpa using sub_mem_sub hb hb
  induction l generalizing I with
  | zero =>
    rw [pow_zero,one_mul] at hl
    have hm := nsmul_subset_nsmul (Subset.refl _) hz hl (total_mem hx)
    exact ⟨∅,empty_subset _,by simp,_,by simpa using hm,0,zero_mem_nsmul hP,by simp⟩
  | succ l ih =>
    obtain ⟨S,hS,hhalf,U,hU,hu,a,ha,e,he,heq⟩ := cancel hp hb hd hc hs
    have hsize := card_sdiff_add_card_eq_card hS
    have hr : (I \ S).card ≤ 2^l*k := by rw [pow_succ',mul_assoc] at hl; omega
    obtain ⟨V,hV,hv,b,hb',f,hf,hfe⟩ :=
      ih (fun i hi => hx _ (mem_sdiff.mp hi).1) (fun i hi => hs _ (mem_sdiff.mp hi).1) hr
    have hdis : Disjoint V U := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hV hi)).2 (hU hi')
    refine ⟨V ∪ U, union_subset (hV.trans sdiff_subset) (hU.trans hS),
      by rw [card_union_of_disjoint hdis]; omega, b+a, ?_, f+e, ?_, ?_⟩
    · rw [succ_nsmul]
      exact add_mem_add hb' ha
    · have h := add_mem_add hf he
      rwa [← add_nsmul,hsize] at h
    · rw [← sum_sdiff hS,hfe,heq,sum_union hdis]
      abel

/-- At weight 2^i, all errors together use at most N original units.
The last layer, of length at most k, needs no errors. -/
def serialEnds (B : Finset G) (k : ℕ) : ℕ → Finset G
  | 0 => k • (B-B)
  | l+1 => (l+2) • (k • (B-B)) + (serialEnds B k l).image (fun x => (2:ℕ) • x)

private lemma serial_list (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B)
    (hd : 0 < d) (hc : B.card ≤ k*d) (hx : ∀ i ∈ I, x i ∈ B-B)
    (hs : ∀ i ∈ I, Supply B P d (x i)) (hl : I.card ≤ 2^l*k) :
    ∑ i ∈ I, x i ∈ serialEnds B k l + (l*I.card) • P := by
  induction l generalizing I with
  | zero =>
    rw [pow_zero,one_mul] at hl
    rw [serialEnds,zero_mul,zero_smul,add_zero]
    exact nsmul_subset_nsmul (Subset.refl _) (by simpa using sub_mem_sub hb hb) hl (total_mem hx)
  | succ l ih =>
    obtain ⟨T,hT,ht,b,hb',e,he,heq⟩ := peel_weight hp hP hb hd hc hx hs hl
    have hl' : T.card ≤ 2^l*k := by rw [pow_succ',mul_assoc] at hl; omega
    obtain ⟨a,ha,f,hf,hfe⟩ := mem_add.mp
      (ih (fun i hi => hx _ (hT hi)) (fun i hi => hs _ (hT hi)) hl')
    have hf' : (2:ℕ) • f ∈ (l*I.card) • P := by
      have h := nsmul_mem_nsmul (n:=2) hf
      rw [← mul_nsmul,mul_assoc,mul_comm T.card] at h
      exact nsmul_subset_nsmul (Subset.refl _) hP (Nat.mul_le_mul_left _ ht) h
    have hE := add_mem_add hf' he
    rw [← add_nsmul,← Nat.succ_mul] at hE
    rw [serialEnds,heq,← hfe]
    exact mem_add.mpr ⟨_,add_mem_add hb' (mem_image_of_mem (fun x => (2:ℕ) • x) ha),
      _,hE,by abel⟩

lemma serial_card (B : Finset G) (k l : ℕ) :
    (serialEnds B k l).card ≤ (k • B).card ^ ((l+1)*(l+2)) := by
  have hd : (k • (B-B)).card ≤ (k • B).card^2 := by
    rw [nsmul_sub,sq]
    exact card_sub_le
  induction l with
  | zero => exact hd
  | succ l ih =>
    rw [serialEnds]
    apply card_add_le.trans
    refine (Nat.mul_le_mul (card_nsmul_le.trans (Nat.pow_le_pow_left hd _))
      (card_image_le.trans ih)).trans ?_
    rw [← pow_mul,← pow_add,show 2*(l+2)+(l+1)*(l+2) = (l+1+1)*(l+1+2) by ring]

private lemma serial_cover (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B)
    (hd : 0 < d) (hc : B.card ≤ k*d) (hx : X ⊆ B-B)
    (hs : ∀ y ∈ X, Supply B P d y) (hl : N ≤ 2^l*k) :
    N • X ⊆ serialEnds B k l + (l*N) • P := by
  intro y hy
  obtain ⟨a,ha⟩ := mem_nsmul.mp hy
  have he : ∑ i, (a i).val = y := by simpa only [List.sum_ofFn] using ha
  have h := serial_list (x:=fun i => (a i).val) (I:=univ) (l:=l) hp hP hb hd hc
    (fun i _ => hx (a i).property) (fun i _ => hs _ (a i).property) (by simpa)
  rwa [card_univ,Fintype.card_fin,he] at h

theorem serial_cost (hp : -P = P) (hP : 0 ∈ P) (hb : 0 ∈ B) (hz : 0 ∈ X)
    (hd : 0 < d) (hc : B.card ≤ k*d) (hx : X ⊆ B-B)
    (hs : ∀ y ∈ X, Supply B P d y) (hl : N ≤ 2^l*k) :
    E X N ≤ ((l:ℝ)+1)*(l+2) * E B k + E P (l*N) := by
  have hsub := serial_cover hp hP hb hd hc hx hs hl
  have hcard := (card_le_card hsub).trans (card_add_le.trans
    (Nat.mul_le_mul_right _ (serial_card B k l)))
  have h := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hz⟩))) (Nat.cast_le.mpr hcard)
  have h1 := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (Nonempty.nsmul (n:=k) ⟨0,hb⟩))
  have h2 := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr (Nonempty.nsmul (n:=l*N) ⟨0,hP⟩))
  rw [Nat.cast_mul,Nat.cast_pow,log_mul (pow_pos h1 _).ne' h2.ne',log_pow] at h
  push_cast at h
  exact h

/-- The degree used to discard unsupplied positions can be much larger than
the degree of one endpoint batch. -/
theorem Covers.serial {m b r : ℕ} (hm : Covers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hd' : d ≤ B.card) (hc : B.card ≤ k*d)
    (hx : X ⊆ B-B) (hz : 0 ∈ X) (hr : 0 < r) (hlen : 9*N ≤ 8*(2^b*r))
    (hl : N ≤ 2^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ Generated R (b*m) ∧
      E (X+P) N ≤ ((l:ℝ)+1)*(l+2)*E B k + E P ((l+2)*N) + E R ((l+5)*N) + 2*E B r + log 9 := by
  obtain ⟨R,hR,hR',hsize,C,h0,hsub,hs,h⟩ := hm.preselect (q:=8) (N • P) hb hx hr hlen
  let U := C.filter fun y => Supply B (P+R) d y
  have hz' : 0 ∈ P + R := by simpa using add_mem_add hP hR
  have hu : 0 ∈ U := mem_filter.mpr ⟨h0,Supply.loops hd' hz'⟩
  have hR5 : 0 ∈ P + 5 • R := by simpa using add_mem_add hP (zero_mem_nsmul (n:=5) hR)
  have hC : C ⊆ U + (P + 5 • R) := by
    intro y hy
    rcases hs y hy with rfl|hc'
    · simpa using add_mem_add hu hR5
    rcases hc' with h1|h2
    · exact subset_add_left U hR5 (mem_filter.mpr ⟨hy,h1⟩)
    · simpa using add_mem_add hu h2
  have hU := serial_cover (by rw [neg_add,hp,hR']) hz' hb hd hc
    (show U ⊆ B-B from (filter_subset _ _).trans hsub)
    (fun _ h => (mem_filter.mp h).2) hl
  have hsub' : N • C + N • P ⊆ serialEnds B k l +
      ((l+2)*N) • P + ((l+5)*N) • R := by
    have he := nsmul_subset_nsmul_left (n:=N) hC
    rw [nsmul_add] at he
    refine (add_subset_add (he.trans (add_subset_add hU (Subset.refl _))) (Subset.refl _)).trans ?_
    apply subset_of_eq
    rw [add_mul l 2,add_mul l 5,show 2*N=N+N by omega,add_nsmul P (l*N) (N+N),
      add_nsmul P N N,add_nsmul R (l*N) (5*N)]
    simp only [nsmul_add,← mul_nsmul]
    simp only [add_assoc,add_comm,add_left_comm]
  have he' : log (N • C + N • P).card ≤ ((l:ℝ)+1)*(l+2)*E B k +
      E P ((l+2)*N) + E R ((l+5)*N) := by
    have hend : log (serialEnds B k l).card ≤ ((l:ℝ)+1)*(l+2)*E B k := by
      have hne : (serialEnds B k l).Nonempty := by
        obtain ⟨x,hx⟩ := (Nonempty.nsmul (n:=N) ⟨0,hu⟩)
        obtain ⟨a,ha,_⟩ := mem_add.mp (hU hx)
        exact ⟨a,ha⟩
      have hlog := log_le_log (Nat.cast_pos.mpr (card_pos.mpr hne)) (Nat.cast_le.mpr (serial_card B k l))
      rw [Nat.cast_pow,log_pow] at hlog
      push_cast at hlog
      exact hlog
    exact (log_mono hsub').trans ((log_add _ _).trans
      (add_le_add ((log_add _ _).trans (add_le_add hend le_rfl)) le_rfl))
  have hc' : 0 < ((N • C + N • P).card:ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ((Nonempty.nsmul ⟨0,h0⟩).add (Nonempty.nsmul ⟨0,hP⟩)))
  have hb' : 0 < ((r • B).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hb⟩))
  have hzx : 0 ∈ X+P := by simpa using add_mem_add hz hP
  rw [← nsmul_add,show (8:ℕ)+1=9 by rfl] at h
  have hh := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hzx⟩))) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,
    log_mul (by norm_num) (mul_pos hc' (pow_pos hb' 2)).ne',
    log_mul hc'.ne' (pow_pos hb' 2).ne',log_pow] at hh
  rw [Nat.cast_ofNat] at hh
  refine ⟨R,hR,hR',hsize,?_⟩
  unfold E at he' ⊢
  linarith only [hh,he']

end
end Green27.Constant.Color
