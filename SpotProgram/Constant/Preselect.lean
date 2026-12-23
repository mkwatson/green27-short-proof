module

public import SpotProgram.Constant.ColorProfile

@[expose] public section

/-!
# Choose auxiliary letters before the cancellations

For each target sum choose one list. Repeatedly supply half the still
uncovered positions in the whole family. The union of the chosen alphabets
now works for every covered color, permanently. A controlled fraction of the sums have
few uncovered positions, which can be paid for as one extra pair of endpoints.
-/
namespace Green27.Constant.Color
open Finset Real
open scoped Pointwise Classical
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {B X P : Finset G}
  {d m l k N b : ℕ}

private theorem halve_uncovered (hm : Covers B X P d m) {ι : Type u} [DecidableEq ι]
    (x : ι → G) (I : Finset ι) (hx : ∀ i ∈ I, x i ∈ X) (b : ℕ) :
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ Generated R (b*m) ∧
      2^b*(I.filter fun i => ¬ Covered B P R d (x i)).card ≤ I.card := by
  induction b with
  | zero =>
    refine ⟨{0},by simp,by simp,generated_zero _,?_⟩
    rw [pow_zero,one_mul]
    exact card_filter_le _ _
  | succ b ih =>
    obtain ⟨R,hR,hR',hc,hh⟩ := ih
    let J := I.filter fun i => ¬ Covered B P R d (x i)
    obtain ⟨T,hT,hT',ht,hs⟩ := hm ι J x (fun _ hi => hx _ (filter_subset _ _ hi))
    refine ⟨R ∪ T, mem_union_left _ hR, by rw [show -(R ∪ T) = -R ∪ -T by ext; simp, hR',hT'], ?_, ?_⟩
    · rw [Nat.succ_mul]; exact hc.union ht
    have hsub : (I.filter fun i => ¬ Covered B P (R ∪ T) d (x i)) ⊆
        J.filter fun i => ¬ Covered B P T d (x i) := by
      intro i hi
      obtain ⟨hi,h⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hi,fun hu => h (hu.mono subset_union_left)⟩,
        fun hv => h (hv.mono subset_union_right)⟩
    rw [pow_succ,mul_assoc]
    apply le_trans _ hh
    apply Nat.mul_le_mul_left
    have := card_filter_add_card_filter_not (s:=J) fun i => Covered B P T d (x i)
    change _ ≤ J.card
    have := card_le_card hsub
    omega

theorem Covers.preselect {q : ℕ} (Y : Finset G) (hm : Covers B X P d m) (hb : 0 ∈ B)
    (hx : X ⊆ B-B) (hk : 0 < k) (hlen : (q+1)*N ≤ q*(2^b*k)) :
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ Generated R (b*m) ∧
    ∃ C : Finset G, 0 ∈ C ∧ C ⊆ B-B ∧
      (∀ y ∈ C, y = 0 ∨ Covered B P R d y) ∧
      (N • X + Y).card ≤ (q+1)*((N • C + Y).card * (k • B).card^2) := by
  let Z := N • X + Y
  choose u hu v hv heq using (fun z : Z => mem_add.mp z.2)
  choose a ha using (fun z : Z => mem_nsmul.mp (hu z))
  let x := fun (z : Z) (i : Fin N) => (a z i).val
  obtain ⟨R,hR,hr,hs,h⟩ := halve_uncovered hm (fun w : (Σ _ : Z, Fin N) => x w.1 w.2)
    (univ.sigma fun _ => univ) (fun w _ => (a w.1 w.2).property) b
  let C := insert 0 (X.filter fun y => Covered B P R d y)
  have h0 : 0 ∈ C := mem_insert_self _ _
  have hB : 0 ∈ B-B := by simpa using sub_mem_sub hb hb
  refine ⟨R,hR,hr,hs,C,h0,insert_subset hB ((filter_subset _ _).trans hx),?_,?_⟩
  · intro y hy
    exact (mem_insert.mp hy).imp id (fun h => (mem_filter.mp h).2)
  let I := fun z => univ.filter fun i => ¬ Covered B P R d (x z i)
  rw [filter_sigma,card_sigma,card_sigma] at h
  simp only [card_univ,Fintype.card_fin,sum_const,smul_eq_mul] at h
  change 2^b*(∑ z, (I z).card) ≤ Fintype.card Z*N at h
  let F := univ.filter fun z => (I z).card ≤ k
  let V := univ \ F
  have hsmall : V.card*k ≤ ∑ z, (I z).card := by
    calc
      _ = ∑ _z ∈ V, k := by simp
      _ ≤ ∑ z ∈ V, (I z).card :=
        sum_le_sum fun z hz => le_of_not_ge fun hl =>
          (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,hl⟩)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hhalf : Z.card ≤ (q+1)*F.card := by
    have hle : (2^b*k)*((q+1)*V.card) ≤ (2^b*k)*(q*Fintype.card Z) := calc
      _ = (q+1)*(2^b*(V.card*k)) := by ring
      _ ≤ (q+1)*(Fintype.card Z*N) := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hsmall).trans h)
      _ = ((q+1)*N)*Fintype.card Z := by ring
      _ ≤ (q*(2^b*k))*Fintype.card Z := Nat.mul_le_mul_right _ hlen
      _ = _ := by ring
    have hv' := Nat.le_of_mul_le_mul_left hle (by positivity)
    have hh : V.card+F.card = Fintype.card Z := by
      rw [← card_univ]
      exact card_sdiff_add_card_eq_card (subset_univ _)
    rw [← hh,mul_add,Nat.succ_mul] at hv'
    rw [← Fintype.card_coe,← hh,Nat.succ_mul]
    omega
  have hsub : F.image Subtype.val ⊆ N • C + Y + k • (B-B) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have he : (∑ i, x z i) = u z := by simpa only [List.sum_ofFn] using ha z
    rw [← heq z,← he,← sum_sdiff (subset_univ (I z)),add_right_comm _ _ (v z)]
    apply add_mem_add
    · refine add_mem_add ?_ (hv z)
      have hs' : (univ \ I z).card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
      apply nsmul_subset_nsmul (Subset.refl _) h0 hs' (total_mem ?_)
      intro i hi
      have hh : Covered B P R d (x z i) :=
        Classical.byContradiction fun hh => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hh⟩)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(a z i).property,hh⟩)
    · exact nsmul_subset_nsmul (Subset.refl _) hB (mem_filter.mp hz).2
        (total_mem fun i _ => hx (a z i).property)
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective,nsmul_sub] at hcard
  rw [sq]
  exact hhalf.trans (Nat.mul_le_mul_left _
    (hcard.trans (card_add_le.trans (Nat.mul_le_mul_left _ card_sub_le))))

/-- The number of batches b controls the alphabet size. Independently, l
controls the number of cancellation rounds with a fixed supply. -/
theorem Covers.fixed_count (hm : Covers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hd' : d ≤ B.card) (hc : B.card ≤ k*d) (hk : 0 < k)
    (hx : X ⊆ B-B) (hz : 0 ∈ X) (hlen : 2*N ≤ 2^b*k)
    (hl : 2*rate 0^l*N ≤ 8^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ (R.erase 0).card ≤ b*m ∧
      E X N ≤ (((l:ℝ)+1)*(l+2)+2) * E B k + E P (load l N) + E R (5*load l N) + 2*log 2 := by
  obtain ⟨R,hR,hR',hr,C,h0,hsub,hs,h⟩ := hm.preselect (q:=1) 0 hb hx hk (by simpa using hlen : (1+1)*N ≤ 1*(2^b*k))
  rw [add_zero,add_zero,show (1:ℕ)+1=2 by rfl] at h
  have hz' : 0 ∈ P + 5 • R := by simpa using add_mem_add hP (zero_mem_nsmul (n:=5) hR)
  have hf : Offers B C (P+5 • R) d 0 := by
    apply Offers.fixed
    intro y hy
    rcases hs y hy with rfl | hy'
    · exact Supply.loops hd' hz'
    · exact hy'.supply hR hd'
  obtain ⟨S,hS,hs',he⟩ := hf.card_rate (by rw [neg_add,hp,← neg_nsmul,hR'])
    hz' hb hd hc hk hsub hl
  have he' := count_log hb hz' hS h0 he
  have hzero : S = {0} := by
    rw [← insert_erase hS,card_eq_zero.mp (show (S.erase 0).card = 0 by omega)]
    simp
  rw [hzero,zero_E,add_zero] at he'
  have heP : E (P+5 • R) (load l N) ≤ E P (load l N)+E R (5*load l N) := by
    unfold E
    rw [nsmul_add,← mul_nsmul]
    exact log_add _ _
  have hc' : 0 < ((N • C).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,h0⟩))
  have hb' : 0 < ((k • B).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hb⟩))
  have hh := log_le_log (Nat.cast_pos.mpr (card_pos.mpr (Nonempty.nsmul ⟨0,hz⟩))) (Nat.cast_le.mpr h)
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,Nat.cast_pow,
    log_mul (by norm_num) (mul_pos hc' (pow_pos hb' 2)).ne',
    log_mul hc'.ne' (pow_pos hb' 2).ne',log_pow] at hh
  rw [Nat.cast_ofNat] at hh
  refine ⟨R,hR,hR',hr.card,?_⟩
  unfold E at *
  linarith only [hh,he',heP]

end
end Green27.Constant.Color
