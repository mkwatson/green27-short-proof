import HFold.Reduce

open Finset Green27 Real
open scoped Pointwise
namespace HFold

variable {G : Type} [AddCommGroup G] [DecidableEq G] {h L : ℕ}

lemma K_bounds (n : ℕ) (hn : 0 < n) : n ≤ (K n)^2 ∧ (K n)^2 ≤ 4*n := by
  have h₁ := pow_le_pow_left₀ (sqrt_nonneg (n:ℝ)) (Nat.le_ceil (√(n:ℝ))) 2
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (K n)) (K_le hn) 2
  rw [sq_sqrt (Nat.cast_nonneg _)] at h₁
  rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)] at h₂
  norm_num at h₂
  exact ⟨by unfold K; exact_mod_cast h₁,by exact_mod_cast h₂⟩

def blockCost (h : ℕ) := 8^h * tableCost h

lemma block_links {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hh : 2 ≤ h) (hl : LinkBound h (blockCost h) L)
    (A : Finset G) (hu : Table.Exits A h (K A.card))
    (b : G → ι) (x : ι → G)
    (hb : ∀ j, ∃ a ∈ A, b a = j)
    (hm : 2*K A.card + 4*h < Fintype.card ι)
    (F : Finset G) (hf : Closed F) (hoff : ∀ a ∈ A, a - x (b a) ∈ F) :
    Links x univ ((2*h*2^h) • F) (K (Fintype.card ι)) L := by
  classical
  let n := A.card
  let m := Fintype.card ι
  let K₀ := K n
  let k := K m
  let big := univ.filter fun j => K₀ ≤ (A.filter fun a => b a = j).card
  let M := bigᶜ
  have nz : 0 < n := by
    obtain ⟨a,ha,_⟩ := hb (Classical.arbitrary ι)
    exact card_pos.mpr ⟨a,ha⟩
  have hbig : big.card ≤ K₀ := by
    apply Nat.le_of_mul_le_mul_right _ (K_pos nz)
    calc
      _ = ∑ _j ∈ big, K₀ := by simp [K₀]
      _ ≤ ∑ j ∈ big, (A.filter fun a => b a = j).card := sum_le_sum fun _ hj => (mem_filter.mp hj).2
      _ ≤ n := by rw [sum_card_fiberwise_eq_card_filter]; exact card_filter_le .. 
      _ ≤ K₀ * K₀ := by rw [← sq]; exact (K_bounds n nz).1
  have hm' : 2*K₀ + 4*h < m := hm
  have mc : M.card = m - big.card := card_compl big
  have hM : 2*h ≤ M.card := by omega
  have hsmall (j) (hj : j ∈ M) : (A.filter fun a => b a = j).card < K A.card :=
    lt_of_not_ge fun e => mem_compl.mp hj (mem_filter.mpr ⟨mem_univ _,e⟩)
  obtain ⟨T,Y,_,rows,_,r,hr,den⟩ :=
    Table.dense_blocks A hu hh b x M hM (fun j _ => hb j) hsmall F hf.1 hf.2 hoff
  obtain ⟨hr,hr'⟩ := mem_Icc.mp hr
  have hk := K_bounds m Fintype.card_pos
  apply hl ι G x univ _ _ r (K_pos Fintype.card_pos) hk.1 hr hr' (hf.mul _)
  refine ⟨T.filter (fun J => J.card = r),?_,?_⟩
  · have cmp : k^2 ≤ 8*M.card := by change (K m)^2 ≤ _; omega
    apply (Nat.pow_le_pow_left cmp r).trans
    rw [mul_pow,blockCost,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hr') den
  · intro I hi
    obtain ⟨hi,sz⟩ := mem_filter.mp hi
    obtain ⟨_,_,_,hs,disj,err⟩ := rows ⟨I,hi⟩
    refine ⟨subset_univ _,sz,Y ⟨I,hi⟩,hs.trans sz,?_,err⟩
    intro eq
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < I.card by omega)
    exact disj a ha (by rw [eq]; exact ha)

def factor (h L : ℕ) := 1 + L*(2*h*2^h)

lemma merge_step (hh : 2 ≤ h) (hL : 0 < L) (hl : LinkBound h (blockCost h) L)
    (A : Finset G) (hu : Table.Exits A h (K A.card))
    (b : G → G) (hm : 2*K A.card + 4*h < (A.image b).card)
    (F : Finset G) (hf : Closed F) (hoff : ∀ a ∈ A, a - b a ∈ F) :
    ∃ (c : G → G) (U : Finset G), Closed U ∧
      U.card ≤ L*K (A.image b).card ∧
      (A.image b).card + 4*L*(A.image c).card ≤ 4*L*(A.image b).card ∧
      ∀ a ∈ A, a - c a ∈ factor h L • (F ∪ U) := by
  classical
  let P := A.image b
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < P.card from lt_of_le_of_lt (Nat.zero_le _) hm)
  letI : Nonempty (↥P) := ⟨⟨z,hz⟩⟩
  let g (a : G) : P := if ha : a ∈ A then ⟨b a,mem_image_of_mem _ ha⟩ else ⟨z,hz⟩
  have eg (a) (ha : a ∈ A) : (g a).val = b a := by simp [g,ha]
  have onto (j : P) : ∃ a ∈ A, g a = j := by
    obtain ⟨a,ha,e⟩ := mem_image.mp j.property
    exact ⟨a,ha,Subtype.ext ((eg a ha).trans e)⟩
  obtain ⟨U,S,hU,us,_,ms,links⟩ := block_links hh hl A hu g Subtype.val onto
    (by rw [Fintype.card_coe]; exact hm) F hf (fun a ha => by rw [eg a ha]; exact hoff a ha)
  rw [Fintype.card_coe] at us ms
  choose! f hn move using links
  obtain ⟨T,ts,st,miss⟩ := cut S f hn
  let next (i : P) := if i ∈ T then f i else i
  let c (a) := (next (g a)).val
  refine ⟨c,U,hU,us,?_,?_⟩
  · have sub : A.image c ⊆ (Tᶜ).image Subtype.val := by
      intro d hd
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
      refine mem_image_of_mem _ (mem_compl.mpr ?_)
      unfold next
      split
      · exact miss _ ‹_›
      · assumption
    have le := (card_le_card sub).trans card_image_le
    rw [card_compl,Fintype.card_coe] at le
    have hT := card_le_univ T
    rw [Fintype.card_coe] at hT
    have count := (K_bounds P.card (card_pos.mpr ⟨z,hz⟩)).1.trans ms
    change P.card + 4*L*(A.image c).card ≤ 4*L*P.card
    have h' : (A.image c).card + T.card ≤ P.card := by omega
    nlinarith only [count,Nat.mul_le_mul_left L st,Nat.mul_le_mul_left (4*L) h']
  · intro a ha
    let B := F ∪ U
    have zB : 0 ∈ B := mem_union_left _ hf.1
    have hfirst : a - (g a).val ∈ B := mem_union_left _ (by rw [eg a ha]; exact hoff a ha)
    have lift : (2*h*2^h) • F ∪ U ⊆ (2*h*2^h) • B :=
      union_subset (nsmul_subset_nsmul_left subset_union_left)
        (subset_union_right.trans (one_in zB (Nat.one_le_iff_ne_zero.mpr (by positivity))))
    have hdiff : (g a).val - c a ∈ (L*(2*h*2^h)) • B := by
      unfold c next
      split
      · rw [mul_smul]
        exact nsmul_subset_nsmul_left lift (move _ (ts ‹_›))
      · rw [sub_self]; exact zero_mem_nsmul zB
    rw [factor,add_nsmul,one_nsmul]
    convert add_mem_add hfirst hdiff using 1
    abel

end HFold
