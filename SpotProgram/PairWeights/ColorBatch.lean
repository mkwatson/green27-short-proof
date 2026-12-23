module

public import SpotProgram.PairWeights.Coefficients
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Cancelling a family of chosen representations together

At each step a common set of marks need work on only half the live
positions in aggregate. After all rounds at least half the distinct
target sums have a short list left. This is only incidence counting.
-/

namespace Green27.PairWeights.Color
open Finset
open scoped Pointwise Classical
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A B X P : Finset G}
    {d k m N l : ℕ}

/-- Every list of displacements admits a common auxiliary alphabet which
gives the required supply to at least half its entries. -/
def Offers (B X P : Finset G) (d m : ℕ) : Prop :=
  ∀ (ι : Type u) [DecidableEq ι] (I : Finset ι) (x : ι → G), (∀ i ∈ I, x i ∈ X) →
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ (R.erase 0).card ≤ m ∧
      I.card ≤ 2*(I.filter (fun i => Supply B (P + 8 • R) d (x i))).card

theorem Offers.fixed (h : ∀ x ∈ X, Supply B P d x) : Offers B X P d 0 := by
  intro ι _ I x hx
  have hz : 0 ∈ (8:ℕ) • ({0} : Finset G) := zero_mem_nsmul (by simp)
  refine ⟨{0},by simp,by simp,by simp,?_⟩
  have hh (i) (hi : i ∈ I) : Supply B (P + 8 • ({0} : Finset G)) d (x i) :=
    (h _ (hx _ hi)).mono (fun _ h' => by simpa using add_mem_add h' hz)
  rw [filter_true_of_mem hh]
  omega

variable {Z : Type u} [Fintype Z]
  {x : Z → Fin N → G} {I : Z → Finset (Fin N)} {w : Z → Fin N → ℕ}

private theorem batch (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d)
    (hx : ∀ z i, x z i ∈ X) (hw : ∀ z, ∀ i ∈ I z, w z i < l) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ m ∧
      ∃ (U : Z → Finset (Fin N)) (v : Z → Fin N → ℕ),
        8*(∑ z, (U z).card) ≤ 7*(∑ z, (I z).card) ∧
        (∀ z, ∀ i ∈ U z, v z i < l+1) ∧
        ∀ z, ∃ b ∈ boxes (k • (B-B)) l, ∃ e ∈ (2^l*N) • (P + 8 • R),
          value (x z) (w z) (I z) = value (x z) (v z) (U z) + b + e := by
  obtain ⟨R,hr,hn,hrc,hs⟩ := hm _ (univ.sigma I) (fun i => x i.1 i.2) (fun _ _ => hx _ _)
  rw [filter_sigma,card_sigma,card_sigma] at hs
  let J := fun z => (I z).filter (fun i => Supply B (P+8 • R) d (x z i))
  change (∑ z, (I z).card) ≤ 2*(∑ z, (J z).card) at hs
  have hs' : -(P + 8 • R) = P + 8 • R := by rw [neg_add,hp,← neg_nsmul,hn]
  have hz : 0 ∈ P + 8 • R := by simpa using add_mem_add hP (zero_mem_nsmul (n:=8) hr)
  choose U _hu hc v hv b hb' e he heq using (fun z =>
    one_list hs' hz hb hd hk (J:=J z) (x:=x z) (fun _ h => (mem_filter.mp h).2)
      (filter_subset _ _) (hw z))
  refine ⟨R,hr,hrc,U,v,?_,hv,fun z => ⟨b z,hb' z,e z,?_,heq z⟩⟩
  · have h := sum_le_sum (s:=univ) (fun z _ => hc z)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h
    omega
  · apply nsmul_subset_nsmul (Subset.refl _) hz _ (he z)
    exact Nat.mul_le_mul_left _ ((card_le_univ _).trans_eq (Fintype.card_fin _))

def load (l N : ℕ) : ℕ := (2^(l+1)-2)*N

private theorem load_succ (l N : ℕ) : load (l+1) N = load l N + 2^(l+1)*N := by
  have h : 2 ≤ 2^(l+1) := by
    rw [pow_succ]
    have : 0 < 2^l := by positivity
    omega
  unfold load
  rw [← Nat.add_mul,pow_succ (2:ℕ) (l+1)]
  congr 1
  omega

theorem batches (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d)
    (hx : ∀ z i, x z i ∈ X) (l : ℕ) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      ∃ (U : Z → Finset (Fin N)) (v : Z → Fin N → ℕ),
        8^l*(∑ z, (U z).card) ≤ 7^l*(Fintype.card Z*N) ∧
        (∀ z, ∀ i ∈ U z, v z i < l+1) ∧
        ∀ z, ∃ b ∈ l • boxes (k • (B-B)) (l+1), ∃ e ∈ load l N • (P + 8 • R),
          (∑ i, x z i) = value (x z) (v z) (U z) + b + e := by
  induction l with
  | zero =>
    refine ⟨{0},by simp,by simp,fun _ => univ,fun _ _ => 0,by simp,by simp,?_⟩
    intro z
    exact ⟨0,by simp,0,by simp [load],by simp [value]⟩
  | succ l ih =>
    obtain ⟨R,hR,hR',I,w,hi,hw,h⟩ := ih
    obtain ⟨S,hS,hS',U,v,hu,hv,h'⟩ := batch hm hp hP hb hd hk hx hw
    have h0 : 0 ∈ B-B := by simpa using sub_mem_sub hb hb
    have ho : boxes (k • (B-B)) (l+1) ⊆ boxes (k • (B-B)) (l+1+1) :=
      boxes_mono (zero_mem_nsmul h0)
    refine ⟨R ∪ S,mem_union_left _ hR,?_,U,v,?_,hv,?_⟩
    · rw [erase_union_distrib,Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hR' hS')
    · rw [pow_succ,pow_succ]
      calc
        _ = 8^l * (8 * ∑ z, (U z).card) := by ring
        _ ≤ 8^l * (7 * ∑ z, (I z).card) := Nat.mul_le_mul_left _ hu
        _ = 7 * (8^l * ∑ z, (I z).card) := by ring
        _ ≤ 7 * (7^l * (Fintype.card Z*N)) := Nat.mul_le_mul_left _ hi
        _ = _ := by ring
    · intro z
      obtain ⟨b,hb',e,he,eq⟩ := h z
      obtain ⟨a,ha,f,hf,eq'⟩ := h' z
      refine ⟨b+a,?_,e+f,?_,by rw [eq,eq']; abel⟩
      · rw [succ_nsmul]
        exact add_mem_add (nsmul_subset_nsmul_left ho hb') (ho ha)
      · rw [load_succ,add_nsmul]
        exact add_mem_add (nsmul_subset_nsmul_left (add_subset_add (Subset.refl P)
          (nsmul_subset_nsmul_left subset_union_left)) he)
          (nsmul_subset_nsmul_left (add_subset_add (Subset.refl P)
          (nsmul_subset_nsmul_left subset_union_right)) hf)


private theorem at_least_half {Z : Type u} [Fintype Z] {f : Z → ℕ} (hk : 0 < k)
    (hf : 8^l*(∑ z, f z) ≤ 7^l*(Fintype.card Z*N))
    (hl : 2*7^l*N ≤ 8^l*k) :
    Fintype.card Z ≤ 2*(univ.filter fun z => f z ≤ k).card := by
  let U := univ.filter fun z => f z ≤ k
  let V := univ \ U
  have hsum : V.card * k ≤ ∑ z, f z := by
    calc
      _ = ∑ _z ∈ V, k := by simp
      _ ≤ ∑ z ∈ V, f z := by
        apply sum_le_sum
        intro z hz
        exact le_of_not_ge fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,h⟩)
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have hh : (8^l*k)*(2*V.card) ≤ (8^l*k)*Fintype.card Z := by
    calc
      _ = 2*(8^l*(V.card*k)) := by ring
      _ ≤ 2*(7^l*(Fintype.card Z*N)) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hsum).trans hf)
      _ = (2*7^l*N)*Fintype.card Z := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  have := Nat.le_of_mul_le_mul_left hh (by positivity)
  have hcard : V.card + U.card = Fintype.card Z := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  change Fintype.card Z ≤ 2*U.card
  omega

/-- Keep an arbitrary additional summand set Y inside the error term.
Thus errors common to many coefficient classes need only be counted once. -/
theorem Offers.card_add (Y : Finset G) (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d) (hk' : 0 < k)
    (hx : X ⊆ B-B) (hl : 2*7^l*N ≤ 8^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      (N • X + Y).card ≤ 2 * ((k • B).card ^ (2*(l+1)^2) *
        ((load l N • P + Y).card * ((8*load l N) • R).card)) := by
  let Z := N • X + Y
  choose p hp' y hy' e using (fun z : Z => mem_add.mp z.2)
  choose a ha using (fun z : Z => mem_nsmul.mp (hp' z))
  let x := fun (z : Z) (i : Fin N) => (a z i).val
  obtain ⟨R,hR,hmR,U,v,hu,hv,h⟩ :=
    batches hm hp hP hb hd hk (x:=x) (fun z i => (a z i).property) l
  let F := univ.filter fun z => (U z).card ≤ k
  have hF : Z.card ≤ 2*F.card := by
    rw [← Fintype.card_coe]
    exact at_least_half hk' hu hl
  let C := boxes (k • (B-B)) (l+1)
  have hsub : F.image Subtype.val ⊆ (l+1) • C + (load l N • (P + 8 • R) + Y) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hv' := finish_value (by simpa using sub_mem_sub hb hb : 0 ∈ B-B)
      (x:=x z) (fun i _ => hx (a z i).property) (mem_filter.mp hz).2 (hv z)
    obtain ⟨b,hb',f,he,eq⟩ := h z
    have heq : (∑ i, x z i) = p z := by simpa only [List.sum_ofFn] using ha z
    rw [← e z,← heq,eq,succ_nsmul,add_comm (value _ _ _),add_assoc (b + _)]
    exact add_mem_add (add_mem_add hb' hv') (add_mem_add he (hy' z))
  have hc : ((l+1) • C).card ≤ (k • B).card ^ (2*(l+1)^2) := by
    have hb' : (k • (B-B)).card ≤ (k • B).card^2 := by
      rw [nsmul_sub,sq]
      exact card_sub_le
    apply card_nsmul_le.trans
    have hh : C.card ≤ ((k • B).card^2)^(l+1) :=
      (boxes_card _ _).trans (Nat.pow_le_pow_left hb' _)
    refine (Nat.pow_le_pow_left hh _).trans ?_
    rw [← pow_mul,← pow_mul,sq]
  refine ⟨R,hR,hmR,hF.trans (Nat.mul_le_mul_left _ ?_)⟩
  have hh := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective,smul_add,← mul_nsmul R,
    add_right_comm (load l N • P)] at hh
  exact hh.trans (card_add_le.trans (Nat.mul_le_mul hc card_add_le))

/-- The version without an additional summand. -/
theorem Offers.card (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d) (hk' : 0 < k)
    (hx : X ⊆ B-B) (hl : 2*7^l*N ≤ 8^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      (N • X).card ≤ 2 * ((k • B).card ^ (2*(l+1)^2) *
        ((load l N • P).card * ((8*load l N) • R).card)) := by
  simpa using hm.card_add 0 hp hP hb hd hk hk' hx hl

end
end Green27.PairWeights.Color
