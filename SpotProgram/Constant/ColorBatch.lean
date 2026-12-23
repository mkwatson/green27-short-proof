module

public import SpotProgram.Constant.ColorLists
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-!
# Cancelling a family of chosen representations together

At each step a common set of marks need work on only half the live
positions in aggregate. After all rounds at least half the distinct
target sums have a short list left. This is only incidence counting.
-/

namespace Green27.Constant.Color
open Finset
open scoped Pointwise Classical
noncomputable section
universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] {A B X P : Finset G}
    {d k m N l : ℕ}

/-- Every list of colors admits a common auxiliary alphabet which
gives the required supply to at least half its entries. -/
def Offers (B X P : Finset G) (d m : ℕ) : Prop :=
  ∀ (ι : Type u) [DecidableEq ι] (I : Finset ι) (x : ι → G), (∀ i ∈ I, x i ∈ X) →
    ∃ R : Finset G, 0 ∈ R ∧ -R = R ∧ (R.erase 0).card ≤ m ∧
      I.card ≤ 2*(I.filter (fun i => Supply B (P + 5 • R) d (x i))).card

theorem Offers.fixed (h : ∀ x ∈ X, Supply B P d x) : Offers B X P d 0 := by
  intro ι _ I x hx
  have hz : 0 ∈ (5:ℕ) • ({0} : Finset G) := zero_mem_nsmul (by simp)
  refine ⟨{0},by simp,by simp,by simp,?_⟩
  have hh (i) (hi : i ∈ I) : Supply B (P + 5 • ({0} : Finset G)) d (x i) :=
    (h _ (hx _ hi)).mono (fun _ h' => by simpa using add_mem_add h' hz)
  rw [filter_true_of_mem hh]
  omega

variable {Z : Type u} [Fintype Z]
  {x : Z → Fin N → G} {I : Z → Finset (Fin N)} {w : Z → Fin N → ℕ}

/-- A zero auxiliary budget forces the same supply on every singleton.
This doubles the guaranteed fraction of positions that disappear. -/
def rate (m : ℕ) : ℕ := if m = 0 then 6 else 7

lemma rate_le (m : ℕ) : rate m ≤ 7 := by unfold rate; split <;> decide

lemma Offers.singleton (hm : Offers B X P d 0) {g : G} (hg : g ∈ X)
    {R : Finset G} (hr : 0 ∈ R) : Supply B (P + 5 • R) d g := by
  obtain ⟨S,hS,_,hs,h⟩ := hm G {g} id (by simpa)
  have hsub : S ⊆ R := by
    rw [← insert_erase hS,card_eq_zero.mp (show (S.erase 0).card = 0 by omega)]
    simpa using hr
  have he : Supply B (P + 5 • S) d g := by
    let T := ({g} : Finset G).filter (fun y => Supply B (P+5 • S) d y)
    change ({g} : Finset G).card ≤ 2*T.card at h
    rw [card_singleton] at h
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨hy,hs'⟩ := mem_filter.mp hy
    rwa [← mem_singleton.mp hy]
  exact he.mono (add_subset_add (Subset.refl _) (nsmul_subset_nsmul_left hsub))

private theorem batch (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d)
    (hx : ∀ z i, x z i ∈ X) (hw : ∀ z, ∀ i ∈ I z, w z i < l) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ m ∧
      ∃ (U : Z → Finset (Fin N)) (v : Z → Fin N → ℕ),
        8*(∑ z, (U z).card) ≤ rate m*(∑ z, (I z).card) ∧
        (∀ z, U z ⊆ I z) ∧ (∀ z, ∀ i ∈ U z, v z i < l+1) ∧
        ∀ z, ∃ b ∈ boxes (k • (B-B)) l, ∃ e ∈ (2^l*N) • (P + 5 • R),
          e ∈ (2*((I z).card - (U z).card)) • tags l (P + 5 • R) ∧
          value (x z) (w z) (I z) = value (x z) (v z) (U z) + b + e := by
  obtain ⟨R,hr,hn,hrc,hs⟩ := hm _ (univ.sigma I) (fun i => x i.1 i.2) (fun _ _ => hx _ _)
  rw [filter_sigma,card_sigma,card_sigma] at hs
  let J := fun z => (I z).filter (fun i => Supply B (P+5 • R) d (x z i))
  change (∑ z, (I z).card) ≤ 2*(∑ z, (J z).card) at hs
  have hs' : -(P + 5 • R) = P + 5 • R := by rw [neg_add,hp,← neg_nsmul,hn]
  have hz : 0 ∈ P + 5 • R := by simpa using add_mem_add hP (zero_mem_nsmul (n:=5) hr)
  choose U hU hc v hv b hb' e he htag heq using (fun z =>
    one_list hs' hz hb hd hk (J:=J z) (x:=x z) (fun _ h => (mem_filter.mp h).2)
      (filter_subset _ _) (hw z))
  refine ⟨R,hr,hrc,U,v,?_,hU,hv,fun z => ⟨b z,hb' z,e z,?_,htag z,heq z⟩⟩
  · have h := sum_le_sum (s:=univ) (fun z _ => hc z)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h
    by_cases hm0 : m = 0
    · subst m
      have hJ (z : Z) : J z = I z :=
        filter_true_of_mem (fun i _ => hm.singleton (hx z i) hr)
      simp only [hJ] at h
      rw [show rate 0 = 6 by rfl]
      omega
    · simp only [rate, hm0, ite_false]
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

/-- Round i can use only the first i weight classes. -/
def endpointSums (B : Finset G) : ℕ → Finset G
  | 0 => {0}
  | i+1 => endpointSums B i + boxes B (i+1)

theorem endpoint_card (B : Finset G) (k i : ℕ) :
    (endpointSums (k • (B-B)) i).card ≤ (k • B).card ^ (i*(i+1)) := by
  induction i with
  | zero => simp [endpointSums]
  | succ i ih =>
    have hb : (k • (B-B)).card ≤ (k • B).card^2 := by
      rw [nsmul_sub,sq]
      exact card_sub_le
    rw [endpointSums]
    refine card_add_le.trans ((Nat.mul_le_mul ih
      ((boxes_card _ _).trans (Nat.pow_le_pow_left hb _))).trans ?_)
    rw [← pow_mul,← pow_add,show i*(i+1)+2*(i+1) = (i+1)*(i+1+1) by ring]

theorem batches (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d)
    (hx : ∀ z i, x z i ∈ X) (l : ℕ) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      ∃ (U : Z → Finset (Fin N)) (v : Z → Fin N → ℕ),
        8^l*(∑ z, (U z).card) ≤ rate m^l*(Fintype.card Z*N) ∧
        (∀ z, ∀ i ∈ U z, v z i < l+1) ∧
        ∀ z, ∃ b ∈ endpointSums (k • (B-B)) l, ∃ e ∈ load l N • (P + 5 • R),
          e ∈ (2*(N - (U z).card)) • tags l (P + 5 • R) ∧
          (∑ i, x z i) = value (x z) (v z) (U z) + b + e := by
  induction l with
  | zero =>
    refine ⟨{0},by simp,by simp,fun _ => univ,fun _ _ => 0,by simp,by simp,?_⟩
    intro z
    exact ⟨0,by simp [endpointSums],0,by simp [load],by simp,by simp [value]⟩
  | succ l ih =>
    obtain ⟨R,hR,hR',I,w,hi,hw,h⟩ := ih
    obtain ⟨S,hS,hS',U,v,hu,hsub,hv,h'⟩ := batch hm hp hP hb hd hk hx hw
    refine ⟨R ∪ S,mem_union_left _ hR,?_,U,v,?_,hv,?_⟩
    · rw [erase_union_distrib,Nat.succ_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hR' hS')
    · rw [pow_succ,pow_succ]
      calc
        _ = 8^l * (8 * ∑ z, (U z).card) := by ring
        _ ≤ 8^l * (rate m * ∑ z, (I z).card) := Nat.mul_le_mul_left _ hu
        _ = rate m * (8^l * ∑ z, (I z).card) := by ring
        _ ≤ rate m * (rate m^l * (Fintype.card Z*N)) := Nat.mul_le_mul_left _ hi
        _ = _ := by ring
    · intro z
      obtain ⟨b,hb',e,he,he',eq⟩ := h z
      obtain ⟨a,ha,f,hf,hf',eq'⟩ := h' z
      refine ⟨b+a,?_,e+f,?_,?_,by rw [eq,eq']; abel⟩
      · rw [endpointSums]
        exact add_mem_add hb' ha
      · rw [load_succ,add_nsmul]
        exact add_mem_add (nsmul_subset_nsmul_left (add_subset_add (Subset.refl P)
          (nsmul_subset_nsmul_left subset_union_left)) he)
          (nsmul_subset_nsmul_left (add_subset_add (Subset.refl P)
          (nsmul_subset_nsmul_left subset_union_right)) hf)
      · have hI : (I z).card ≤ N := (card_le_univ _).trans_eq (Fintype.card_fin _)
        have hU' : (U z).card ≤ (I z).card := by
          -- The one-list operation never creates a live position.
          exact card_le_card (hsub z)
        rw [show 2*(N-(U z).card) = 2*(N-(I z).card)+2*((I z).card-(U z).card)
          by omega,add_nsmul]
        exact add_mem_add
          (nsmul_subset_nsmul_left (tags_mono (Nat.le_succ _) (add_subset_add (Subset.refl _)
            (nsmul_subset_nsmul_left subset_union_left))) he')
          (nsmul_subset_nsmul_left (tags_mono le_rfl (add_subset_add (Subset.refl _)
            (nsmul_subset_nsmul_left subset_union_right))) hf')


private theorem at_least_half {m : ℕ} {Z : Type u} [Fintype Z] {f : Z → ℕ} (hk : 0 < k)
    (hf : 8^l*(∑ z, f z) ≤ rate m^l*(Fintype.card Z*N))
    (hl : 2*rate m^l*N ≤ 8^l*k) :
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
      _ ≤ 2*(rate m^l*(Fintype.card Z*N)) :=
        Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hsum).trans hf)
      _ = (2*rate m^l*N)*Fintype.card Z := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hl
  have := Nat.le_of_mul_le_mul_left hh (by positivity)
  have hcard : V.card + U.card = Fintype.card Z := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  change Fintype.card Z ≤ 2*U.card
  omega

/-- Keep an arbitrary additional summand set Y inside the error term.
Thus errors common to many coefficient classes need only be counted once. -/
private theorem Offers.control (Y : Finset G) (V : Finset G → Finset G)
    (hV : ∀ R : Finset G, ∀ e ∈ load l N • (P + 5 • R), e ∈ (2*N) • tags l (P + 5 • R) → e ∈ V R) (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d) (hk' : 0 < k)
    (hx : X ⊆ B-B) (hl : 2*rate m^l*N ≤ 8^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      (N • X + Y).card ≤ 2 * ((k • B).card ^ ((l+1)*(l+2)) * (V R + Y).card) := by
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
  let C := endpointSums (k • (B-B)) (l+1)
  have hsub : F.image Subtype.val ⊆ C + (V R + Y) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hv' := finish_value (by simpa using sub_mem_sub hb hb : 0 ∈ B-B)
      (x:=x z) (fun i _ => hx (a z i).property) (mem_filter.mp hz).2 (hv z)
    obtain ⟨b,hb',f,he,he',eq⟩ := h z
    have heq : (∑ i, x z i) = p z := by simpa only [List.sum_ofFn] using ha z
    rw [← e z,← heq,eq,add_comm (value _ _ _),add_assoc (b + _)]
    have hf := hV R f he (nsmul_subset_nsmul (Subset.refl _) (tags_zero _ _)
      (Nat.mul_le_mul_left 2 (Nat.sub_le _ _)) he')
    unfold C
    rw [endpointSums]
    exact add_mem_add (add_mem_add hb' hv') (add_mem_add hf (hy' z))
  have hc : C.card ≤ (k • B).card ^ ((l+1)*(l+2)) := endpoint_card _ _ _
  refine ⟨R,hR,hmR,hF.trans (Nat.mul_le_mul_left _ ?_)⟩
  have hh := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective] at hh
  exact hh.trans (card_add_le.trans (Nat.mul_le_mul_right _ hc))

theorem Offers.card_add (Y : Finset G) (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d) (hk' : 0 < k)
    (hx : X ⊆ B-B) (hl : 2*rate m^l*N ≤ 8^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      (N • X + Y).card ≤ 2 * ((k • B).card ^ ((l+1)*(l+2)) *
        ((load l N • P + Y).card * ((5*load l N) • R).card)) := by
  obtain ⟨R,hR,hr,h⟩ := hm.control Y (fun R => load l N • (P + 5 • R))
    (fun _ _ he _ => he) hp hP hb hd hk hk' hx hl
  rw [smul_add,← mul_nsmul R,add_right_comm (load l N • P)] at h
  exact ⟨R,hR,hr,h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_add_le))⟩

/-- Record each coefficient class as part of the auxiliary letter. There
are at most twice as many errors as original positions. -/
theorem Offers.tagged (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d) (hk' : 0 < k)
    (hx : X ⊆ B-B) (hl : 2*7^l*N ≤ 8^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      (N • X).card ≤ 2 * ((k • B).card ^ ((l+1)*(l+2)) *
        (((2^(l+1)*N) • P).card * ((10*N) • tags l R).card)) := by
  let V := fun R : Finset G => (2*N) • ((2^l : ℕ) • P + 5 • tags l R)
  have hV (R : Finset G) : tags l (P + 5 • R) ⊆ (2^l : ℕ) • P + 5 • tags l R := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · simpa using add_mem_add (zero_mem_nsmul (n:=2^l) hP)
        (zero_mem_nsmul (n:=5) (tags_zero l R))
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨p,hp',r,hr,rfl⟩ := mem_add.mp hw
    rw [smul_add]
    exact add_mem_add (nsmul_subset_nsmul (Subset.refl _) hP
      (Nat.pow_le_pow_right (by decide) (mem_range.mp hi).le) (nsmul_mem_nsmul hp'))
      (tags_sum (mem_range.mp hi) hr)
  obtain ⟨R,hR,hr,h⟩ := hm.control 0 V (fun R _ _ he => nsmul_subset_nsmul_left (hV R) he)
    hp hP hb hd hk hk' hx ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rate_le m) l))).trans hl)
  simp only [V,add_zero,nsmul_add,← mul_nsmul,show 2^l*(2*N) = 2^(l+1)*N by ring,
    show 5*(2*N) = 10*N by ring] at h
  exact ⟨R,hR,hr,h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ card_add_le))⟩

/-- The version without an additional summand. -/
theorem Offers.card_rate (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d) (hk' : 0 < k)
    (hx : X ⊆ B-B) (hl : 2*rate m^l*N ≤ 8^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      (N • X).card ≤ 2 * ((k • B).card ^ ((l+1)*(l+2)) *
        ((load l N • P).card * ((5*load l N) • R).card)) := by
  simpa using hm.card_add 0 hp hP hb hd hk hk' hx hl

theorem Offers.card (hm : Offers B X P d m) (hp : -P = P) (hP : 0 ∈ P)
    (hb : 0 ∈ B) (hd : 0 < d) (hk : B.card ≤ k*d) (hk' : 0 < k)
    (hx : X ⊆ B-B) (hl : 2*7^l*N ≤ 8^l*k) :
    ∃ R : Finset G, 0 ∈ R ∧ (R.erase 0).card ≤ l*m ∧
      (N • X).card ≤ 2 * ((k • B).card ^ ((l+1)*(l+2)) *
        ((load l N • P).card * ((5*load l N) • R).card)) :=
  hm.card_rate hp hP hb hd hk hk' hx ((Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (rate_le m) l))).trans hl)

end
end Green27.Constant.Color
