import Staircase.ManyRank

/-! Take h independent copies and expand each of the h output letters
against the same positive list, charging the other h-1 as negatives. -/
open Finset Filter
namespace Green27.M4.Trail.ManyFold
noncomputable section
variable {s : Scale} {T : ℕ → GroupTable 0} {h k m : ℕ}

structure Power (E : Expansion s T) (h k : ℕ) where
  F : Frame s T
  N : Type
  [fin : Fintype N]
  [dec : DecidableEq N]
  p : (Fin h × E.P) → F.V
  n : Fin k → Fin h → N → F.V
  x : Fin k → Fin h → F.V
  M : Finset F.V
  size : Fintype.card (Fin h × E.P) = Fintype.card N + 1
  mem : ∀ j t, x j t ∈ M
  full : F.Full p
  minus : ∀ j t, F.Minus (x j t) (n j t)
  eqn : ∀ j t, F.Eqn (x j t) p (n j t)
  indep : ∀ j, F.Full (x j)
  distinct : ∀ i w, Function.Injective (fun j => bag (fun t => F.L i w (x j t)))
  ceiling : ∀ b J, score F.r p b M J ≤ h * E.peak b
  lift : ∀ b (J : Finset E.P), ∃ B : Finset (Fin h × E.P),
    B.card = h * J.card ∧ score F.r p b M B = h * E.points b J

attribute [instance] Power.fin Power.dec

def Power.output {E : Expansion s T} (Q : Power E h k) (j : Fin k) (t : Fin h) :
    Expansion s T where
  F := Q.F
  P := Fin h × E.P
  N := Q.N
  z := Q.x j t
  p := Q.p
  n := Q.n j t
  size := Q.size
  full := Q.full
  minus := Q.minus j t
  eqn := Q.eqn j t

def slice {I : Type} [DecidableEq I] (J : Finset (Fin h × I)) (t : Fin h) :=
  (J.filter fun u => u.1 = t).image Prod.snd

lemma mem_slice {I : Type} [DecidableEq I] {J : Finset (Fin h × I)} {t : Fin h} {v : I} :
    v ∈ slice J t ↔ (t,v) ∈ J := by
  constructor
  · intro hv
    obtain ⟨⟨a,b⟩,hab,hb⟩ := mem_image.mp hv
    obtain ⟨hj,ha⟩ := mem_filter.mp hab
    change a = t at ha
    change b = v at hb
    simpa only [ha,hb] using hj
  · exact fun hv => mem_image.mpr ⟨(t,v),mem_filter.mpr ⟨hv,rfl⟩,rfl⟩

lemma slice_card {I : Type} [DecidableEq I] (J : Finset (Fin h × I)) :
    ∑ t, (slice J t).card = J.card := by
  have c (t) : (slice J t).card = (J.filter fun u => u.1 = t).card := by
    apply card_image_of_injOn
    exact fun u hu v hv e => Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) e
  simp_rw [c]
  exact (card_eq_sum_card_fiberwise (f:=Prod.fst) (fun _ _ => mem_univ _)).symm

variable (E : Expansion s T)

def cp {I : Type} (p : I → E.F.V) (u : Fin h × I) : Vars E h k := a E u.1 (p u.2)

lemma spread_image {I : Type} [DecidableEq I] (p : I → E.F.V) (J : Finset (Fin h × I)) :
    spread E (k:=k) (fun t => (slice J t).image p) = J.image (cp E p) := by
  ext v
  constructor
  · intro hv
    obtain ⟨t,_,hz⟩ := mem_biUnion.mp hv
    obtain ⟨z,hz1,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz1
    exact mem_image.mpr ⟨(t,y),mem_slice.mp hy,rfl⟩
  · intro hv
    obtain ⟨⟨t,y⟩,hy,rfl⟩ := mem_image.mp hv
    exact mem_biUnion.mpr ⟨t,mem_univ _,mem_image_of_mem _ (mem_image_of_mem _ (mem_slice.mpr hy))⟩

def base (h k : ℕ) : Finset (Vars E h k) := univ.image (fun t => a E t E.z)

lemma spread_roots {I : Type} [DecidableEq I] (p : I → E.F.V) (J : Finset (Fin h × I)) :
    spread E (k:=k) (fun t => {E.z} ∪ (slice J t).image p) =
    base E h k ∪ J.image (cp E p) := by
  rw [← spread_image]
  ext v
  simp only [spread,base,mem_biUnion,mem_univ,true_and,image_union,image_singleton,mem_union,
    mem_singleton,mem_image]
  simp only [exists_or, eq_comm]

variable {R : Rank (Vars E h k)}

lemma old_rank (pr : ∀ J, R.H (spread E J) = ∑ t, E.F.r.H (J t))
    (mt : R.H (M E h k) = h) :
    (∀ J : Finset (Fin h × E.P), R.H (J.image (cp E E.p)) = J.card) ∧
    (∀ J : Finset (Fin h × E.N), R.H (M E h k ∪ J.image (cp E E.n)) = h + (J.card:ℝ)) ∧
    ∀ b (J : Finset (Fin h × E.P)), score R (cp E E.p) b (M E h k) J =
      ∑ t, E.points b (slice J t) := by
  have bz : R.H (base E h k) = h := by
    have eq := pr (fun _ => {E.z})
    have ze : spread E (k:=k) (h:=h) (fun _ => {E.z}) = base E h k := by
      ext v
      simp [spread,base,eq_comm]
    rw [ze] at eq
    simpa [E.minus.root E.F] using eq
  have swap (C) := replace R (show base E h k ⊆ M E h k from subset_union_left)
    (bz.trans mt.symm) C
  have val (J : Finset (Fin h × E.P)) :
      R.H (J.image (cp E E.p)) = ∑ t, E.F.r.H ((slice J t).image E.p) := by
    rw [← spread_image,pr]
  refine ⟨?_,?_,?_⟩
  · intro J
    rw [val]
    have p (W : Finset E.P) := E.full W
    simp only [p,← Nat.cast_sum,slice_card]
  · intro J
    rw [← swap,← spread_roots,pr]
    have n (W : Finset E.N) := E.minus W
    simp only [n,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_one,← Nat.cast_sum,slice_card]
  intro b J
  unfold Expansion.points score Rank.info
  rw [mt,val,← swap,← spread_roots,pr]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,E.minus.root E.F,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,← mul_sum,← Nat.cast_sum,slice_card]

abbrev Neg (m : ℕ) := (Fin (m+1) × E.N) ⊕ Fin m

def neg (j : Fin k) (u : Fin (m+1)) : Neg E m → Vars E (m+1) k
  | .inl t => cp E E.n t
  | .inr t => x E j (u.succAbove t)

lemma neg_size (m : ℕ) :
    Fintype.card (Fin (m+1) × E.P) = Fintype.card (Neg E m) + 1 := by
  simp [Neg,Fintype.card_prod,E.size]
  ring

lemma neg_rank {R : Rank (Vars E (m+1) k)}
    (mt : R.H (M E (m+1) k) = ↑(m+1 : ℕ))
    (rt : ∀ j : Fin k, R.H (univ.image (x E j)) = ↑(m+1 : ℕ))
    (old : ∀ J : Finset (Fin (m+1) × E.N),
      R.H (M E (m+1) k ∪ J.image (cp E E.n)) = ↑(m+1 : ℕ) + (J.card:ℝ))
    (j : Fin k) (u : Fin (m+1)) (J : Finset (Neg E m)) :
    R.H ({x E j u} ∪ J.image (neg E j u)) = 1 + (J.card:ℝ) := by
  let A := univ.image (x E (h:=m+1) j)
  have sub : A ⊆ M E (m+1) k := image_subset_iff.mpr fun t _ => out_mem E j t
  let N := (univ : Finset (Fin (m+1) × E.N)).image (cp E (k:=k) E.n)
  have eq : {x E j u} ∪ univ.image (neg E j u) = A ∪ N := by
    ext v
    constructor
    · intro hv
      rcases mem_union.mp hv with hv|hv
      · rw [mem_singleton.mp hv]
        exact mem_union_left _ (mem_image_of_mem _ (mem_univ u))
      obtain ⟨t,_,rfl⟩ := mem_image.mp hv
      cases t with
      | inl t => exact mem_union_right _ (mem_image_of_mem _ (mem_univ t))
      | inr t => exact mem_union_left _ (mem_image_of_mem _ (mem_univ (u.succAbove t)))
    · intro hv
      rcases mem_union.mp hv with hv|hv
      · obtain ⟨t,_,rfl⟩ := mem_image.mp hv
        rcases Fin.eq_self_or_eq_succAbove u t with rfl|⟨z,rfl⟩
        · exact mem_union_left _ (mem_singleton_self _)
        exact mem_union_right _ (mem_image_of_mem _ (mem_univ (Sum.inr z : Neg E m)))
      obtain ⟨t,_,rfl⟩ := mem_image.mp hv
      exact mem_union_right _ (mem_image_of_mem _ (mem_univ (Sum.inl t : Neg E m)))
  have top : R.H ({x E j u} ∪ univ.image (neg E j u)) =
      (({x E j u} : Finset (Vars E (m+1) k)).card:ℝ) + Fintype.card (Neg E m) := by
    rw [eq,replace R sub ((rt j).trans mt.symm)]
    unfold N
    rw [old]
    simp [Neg]
    ring
  simpa only [card_singleton,Nat.cast_one] using all_full R _ _ top J

private lemma sum_err {G : Type} [AddCommGroup G] [DecidableEq G]
    {D : Finset G} {c : ℕ} (f : Fin h → G) (hf : ∀ t, f t ∈ ball c D) :
    (∑ t, f t) ∈ ball (h*c) D := by
  suffices ∀ J : Finset (Fin h), ∑ t ∈ J, f t ∈ ball (J.card*c) D by
    simpa using this univ
  intro J
  induction J using Finset.induction_on with
  | empty => simpa using zero_ball 0 D
  | @insert u J hu ih =>
    rw [sum_insert hu,card_insert_of_notMem hu,Nat.succ_mul,add_comm (J.card*c)]
    exact ball_add (hf u) ih

private lemma err_lim {n : ℕ} (hn : 4 ≤ n) (h c : ℕ) :
    h * n^c + n^(h+1) ≤ n^(h+c+2) := by
  have hh := Nat.lt_two_pow_self (n:=h)
  have l : h ≤ n^h := hh.le.trans (Nat.pow_le_pow_left (by omega) _)
  have u := Nat.mul_le_mul_right (n^c) l
  rw [← pow_add] at u
  have v := Nat.pow_le_pow_right (show 0 < n by omega) (show h+1 ≤ h+c+1 by omega)
  have w := Nat.pow_le_pow_right (show 0 < n by omega) (show h+c ≤ h+c+1 by omega)
  rw [show h+c+2 = (h+c+1)+1 by omega,pow_succ n (h+c+1)]
  have := Nat.mul_le_mul_left (n^(h+c+1)) hn
  omega

set_option maxHeartbeats 1600000 in
theorem produce (hc : ∀ i, (T i).R.card = s.m i) (D : Choices T (m+1) k) :
    Nonempty (Power E (m+1) k) := by
  classical
  have hs : s.Has (fun i => (copies E (m+1) i).card) (↑(m+1 : ℕ) * E.F.d) := by
    simpa only [copies,Fintype.card_piFinset_const] using E.F.reg.1.pow (m+1)
  have card (i : ℕ) : Fintype.card (T i).R = s.m i := by simpa using hc i
  obtain ⟨U,r,hu,hr⟩ := regular card (copies E (m+1)) (read E D) hs
  let F : Frame s T := ⟨Vars E (m+1) k, Sample E (m+1), U, read E D, _, r, hr⟩
  have pr := product_rank E D hu hr
  obtain ⟨mt,rt⟩ := row_rank E D (by omega) hr pr
  obtain ⟨full,old,pts⟩ := old_rank E pr mt
  refine ⟨{
    F := F
    N := Neg E m
    p := cp E E.p
    n := neg E
    x := x E
    M := M E (m+1) k
    size := neg_size E m
    mem := out_mem E
    full := full
    minus := neg_rank E mt rt old
    eqn := ?_
    indep := fun j => full_of_total r _ (by rw [rt,Fintype.card_fin])
    distinct := fun i w => (D i).distinct (roots E i w)
    ceiling := ?_
    lift := ?_ }⟩
  · intro j u
    obtain ⟨c,he⟩ := E.eqn
    refine ⟨m+1+c+2,?_⟩
    filter_upwards [he] with i hi
    intro w hw
    let v (z : Vars E (m+1) k) : (T i).G := read E D i w z
    let f (t : Fin (m+1)) := v (a E t E.z) -
      ((∑ y, v (a E t (E.p y))) - ∑ y, v (a E t (E.n y)))
    have ht : ∀ t, f t ∈ ball ((T i).n^c) (T i).E :=
      fun t => hi _ (Fintype.mem_piFinset.mp (hu i hw) t)
    have herr : (∑ t, v (a E t E.z)) - (∑ t, v (x E j t)) ∈ ball ((T i).n^(m+1+1)) (T i).E :=
      (D i).err j (roots E i w)
    have tot := ball_mono (err_lim (T i).size (m+1) c) (ball_sub (sum_err f ht) herr)
    change v (x E j u) - ((∑ q, v (cp E E.p q)) - ∑ q, v (neg E j u q)) ∈
      ball ((T i).n^(m+1+c+2)) (T i).E
    rw [Fin.sum_univ_succAbove (fun t => v (x E j t)) u] at tot
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,neg,cp,f,sum_sub_distrib] at tot ⊢
    convert tot using 1
    abel
  · intro b J
    rw [show F.r = r from rfl,pts]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s:=univ) (fun t _ => E.le_peak b (slice J t)))
  intro b J
  let B := (univ : Finset (Fin (m+1))) ×ˢ J
  have slic (t) : slice B t = J := by ext v; simp [mem_slice,B]
  refine ⟨B,by simp [B],?_⟩
  rw [show F.r = r from rfl,pts]
  simp [slic]

end
end Green27.M4.Trail.ManyFold
