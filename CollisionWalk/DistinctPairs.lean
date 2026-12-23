import CollisionWalk.PairGrowth
import CollisionWalk.Order
import HFold.General

/-! Only distinct inputs need a second sum representation. -/
open Finset Real
open scoped Pointwise
universe u
namespace Green27
variable {G : Type u} [AddCommGroup G] {A : Finset G}

/-- The competing pair may be a double. There is no demand on input doubles. -/
def DistinctInputs (A : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a ≠ b → ∃ c ∈ A, ∃ d ∈ A, a+b = c+d ∧
    ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))

lemma DistinctInputs.translate [DecidableEq G] (h : DistinctInputs A) (x : G) :
    DistinctInputs (A.image (· - x)) := by
  intro u hu v hv huv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  obtain ⟨c,hc,d,hd,e,t⟩ := h a ha b hb (fun he => huv (by rw [he]))
  refine ⟨c-x,mem_image_of_mem _ hc,d-x,mem_image_of_mem _ hd,?_,?_⟩
  · rw [sub_add_sub_comm,e,sub_add_sub_comm]
  · simpa only [sub_left_inj] using t

/-- Exchanging opposite summands gives two more restricted sums, even if c=d. -/
lemma DistinctInputs.balanced [DecidableEq G] (h : DistinctInputs A) (hn : 2 ≤ A.card) :
    ∃ B ⊆ A+A, B.Nonempty ∧ ∀ x ∈ B, ∃ y ∈ B, ∃ z ∈ B, y+z=x+x ∧ y ≠ x := by
  let B := A.offDiag.image fun p => p.1 + p.2
  have mem {a b : G} (ha : a ∈ A) (hb : b ∈ A) (e : a ≠ b) : a+b ∈ B :=
    mem_image.mpr ⟨(a,b),mem_offDiag.mpr ⟨ha,hb,e⟩,rfl⟩
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp hn
  refine ⟨B,?_,⟨_,mem hu hv ne⟩,?_⟩
  · intro x hx
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
    exact add_mem_add (mem_offDiag.mp hab).1 (mem_offDiag.mp hab).2.1
  intro x hx
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hx
  obtain ⟨ha,hb,he⟩ := mem_offDiag.mp hab
  obtain ⟨c,hc,d,hd,e,t⟩ := h a ha b hb he
  have ac : a ≠ c := fun f => t (.inl ⟨f,add_left_cancel (f ▸ e : c+b = c+d)⟩)
  have bd : b ≠ d := fun f => t (.inl ⟨add_right_cancel (f ▸ e : a+d = c+d),f⟩)
  have nc : a+c ≠ a+b := by
    intro f
    have cb := add_left_cancel f
    exact t (.inr ⟨add_right_cancel (e.trans ((add_comm c d).trans (by rw [cb]))),cb.symm⟩)
  exact ⟨a+c,mem ha hc ac,b+d,mem hb hd bd,
    (show a+c+(b+d) = a+b+(c+d) by abel).trans (by rw [← e]),nc⟩

private theorem closed_order [Finite G] [DecidableEq G] {U V : Finset G}
    (hU : U ⊆ A) (hV : V ⊆ A) (neU : U.Nonempty) (neV : V.Nonempty)
    (closed : ¬ HasExit A U V)
    (alt : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ A, ∃ d ∈ A, a+b=c+d ∧
      ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) {k L : ℕ} (hk : 0 < k)
    (small : (k • (U ∪ V)).card ≤ L^k) :
    (Nat.card G).minFac ≤ ((k • (U ∪ V)).card)^(L+1) := by
  apply pascal_order neU neV _ hk small
  intro a ha b hb
  obtain ⟨c,hc,d,hd,eq,ne⟩ := alt a ha b hb
  have inside : (c ∈ U ∧ d ∈ V) ∨ (d ∈ U ∧ c ∈ V) :=
    Classical.byContradiction (fun no => closed ⟨a,ha,b,hb,c,hc,d,hd,eq,no⟩)
  rcases inside with ⟨hcU,hdV⟩ | ⟨hdU,hcV⟩
  · exact ⟨c,hcU,d,hdV,eq,fun he => ne (.inl ⟨he, add_left_cancel (he ▸ eq)⟩)⟩
  · have e' := eq.trans (add_comm c d)
    exact ⟨d,hdU,c,hcV,e',fun he => ne (.inr ⟨he,add_left_cancel (he ▸ e')⟩)⟩

private theorem doubled_nus [Finite G] [DecidableEq G]
    {B : Finset G} (hp : 2 < (Nat.card G).minFac)
    (alt : ∀ x ∈ B, ∃ u ∈ B, ∃ v ∈ B, u+v=x+x ∧ u ≠ x) : NoUniqueSums (B+B) := by
  have doubling (u x : G) (he : u+u=x+x) : u=x := by
    by_contra ne
    have e : 2 • (u-x) = 0 := by rw [smul_sub, two_nsmul, two_nsmul, he, sub_self]
    have od : addOrderOf (u-x) ≠ 1 :=
      fun z => (sub_ne_zero.mpr ne) (AddMonoid.addOrderOf_eq_one_iff.mp z)
    have pos := addOrderOf_pos (u-x)
    exact hp.not_ge ((Nat.minFac_le_of_dvd (by omega) (addOrderOf_dvd_natCard (u-x))).trans
      (addOrderOf_le_of_nsmul_eq_zero (by decide : (0:ℕ) < 2) e))
  apply HFold.pairing_transfer_rel (subset_rfl : B+B ⊆ B+B)
  intro x hx y hy
  obtain ⟨u,hu,v,hv,e,ne⟩ := alt x hx
  have nv : v ≠ x := fun he => ne (add_right_cancel (he ▸ e))
  have diff : u ≠ v := fun he => ne (doubling _ _ (he ▸ e))
  by_cases test : u+y = x+x
  · refine ⟨v,u,x,?_, nv,fun f => diff (add_right_cancel (test.trans f.symm)),
        add_mem_add hv hy,add_mem_add hu hx⟩
    calc
      _ = (x+x)+x := rfl
      _ = (u+v)+x := by rw [e]
      _ = _ := by abel
  · exact ⟨u,v,x,by rw [e],ne,test,add_mem_add hu hy,add_mem_add hv hx⟩

theorem distinctInputs_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ (G : Type u) [AddCommGroup G] [Finite G] (A : Finset G),
      2 ≤ A.card → DistinctInputs A → c * (log (Nat.card G).minFac)^2 ≤ A.card := by
  classical
  obtain ⟨N,C,hC,grow⟩ := pairGrowth.{u}
  let L := max 8 (max (N^4) ⌈exp (4*C)⌉₊)
  have l8 : 8 ≤ L := le_max_left _ _
  have lR : (8:ℝ) ≤ L := by exact_mod_cast l8
  have llog : 0 < log L := log_pos (by linarith)
  let R : ℝ := 1 + ((L:ℝ)+1)*log L
  have hR : 0 < R := by unfold R; positivity
  refine ⟨((2*R)^2)⁻¹,by positivity,?_⟩
  intro G _ _ A hn hd
  let P := (Nat.card G).minFac
  have hPos : 0 < A.card := by omega
  have hP : (0:ℝ) < P := Nat.cast_pos.mpr (Nat.minFac_pos _)
  let k := K A.card
  have hk : 0 < k := K_pos hPos
  have hne : A.Nonempty := card_pos.mp hPos
  have coverOrder {A' U V : Finset G} (u : U ⊆ A') (v : V ⊆ A')
      (nu : U.Nonempty) (nv : V.Nonempty) (cl : ¬ HasExit A' U V)
      (alt : ∀ a ∈ U, ∀ b ∈ V, ∃ c ∈ A', ∃ d ∈ A', a+b=c+d ∧
        ¬ ((a=c ∧ b=d) ∨ (a=d ∧ b=c))) (size : (k • (U ∪ V)).card ≤ L^k) :
      log P ≤ R*k := by
    have pos : (0:ℝ) < (k • (U ∪ V)).card :=
      Nat.cast_pos.mpr (card_pos.mpr ((nu.mono subset_union_left).nsmul))
    have e := log_le_log hP (Nat.cast_le.mpr (closed_order u v nu nv cl alt hk size))
    have b := log_le_log pos (Nat.cast_le.mpr size)
    rw [Nat.cast_pow,log_pow] at e b
    push_cast at e
    nlinarith only [e, mul_le_mul_of_nonneg_left b (show 0 ≤ (L:ℝ)+1 by positivity), Nat.cast_nonneg (α:=ℝ) k]
  have main : log P ≤ R*k := by
    by_cases hp : P ≤ 2
    · have le := log_le_log hP (show (P:ℝ) ≤ 2 by exact_mod_cast hp)
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      have hR1 : 1 ≤ R := by unfold R; linarith [show 0 ≤ ((L:ℝ)+1)*log L by positivity]
      exact (le.trans (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans
        (one_le_mul_of_one_le_of_one_le hR1 hk1)
    obtain ⟨a,ha⟩ := hne
    let T := A.image (· - a)
    have ct : T.card = A.card := card_image_of_injective _ sub_left_injective
    have zero : 0 ∈ T := mem_image.mpr ⟨a,ha,sub_self _⟩
    have disth := hd.translate a
    have kT : K T.card = k := congrArg K ct
    by_cases ex : PairExits T k
    · obtain ⟨B,bsub,bne,bd⟩ := disth.balanced (ct.symm ▸ hn)
      let U := B+B
      have un : U.Nonempty := bne.add bne
      have nus : NoUniqueSums U := doubled_nus (by omega : 2 < P) bd
      have ctB : (k • U).card ≤ (k • T).card^4 := by
        have sub : k • U ⊆ (k • T + k • T) + (k • T + k • T) := by
          unfold U
          rw [nsmul_add]
          have inc : k • B ⊆ k • T + k • T := by
            simpa only [nsmul_add] using (nsmul_subset_nsmul_left (n:=k) bsub)
          exact add_subset_add inc inc
        have card2 := (card_add_le : (k • T+k • T).card ≤ (k • T).card*(k • T).card)
        exact (card_le_card sub).trans (card_add_le.trans
          ((Nat.mul_le_mul card2 card2).trans_eq (by ring)))
      have size : (k • U).card ≤ L^k := by
        rcases lt_or_ge T.card N with small | large
        · refine ctB.trans ((Nat.pow_le_pow_left card_nsmul_le _).trans ?_)
          rw [← pow_mul, Nat.mul_comm k 4, pow_mul]
          exact Nat.pow_le_pow_left ((Nat.pow_le_pow_left small.le _).trans
            ((le_max_left _ _).trans (le_max_right _ _))) _
        have growth := grow G T zero (by rwa [kT]) large k hk (by rw [kT])
        rw [kT, ← sq, sqrt_sq (Nat.cast_nonneg _)] at growth
        have pos : (0:ℝ) < (k • T).card :=
          Nat.cast_pos.mpr (card_pos.mpr ((show T.Nonempty from ⟨0,zero⟩).nsmul))
        have eq : ((k • T).card : ℝ)^4 ≤ (L:ℝ)^k := by
          apply (log_le_log_iff (by positivity) (by positivity)).mp
          rw [log_pow, log_pow]
          have hh : exp (4*C) ≤ (L:ℝ) := (Nat.le_ceil _).trans
            (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
          have t := log_le_log (exp_pos _) hh
          rw [log_exp] at t
          change log ((k • T).card:ℝ) ≤ C*k at growth
          have m := mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (α:=ℝ) k)
          norm_num only [Nat.cast_ofNat]
          calc
            _ ≤ 4*(C*k) := mul_le_mul_of_nonneg_left growth (by norm_num)
            _ = (4*C)*k := by ring
            _ ≤ log L * k := m
            _ = _ := mul_comm _ _
        exact ctB.trans (by exact_mod_cast eq)
      have closed : ¬ HasExit U U U := by
        rintro ⟨_,_,_,_,_,hc,_,hd,_,out⟩
        exact out (.inl ⟨hc,hd⟩)
      exact coverOrder (A':=U) subset_rfl subset_rfl un un closed (fun a ha b hb => nus a ha b hb)
        (by simpa using size)
    · unfold PairExits at ex
      push Not at ex
      obtain ⟨U,V,sU,sV,dis,nu,nv,ku,kv,cl⟩ := ex
      have cls : ¬ HasExit T U V := by
        rintro ⟨a,ha,b,hb,c,hc,d,hd,e,ne⟩
        exact ne (cl a ha b hb c hc d hd e)
      exact coverOrder (A':=T) sU sV nu nv cls
        (fun a ha b hb => disth a (sU ha) b (sV hb)
          (fun e => disjoint_left.mp dis ha (e.symm ▸ hb)))
        ((small_sumsets ku.le kv.le).trans (Nat.pow_le_pow_left l8 _))
  have sqrt_bound : log P ≤ (2*R)*√(A.card:ℝ) := by
    exact (main.trans (mul_le_mul_of_nonneg_left (K_le hPos) hR.le)).trans_eq (by ring)
  have squared := pow_le_pow_left₀ (log_natCast_nonneg P) sqrt_bound 2
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)] at squared
  exact (inv_mul_le_iff₀ (by positivity : 0 < (2*R)^2)).mpr squared

theorem distinctInputs_order :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (G : Type u) [AddCommGroup G] [Finite G],
      1 < Nat.card G → Odd (Nat.card G) →
      (∀ A : Finset G, 2 ≤ A.card → DistinctInputs A →
        c * (log (Nat.card G).minFac)^2 ≤ A.card) ∧
      ∃ A : Finset G, 2 ≤ A.card ∧ DistinctInputs A ∧
        (A.card:ℝ) ≤ C * (log (Nat.card G).minFac)^2 := by
  obtain ⟨c,hc,lo⟩ := distinctInputs_lower.{u}
  obtain ⟨C,hC,up⟩ := group_witness.{u}
  refine ⟨c,C,hc,hC,fun G _ _ hG odd => ⟨lo G,?_⟩⟩
  obtain ⟨A,ha,hu,ct⟩ := up G hG odd
  exact ⟨A,ha,fun a ha b hb _ => hu a ha b hb,ct⟩

end Green27
