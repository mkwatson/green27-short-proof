import Nonabelian.Swap
import Staircase.ManyLaw

/-! A bag contributes to a total if some ordering realizes that total.
There is no product operation on bags of noncommuting letters. -/

open Finset Real Filter
open scoped Classical Pointwise IsMulCommutative
namespace Green27.Product
open Coincidence
noncomputable section
variable {G H : Type} [Group G] [AddCommGroup H] {A : Finset G} {B : Finset H} {h k : ℕ}

def Quota (A : Finset G) (h k : ℕ) :=
  ∀ l : List G, l.length = h → (∀ x ∈ l, x ∈ A) →
    ∃ W : Finset (Multiset G), k ≤ W.card ∧
      ∀ m ∈ W, m.card = h ∧ (∀ x ∈ m, x ∈ A) ∧
        ∃ r : List G, (r : Multiset G) = m ∧ r.prod = l.prod

lemma Quota.nus (q : Quota A 2 k) (hk : 2 ≤ k) : NUS A := by
  intro x hx y hy
  obtain ⟨W,cw,good⟩ := q [x,y] rfl (by simp [hx,hy])
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (hk.trans cw)
  obtain ⟨m,hm,d⟩ : ∃ m ∈ W, m ≠ ([x,y] : List G) := by
    by_cases e : a = ([x,y] : List G)
    · exact ⟨b,hb,ne.symm.trans_eq e⟩
    exact ⟨a,ha,e⟩
  obtain ⟨cl,mem,r,rfl,eq⟩ := good _ hm
  obtain ⟨u,v,rfl⟩ := List.length_eq_two.mp cl
  refine ⟨u,mem u (by simp),v,mem v (by simp),by simpa using eq.symm,?_⟩
  rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
  · exact d rfl
  exact d (Multiset.pair_comm ..)

lemma nus_iff : NUS A ↔ Quota A 2 2 := by
  refine ⟨?_,fun q => q.nus le_rfl⟩
  intro h l len mem
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp len
  have hx := mem x (by simp)
  have hy := mem y (by simp)
  obtain ⟨u,hu,v,hv,e,d⟩ := h x hx y hy
  have diff : (↑[x,y] : Multiset G) ≠ ↑[u,v] := by
    intro he
    have h' := Multiset.coe_eq_coe.mp he
    exact d (by simpa [List.perm_pair] using h')
  refine ⟨{↑[x,y],↑[u,v]},by simp [diff],?_⟩
  intro m hm
  rcases mem_insert.mp hm with rfl|h'
  · exact ⟨rfl,mem,[x,y],rfl,rfl⟩
  obtain rfl := mem_singleton.mp h'
  exact ⟨rfl,by simp [hu,hv],[u,v],rfl,by simpa using e.symm⟩

/-- A model only has to preserve equalities of products of length h. -/
def Model (A : Finset G) (h : ℕ) (f : G → H) :=
  Set.InjOn f A ∧ ∀ r l : List G, r.length = h → l.length = h →
    (∀ x ∈ r, x ∈ A) → (∀ x ∈ l, x ∈ A) → r.prod = l.prod →
    (r.map f).sum = (l.map f).sum

private lemma lift_word {X Y : Type} [DecidableEq Y] (A : Finset X) (f : X → Y) (l : List Y)
    (hl : ∀ y ∈ l, y ∈ A.image f) :
    ∃ r : List X, (∀ x ∈ r, x ∈ A) ∧ r.map f = l := by
  induction l with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons y l ih =>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hl y (by simp))
    obtain ⟨r,hr,rfl⟩ := ih fun z hz => hl z (by simp [hz])
    exact ⟨x::r,by simpa using And.intro hx hr,rfl⟩

theorem from_abelian [DecidableEq H] (f : H → G) (inj : Function.Injective f)
    (zero : f 0 = 1) (add : ∀ x y, f (x+y) = f x * f y) (q : Uniform B h k) :
    Quota (B.image f) h k := by
  have prod (l : List H) : (l.map f).prod = f l.sum := by
    induction l with
    | nil => simp [zero]
    | cons x l ih => simp [ih,add]
  intro l len mem
  obtain ⟨r,hr,rfl⟩ := lift_word B f l mem
  have t : r.sum ∈ h • B := by
    have a := sum_mem_letters (A := B) (s := (r : Multiset H)) hr
    simpa [← (show r.length = h by simpa using len)] using a
  obtain ⟨W,cw,good⟩ := q _ t
  refine ⟨W.image (Multiset.map f),by rwa [card_image_of_injective _ (Multiset.map_injective inj)],?_⟩
  intro m hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  obtain ⟨cv,sub,eq⟩ := good v hv
  refine ⟨by simpa using cv,?_,v.toList.map f,by rw [← Multiset.map_coe,Multiset.coe_toList],?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
    exact mem_image_of_mem f (sub _ ha)
  rw [prod,prod,← eq]
  simp

theorem to_abelian [DecidableEq H] {f : G → H} (M : Model A h f) (q : Quota A h k) :
    Uniform (A.image f) h k := by
  intro t ht
  obtain ⟨g,hg⟩ := mem_nsmul.mp ht
  let l := List.ofFn fun i => (g i).val
  have sum : l.sum = t := by simpa [l, List.sum_ofFn,Fin.sum_ofFn] using hg
  have mem : ∀ y ∈ l, y ∈ A.image f := by
    intro y hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
    exact (g i).property
  obtain ⟨r,hr,er⟩ := lift_word A f l mem
  have len : r.length = h := by simpa [l] using congrArg List.length er
  obtain ⟨W,cw,good⟩ := q r len hr
  have back (m) (hm : m ∈ W) : (m.map f).map (Function.invFunOn f A) = m := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl (g := id) fun x hx =>
      M.1.leftInvOn_invFunOn ((good _ hm).2.1 x hx)).trans (Multiset.map_id _)
  refine ⟨W.image (Multiset.map f),?_,?_⟩
  · rw [card_image_of_injOn (show Set.InjOn (Multiset.map f) W from
        fun a ha b hb e => (back a ha).symm.trans
          ((congrArg (Multiset.map (Function.invFunOn f A)) e).trans (back b hb)))]
    exact cw
  intro m hm
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hm
  obtain ⟨cv,sub,s,rfl,eq⟩ := good v hv
  refine ⟨by simpa using cv,?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
    exact mem_image_of_mem f (sub _ ha)
  have e := M.2 s r cv len sub hr eq
  rw [er,sum] at e
  simpa using e

/-- A single prime-order subgroup suffices, even in simple groups. -/
lemma prime_copy (G : Type) [Group G] [Finite G] (ng : 1 < Nat.card G) :
    ∃ (H : Type) (_ : AddCommGroup H) (_ : Finite H) (f : H → G),
      Nat.card H = (Nat.card G).minFac ∧ Function.Injective f ∧
      f 0 = 1 ∧ ∀ x y, f (x+y) = f x*f y := by
  let p := (Nat.card G).minFac
  have pr := Nat.minFac_prime ng.ne'
  have : Fact p.Prime := ⟨pr⟩
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' p (Nat.minFac_dvd _)
  let U := Subgroup.zpowers g
  exact ⟨Additive U,inferInstance,inferInstance,fun x => x.toMul.val,
    (Nat.card_zpowers g).trans hg,fun _ _ e => Additive.toMul.injective (Subtype.ext e),
    rfl,fun _ _ => rfl⟩

/-- The factorial exponent is always an upper bound. -/
theorem quota_upper (hh : 2 ≤ h) (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℕ in atTop, ∀ (G : Type) [Group G] [Finite G],
      1 < Nat.card G → P = (Nat.card G).minFac →
      ∃ A : Finset G, A.Nonempty ∧ Quota A h k ∧
        (A.card:ℝ) ≤ C*(log P)^exponent h k := by
  have sp := (exponent_spec hh hk).1
  obtain ⟨C,hC,build⟩ := common_upper (exponent h k) h 0 sp.1
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (2*budget (exponent h k) h 0+3)] with P hi G _ _ ng pe
  obtain ⟨H,inst,fin,f,ord,inj,z,mul⟩ := prime_copy G ng
  have pr : P.Prime := pe.symm ▸ Nat.minFac_prime ng.ne'
  have he : Nat.card H = P := ord.trans pe.symm
  have em : (Nat.card H).minFac = P := by rw [he,pr.minFac_eq]
  obtain ⟨B,p,bd⟩ := build H (by rw [he]; exact pr.one_lt) (by rwa [em])
  have nb := card_pos.mp ((by omega : 0 < h).trans_le p.size)
  exact ⟨_,nb.image f,from_abelian f inj z mul (p.uniform hh le_rfl sp.2),
    by rwa [card_image_of_injective _ inj,← em]⟩

theorem model_lower (hh : 2 ≤ h) (hk : 2 ≤ k) {ε : ℝ} (ep : 0 < ε)
    (es : ε < (exponent h k:ℝ)) :
    ∀ᶠ P : ℕ in atTop, ∀ (G H : Type) [Group G] [AddCommGroup H] [Finite H],
      P = (Nat.card H).minFac → ∀ (A : Finset G) (f : G → H),
      A.Nonempty → Model A h f → Quota A h k →
      (log P)^((exponent h k:ℝ)-ε) ≤ A.card := by
  filter_upwards [many_lower hh hk ep es] with P lo G H _ _ _ eq A f ne M q
  exact (lo H eq _ (ne.image f) (to_abelian M q)).trans (Nat.cast_le.mpr card_image_le)

end
end Green27.Product
