module

public import SpotProgram.Bridge

@[expose] public section

/-!
# Simultaneously fixing rows of bounded incidence

Selecting a row labels every edge in it by the sum of its endpoints.
If a row with many edges has no labeled edge and no edge on two high
vertices, add the row. Every edge contributes a new incidence at a
low vertex. A cap on vertex scores pays for all selected rows.
-/

namespace Spot.Blueprint
open Spot
open Finset
open scoped Classical
noncomputable section

namespace Capped

variable {V : Type*} [DecidableEq V] {A Q : Finset V} {m D K : ℕ}

/-- A symmetric list of neighbors for each row, loops allowed. -/
structure Rows (A : Finset V) (D : ℕ) where
  N : V → V → Finset V
  sub : ∀ x ∈ A, ∀ u ∈ A, N x u ⊆ A
  symm : ∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ N x u, u ∈ N x v
  bound : ∀ x ∈ A, ∀ u ∈ A, (N x u).card ≤ D

namespace Rows

variable (r : Rows A D) {x u v : V}

/-- Neighbors reached using all selected rows. -/
def seen (Q : Finset V) (u : V) := Q.biUnion fun x => r.N x u

theorem seen_subset (hQ : Q ⊆ A) (hu : u ∈ A) : r.seen Q u ⊆ A :=
  biUnion_subset.mpr fun _ hx => r.sub _ (hQ hx) _ hu

theorem seen_symm (hQ : Q ⊆ A) (hu : u ∈ A) (hv : v ∈ r.seen Q u) : u ∈ r.seen Q v := by
  obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨x,hx,r.symm _ (hQ hx) _ hu _ hv⟩

def score (K : ℕ) (Q : Finset V) := ∑ u ∈ A, min (K+D) (r.seen Q u).card

def Ready (K : ℕ) (Q : Finset V) (x : V) : Prop :=
  ∃ u ∈ A, ∃ v ∈ r.N x u, v ∈ r.seen Q u ∨
    (K ≤ (r.seen Q u).card ∧ K ≤ (r.seen Q v).card)

private theorem gain (hx : x ∈ A) (hn : ¬r.Ready K Q x) :
    2*r.score K Q + (∑ u ∈ A, (r.N x u).card) ≤ 2*r.score K (insert x Q) := by
  let L := A.filter fun u => (r.seen Q u).card < K
  let gain := fun u => if u ∈ L then (r.N x u).card else 0
  have he (u) (hu : u ∈ A) : (r.N x u).card ≤ gain u +
      ∑ v ∈ r.N x u, (if v ∈ L then 1 else 0) := by
    by_cases hd : u ∈ L
    · simp [gain,hd]
    have hh : K ≤ (r.seen Q u).card :=
      le_of_not_gt fun h => hd (mem_filter.mpr ⟨hu,h⟩)
    have ht (v) (hv : v ∈ r.N x u) : v ∈ L := mem_filter.mpr
      ⟨r.sub _ hx _ hu hv,lt_of_not_ge fun h => hn ⟨u,hu,v,hv,.inr ⟨hh,h⟩⟩⟩
    rw [← sum_filter,filter_true_of_mem ht]
    simp [gain,hd]
  have hswap : (∑ u ∈ A, ∑ v ∈ r.N x u, (if v ∈ L then 1 else 0)) =
      ∑ u ∈ A, gain u := by
    calc
      _ = ∑ u ∈ A, ∑ v ∈ A, (if v ∈ L then if u ∈ r.N x v then 1 else 0 else 0) := by
        apply sum_congr rfl
        intro u hu
        rw [← sum_subset (r.sub x hx u hu) (fun i _ h => ?_)]
        · apply sum_congr rfl
          intro v hv
          simp [r.symm x hx u hu v hv]
        · rename_i hi
          have hn' : u ∉ r.N x i := fun h' => h (r.symm x hx i hi u h')
          simp [hn']
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro v hv
        by_cases hl : v ∈ L
        · simp only [hl,ite_true,← sum_filter,filter_mem_eq_inter,
            inter_eq_right.mpr (r.sub _ hx _ hv),sum_const,smul_eq_mul,mul_one,gain]
        · simp [hl,gain]
  have hdeg : (∑ u ∈ A, (r.N x u).card) ≤ 2*∑ u ∈ A, gain u := by
    apply (sum_le_sum he).trans
    rw [sum_add_distrib,hswap,two_mul]
  have hstep : r.score K Q + (∑ u ∈ A, gain u) ≤ r.score K (insert x Q) := by
    unfold score
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro u hu
    have ht : r.seen (insert x Q) u = r.N x u ∪ r.seen Q u := by
      ext v; simp [seen]
    rw [ht]
    by_cases hl : u ∈ L
    · have hs : Disjoint (r.N x u) (r.seen Q u) :=
        disjoint_left.mpr fun v hv hh => hn ⟨u,hu,v,hv,.inl hh⟩
      have := (mem_filter.mp hl).2
      have := r.bound x hx u hu
      rw [card_union_of_disjoint hs]
      simp only [gain,hl,ite_true]
      omega
    · simp only [gain,hl,ite_false,add_zero]
      exact min_le_min le_rfl (card_le_card subset_union_right)
  omega

/-- A common selection of rows. Every large row either shares an edge
with the selection or has an edge with two high-degree endpoints. -/
theorem select (K : ℕ) (hm : 0 < m) :
    ∃ Q ⊆ A, Q.card ≤ (2*(A.card*(K+D)))/m ∧
      ∀ x ∈ A, m ≤ ∑ u ∈ A, (r.N x u).card → r.Ready K Q x := by
  let F := A.powerset.filter fun Q => Q.card * m ≤ 2*r.score K Q
  obtain ⟨Q,hQ,hmax⟩ := F.exists_max_image Finset.card ⟨∅,by simp [F]⟩
  obtain ⟨hs,hc⟩ := mem_filter.mp hQ
  have h := mem_powerset.mp hs
  refine ⟨Q,h,?_,?_⟩
  · refine (Nat.le_div_iff_mul_le hm).mpr (hc.trans (Nat.mul_le_mul_left _ ?_))
    simpa only [score,smul_eq_mul] using
      sum_le_card_nsmul A (fun u => min (K+D) (r.seen Q u).card) (K+D)
        (fun _ _ => min_le_left _ _)
  intro x hx ht
  by_contra hn
  have hg := r.gain hx hn
  have hi : insert x Q ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx h),?_⟩
    refine (Nat.mul_le_mul_right _ (card_insert_le _ _)).trans ?_
    rw [Nat.succ_mul]
    omega
  have hx' : x ∉ Q := by
    intro hq
    have he : insert x Q = Q := insert_eq_of_mem hq
    rw [he] at hg
    omega
  have := hmax _ hi
  rw [card_insert_of_notMem hx'] at this
  omega

end Rows
end Capped

/-- A row rule with an offset certified on seeds and auxiliary labels. -/
def Rule {p : ℕ} (A G : Finset (ZMod p)) (b : ℕ) (x u v : ZMod p) : Prop :=
  ∃ U ⊆ A, U.card ≤ b ∧ x ∈ U ∧ u ∈ U ∧ v ∈ U ∧ ∃ F : Module.Dual ℚ (G → ℚ),
    ∀ f, IsFreimanHom (G ∪ U) f → f x = f u + f v + F (fun i => f i)

variable {p : ℕ} {A G P : Finset (ZMod p)} {x u v y z : ZMod p} {a b c : ℕ}

theorem Rule.mono (h : Rule A G b x u v) (hp : G ⊆ P) (hb : b ≤ c) :
    Rule A P c x u v := by
  obtain ⟨U,hU,hc,hx,hu,hv,F,hf⟩ := h
  let res : (P → ℚ) →ₗ[ℚ] G → ℚ :=
    { toFun := fun f i => f ⟨i, hp i.property⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact ⟨U,hU,hc.trans hb,hx,hu,hv,F.comp res,fun f h =>
    hf f (isFreimanHom_mono h (union_subset_union hp subset_rfl))⟩

theorem Rule.symm (h : Rule A G b x u v) : Rule A G b x v u := by
  obtain ⟨U,hU,hc,hx,hu,hv,F,hf⟩ := h
  exact ⟨U,hU,hc,hx,hv,hu,F,fun f h => by rw [add_comm (f v),hf f h]⟩

theorem Rule.link (h : Rule A G b x u v) (hx : x ∈ G) (hu : Determines A G a u) :
    Determines A G (b+a) v := by
  obtain ⟨U,hU,hc,_,_,hv,F,hf⟩ := h
  obtain ⟨Y,hY,hy,_,H,hh⟩ := hu
  let e : Module.Dual ℚ (G → ℚ) := LinearMap.proj (⟨x,hx⟩ : G)
  refine ⟨U ∪ Y,union_subset hU hY,(card_union_le _ _).trans (by omega),
    mem_union_left _ hv,e-H-F,?_⟩
  intro f hf'
  have h₁ := hf f (isFreimanHom_mono hf' (union_subset_union subset_rfl subset_union_left))
  have h₂ := hh f (isFreimanHom_mono hf' (union_subset_union subset_rfl subset_union_right))
  change f x - H _ - F _ = _
  linarith

theorem Rule.compare (h : Rule A G b x u v) (h' : Rule A G a y u v) :
    Compare A G (b+a) x y := by
  obtain ⟨U,hU,hc,hx,_,_,F,hf⟩ := h
  obtain ⟨Y,hY,hd,hy,_,_,H,hh⟩ := h'
  refine ⟨U ∪ Y,union_subset hU hY,(card_union_le _ _).trans (by omega),
    mem_union_left _ hx,mem_union_right _ hy,F-H,?_⟩
  intro f hf'
  rw [LinearMap.sub_apply,hf f (isFreimanHom_mono hf' (union_subset_union subset_rfl subset_union_left)),
    hh f (isFreimanHom_mono hf' (union_subset_union subset_rfl subset_union_right))]
  abel

theorem Rule.solve (h : Rule A G b x u v) (hu : Determines A G a u)
    (hv : Determines A G c v) : Determines A G (b+a+c) x := by
  obtain ⟨U,hU,hc,hx,_,_,F,hf⟩ := h
  obtain ⟨Y,hY,hy,_,H,hh⟩ := hu
  obtain ⟨Z,hZ,hz,_,L,hl⟩ := hv
  refine ⟨U ∪ Y ∪ Z,union_subset (union_subset hU hY) hZ,?_,
    mem_union_left _ (mem_union_left _ hx),H+L+F,?_⟩
  · have := card_union_le U Y
    exact (card_union_le _ _).trans (by omega)
  intro f h
  rw [LinearMap.add_apply,LinearMap.add_apply,
    hf f (isFreimanHom_mono h
      (union_subset_union subset_rfl (subset_union_left.trans subset_union_left))),
    hh f (isFreimanHom_mono h
      (union_subset_union subset_rfl (subset_union_right.trans subset_union_left))),
    hl f (isFreimanHom_mono h (union_subset_union subset_rfl subset_union_right))]

/-- One rule for a row compared to z. The two outputs need not be fresh. -/
theorem Compare.rule (h : Compare A G a x z) (hy : Determines A G b y)
    (hu : u ∈ A) (hv : v ∈ A) (he : z+y = u+v) :
    Rule A G (a+b+2) x u v := by
  obtain ⟨U,hU,hc,hx,hz,F,hf⟩ := h
  obtain ⟨Y,hY,hd,hy,H,hh⟩ := hy
  let W := U ∪ Y ∪ {u,v}
  have hUW : U ⊆ W := subset_union_left.trans subset_union_left
  have hYW : Y ⊆ W := subset_union_right.trans subset_union_left
  have huW : u ∈ W := mem_union_right _ (by simp)
  have hvW : v ∈ W := mem_union_right _ (by simp)
  refine ⟨W,union_subset (union_subset hU hY)
    (insert_subset hu (singleton_subset_iff.mpr hv)),?_,hUW hx,huW,hvW,F-H,?_⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add hc hd)) card_le_two)
  intro f h
  have e := h _ (mem_union_right _ (hUW hz)) _ (mem_union_right _ (hYW hy))
    _ (mem_union_right _ huW) _ (mem_union_right _ hvW) he
  rw [LinearMap.sub_apply,hf f (isFreimanHom_mono h (union_subset_union subset_rfl hUW)),
    hh f (isFreimanHom_mono h (union_subset_union subset_rfl hYW))]
  linarith

namespace Capped.Rows

variable {K m D : ℕ}

/-- Select sum rules, then choose disjoint high-degree neighborhoods.
Every recovered value uses at most five rules and two center labels. -/
theorem determine_large (r : Rows A D) (hG : G ⊆ A) (hk : 0 < K) (hm : 0 < m)
    (hproof : ∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ r.N x u, Rule A G b x u v)
    : ∃ B ⊆ A, G ⊆ B ∧ B.card ≤ G.card + 2*(A.card*(K+D))/m + A.card/K ∧
      ∀ x ∈ A, m ≤ ∑ u ∈ A, (r.N x u).card → Determines A B (5*b+2) x := by
  obtain ⟨Q,hQ,hc,hr⟩ := r.select K hm
  let E := A.filter fun u => K ≤ (r.seen Q u).card
  have hE : E ⊆ A := filter_subset _ _
  obtain ⟨M,hM,hmc,hp⟩ := pack_neighborhoods (E:=E) (r.seen Q)
    (fun _ hu => r.seen_subset hQ (hE hu)) hk (fun _ hu => (mem_filter.mp hu).2)
  let B := G ∪ Q ∪ M
  have hg : G ⊆ B := subset_union_left.trans subset_union_left
  have hq : Q ⊆ B := subset_union_right.trans subset_union_left
  have hsub : B ⊆ A := union_subset (union_subset hG hQ) (hM.trans hE)
  refine ⟨B,hsub,hg,?_,?_⟩
  · have := card_union_le G Q
    exact (card_union_le _ _).trans (by omega)
  have hs (u) (hu : u ∈ A) (v) (hv : v ∈ r.seen Q u) :
      ∃ x ∈ B, Rule A B b x u v := by
    obtain ⟨x,hx,hv⟩ := mem_biUnion.mp hv
    exact ⟨x,hq hx,(hproof _ (hQ hx) _ hu _ hv).mono hg le_rfl⟩
  have hh (u) (hu : u ∈ A) (hd : K ≤ (r.seen Q u).card) :
      Determines A B (2*b+1) u := by
    obtain ⟨z,hz,v,hv,hv'⟩ := hp u (mem_filter.mpr ⟨hu,hd⟩)
    obtain ⟨i,hi,huv⟩ := hs _ hu v hv
    obtain ⟨j,hj,hzv⟩ := hs _ (hE (hM hz)) v hv'
    have hm : z ∈ B := mem_union_right _ hz
    have hvd := hzv.link hj (Determines.seed (hsub hm) hm)
    exact (huv.symm.link hi hvd).mono subset_rfl (by omega)
  intro x hx h
  obtain ⟨u,hu,v,hv,he⟩ := hr _ hx h
  have hrule := (hproof _ hx _ hu _ hv).mono hg le_rfl
  rcases he with h|⟨h,h'⟩
  · obtain ⟨i,hi,hiv⟩ := hs _ hu _ h
    exact ((hrule.compare hiv).use (Determines.seed (hsub hi) hi)).mono subset_rfl (by omega)
  exact (hrule.solve (hh _ hu h) (hh _ (r.sub _ hx _ hu hv) h')).mono subset_rfl (by omega)

theorem determine (r : Rows A D) (hG : G ⊆ A) (hk : 0 < K) (hm : 0 < m)
    (hproof : ∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ r.N x u, Rule A G b x u v)
    (hfull : ∀ x ∈ A, Determines A G b x ∨ m ≤ ∑ u ∈ A, (r.N x u).card) :
    ∃ B ⊆ A, G ⊆ B ∧ B.card ≤ G.card + 2*(A.card*(K+D))/m + A.card/K ∧
      ∀ x ∈ A, Determines A B (5*b+2) x := by
  obtain ⟨B,hB,hg,hc,h⟩ := r.determine_large hG hk hm hproof
  refine ⟨B,hB,hg,hc,fun x hx => ?_⟩
  exact (hfull x hx).elim (fun hd => hd.mono hg (by omega)) (h x hx)

theorem rank'_of_capped (r : Rows A D) (hne : A.Nonempty) (ha : Green27.NoUniqueSums A)
    (hG : G ⊆ A) (hk : 0 < K) (hm : 0 < m)
    (hproof : ∀ x ∈ A, ∀ u ∈ A, ∀ v ∈ r.N x u, Rule A G b x u v)
    (hfull : ∀ x ∈ A, Determines A G b x ∨ m ≤ ∑ u ∈ A, (r.N x u).card) :
    let L := G.card + 2*(A.card*(K+D))/m + A.card/K
    ∃ S ⊆ A, ¬ Rectifiable S ∧ S.card ≤ L + (4*L+2)*(5*b+2) := by
  obtain ⟨B,hB,_,hc,hd⟩ := r.determine hG hk hm hproof hfull
  obtain ⟨S,hS,hr,hs⟩ := rank'_of_determines hne ha hB hd
  refine ⟨S,hS,hr,hs.trans (Nat.add_le_add hc ?_)⟩
  exact Nat.mul_le_mul_right _ (by omega)

end Capped.Rows
end
end Spot.Blueprint

