import Staircase.M4Iteration
import Staircase.Support
import Staircase.WalkBasis
import Staircase.CollisionDigits
import SpotProgram.ColorPath

/-! PROVED. A colored trail gives the encoding used to cover a separated
family of directions with uniform planted-list states. -/

open Finset Real Green27.Walk
open scoped Pointwise

namespace Green27.M4.Trail
noncomputable section

variable {Ω G : Type*} [Fintype Ω] [Nonempty Ω] [AddCommGroup G] [DecidableEq G]
  {pstate : Law Ω} {S : Ω → G} {F B : Finset G} {ρ : ℝ} {L : ℕ}

private abbrev Colour := Bool × Bool
private abbrev Word (B : Finset G) := ↥B → Colour

private def paint (w : Word B) (d : G) : Colour :=
  if h : d ∈ B then w ⟨d,h⟩ else (false,false)

omit [AddCommGroup G] in
private lemma popular (w : Word B) :
    ∃ z : Colour, B.card ≤ 4 * (B.filter (fun d => paint w d = z)).card := by
  let s (z : Colour) := (B.filter (fun d => paint w d = z)).card
  obtain ⟨z,_,hz⟩ := univ.exists_max_image s univ_nonempty
  refine ⟨z,?_⟩
  have h : ∀ d ∈ B, paint w d ∈ univ := fun _ _ => mem_univ _
  calc
    B.card = ∑ i : Colour, s i := card_eq_sum_card_fiberwise h
    _ ≤ ∑ _i : Colour, s z := sum_le_sum hz
    _ = 4 * s z := by simp [Colour]

private structure Record (S : Ω → G) (F : Finset G) (ρ : ℝ) (w : Word B) where
  x : Ω
  y : Ω
  z : Colour
  P : Finset G
  N : Finset G
  pos : P ⊆ B
  neg : N ⊆ B
  mono : ∀ d ∈ P ∪ N, paint w d = z
  dis : Disjoint P N
  pay : ρ * B.card ≤ 16 * (P.card:ℝ)
  err : ((∑ d ∈ P, d) - (∑ d ∈ N, d)) - (S y - S x) ∈ ball B.card F


private def stateWeight (S : Ω → G) (a : G) : ℕ :=
  (univ.filter fun x => S x = a).card

private lemma stateWeight_sum (S : Ω → G) (A : Finset G) :
    (univ.filter fun x => S x ∈ A).card = ∑ a ∈ A, stateWeight S a := by
  have hmap : ∀ x ∈ univ.filter (fun x => S x ∈ A), S x ∈ A :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro a ha
  unfold stateWeight
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨And.right, fun he => ⟨by rwa [he], he⟩⟩

private lemma weightedSupply_of_flow (hπ : ∀ x, pstate.p x = (Fintype.card Ω : ℝ)⁻¹) {d : G}
    (T : Flow pstate S (↑F) d ρ) :
    Color.WeightedSupply (univ.image S) (signed F) (stateWeight S)
      ⌈ρ * (Fintype.card Ω : ℝ)⌉₊ d := by
  classical
  intro A hA
  let A' := univ.filter fun x => S x ∈ A
  have htouch (x y : Ω) (h : 0 < T.b x y) : x ∈ A' ∨ y ∈ A' := by
    have hx : S x ∈ univ.image S := mem_image_of_mem _ (mem_univ x)
    have hy : S y ∈ univ.image S := mem_image_of_mem _ (mem_univ y)
    have he : Color.Edge (signed F) d (S x) (S y) := .inr (mem_signed (T.support x y h))
    exact (hA _ hx _ hy he).imp (fun hx => mem_filter.mpr ⟨mem_univ x, hx⟩)
      (fun hy => mem_filter.mpr ⟨mem_univ y, hy⟩)
  have hpoint (x y : Ω) :
      T.b x y ≤ (if x ∈ A' then T.b x y else 0) + (if y ∈ A' then T.b x y else 0) := by
    by_cases hx : x ∈ A' <;> by_cases hy : y ∈ A'
    · simpa [hx, hy] using (le_add_of_nonneg_right (T.nonneg x y) :
        T.b x y ≤ T.b x y + T.b x y)
    · simp [hx, hy]
    · simp [hx, hy]
    · have hz : T.b x y = 0 :=
        le_antisymm (le_of_not_gt fun h => (htouch x y h).elim hx hy) (T.nonneg x y)
      simp [hz]
  have hfilter (a : Ω → Ω → ℝ) :
      (∑ x, ∑ y, if x ∈ A' then a x y else 0) = ∑ x ∈ A', ∑ y, a x y := by
    calc
      _ = ∑ x, if x ∈ A' then (∑ y, a x y) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ A' <;> simp [hx]
      _ = _ := by rw [← sum_filter]; simp
  have hcap : ρ ≤ ∑ x ∈ A', pstate.p x := by
    calc
      ρ ≤ ∑ x, ∑ y, T.b x y := T.mass
      _ ≤ ∑ x, ∑ y, ((if x ∈ A' then T.b x y else 0) + (if y ∈ A' then T.b x y else 0)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => hpoint x y
      _ = ∑ x ∈ A', ((∑ y, T.b x y) + ∑ y, T.b y x) := by
        simp only [sum_add_distrib]
        rw [hfilter T.b,
          sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset Ω)),
          hfilter (fun x y => T.b y x)]
      _ ≤ ∑ x ∈ A', pstate.p x := sum_le_sum fun x _ => T.cap x
  simp only [hπ, sum_const, nsmul_eq_mul] at hcap
  have hmul := mul_le_mul_of_nonneg_right hcap (Nat.cast_nonneg (α := ℝ) (Fintype.card Ω))
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_assoc, inv_mul_cancel₀ hcard, mul_one] at hmul
  exact (Nat.ceil_le.mpr hmul).trans_eq (stateWeight_sum S A)

private lemma trail_trace (hρ : 0 < ρ)
    (hπ : ∀ x, pstate.p x = (Fintype.card Ω : ℝ)⁻¹)
    (hf : ∀ d ∈ B, Nonempty (Flow pstate S (↑F) d ρ)) (U : Finset G) (hUB : U ⊆ B) :
    ∃ (x y : Ω) (P N : Finset G), P ⊆ U ∧ N ⊆ U ∧ Disjoint P N ∧
      ρ * U.card ≤ 4 * (P.card : ℝ) ∧
      ((∑ d ∈ P, d) - (∑ d ∈ N, d)) - (S y - S x) ∈ ball U.card F := by
  classical
  by_cases hU : U.Nonempty
  · let c := ⌊ρ * (U.card : ℝ) / 2⌋₊
    let d := ⌈ρ * (Fintype.card Ω : ℝ)⌉₊
    let V := univ.image S
    have hweight : (∑ a ∈ V, stateWeight S a) = Fintype.card Ω := by
      rw [← stateWeight_sum]
      change (univ.filter fun x => S x ∈ V).card = _
      rw [filter_true_of_mem (fun x _ => mem_image_of_mem S (mem_univ x)), card_univ]
    have hP : -signed F = signed F := by
      ext a
      constructor
      · intro ha
        obtain ⟨x, hx, rfl⟩ := mem_neg.mp ha
        exact neg_signed hx
      · intro ha
        simpa using neg_mem_neg (neg_signed ha)
    have hs (a : G) (ha : a ∈ U) : Color.WeightedSupply V (signed F) (stateWeight S) d a :=
      (hf a (hUB ha)).elim (weightedSupply_of_flow hπ)
    have hc : (c : ℝ) ≤ ρ * (U.card : ℝ) / 2 := Nat.floor_le (by positivity)
    have hcu : (c : ℝ) < ρ * (U.card : ℝ) := by
      have hpos := mul_pos hρ (Nat.cast_pos.mpr (card_pos.mpr hU) : 0 < (U.card : ℝ))
      linarith
    have hd : ρ * (Fintype.card Ω : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
    have hbudget : c * (∑ a ∈ V, stateWeight S a) < U.card * d := by
      rw [hweight]
      have h₁ := mul_lt_mul_of_pos_right hcu
        (Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card Ω : ℝ))
      have h₂ := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) U.card)
      have ht : (c : ℝ) * (Fintype.card Ω : ℝ) < (U.card : ℝ) * (d : ℝ) :=
        h₁.trans_le (by convert h₂ using 1 <;> ring)
      exact_mod_cast ht
    obtain ⟨T, hT, hcard, N, hN, hNcard, b, hb, e, he, heq⟩ :=
      Color.one_trail (x := id) hP hs hbudget
    obtain ⟨valy, hy, valx, hx, rfl⟩ := mem_sub.mp hb
    obtain ⟨y, _, rfl⟩ := mem_image.mp hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hx
    let P := T \ N
    have hcount : T.card ≤ 2 * P.card := by
      have h := card_sdiff_add_card_eq_card hN
      change (T \ N).card + N.card = T.card at h
      dsimp [P]
      omega
    refine ⟨x, y, P, N, sdiff_subset.trans hT, hN.trans hT, ?_, ?_, ?_⟩
    · exact disjoint_left.mpr (fun _ h hn => (mem_sdiff.mp h).2 hn)
    · have hf : ρ * (U.card : ℝ) / 2 < (c : ℝ) + 1 := Nat.lt_floor_add_one _
      have hTc : (T.card : ℝ) = (c : ℝ) + 1 := by exact_mod_cast hcard
      have hcount' : (T.card : ℝ) ≤ 2 * (P.card : ℝ) := by exact_mod_cast hcount
      linarith
    · have heq' : ((∑ a ∈ P, a) - (∑ a ∈ N, a)) - (S y - S x) = e := by
        dsimp [P]
        rw [sum_sdiff_eq_sub hN]
        change (∑ a ∈ T, a) = S y - S x + e + 2 • (∑ a ∈ N, a) at heq
        rw [heq]
        abel
      rw [heq']
      exact ball_mono (card_le_card hT) he
  · obtain ⟨x⟩ := ‹Nonempty Ω›
    rw [not_nonempty_iff_eq_empty.mp hU]
    exact ⟨x, x, ∅, ∅, subset_rfl, subset_rfl, by simp, by simp,
      by simpa using zero_ball 0 F⟩

private lemma record_exists (hr : 0 < ρ)
    (hπ : ∀ x, pstate.p x = (Fintype.card Ω : ℝ)⁻¹)
    (hf : ∀ d ∈ B, Nonempty (Flow pstate S (↑F) d ρ)) (w : Word B) :
    Nonempty (Record S F ρ w) := by
  obtain ⟨z,hz⟩ := popular w
  let U := B.filter (fun d => paint w d = z)
  have hu : U ⊆ B := filter_subset _ _
  obtain ⟨x,y,P,N,hp,hn,hd,hpay,herr⟩ := trail_trace hr hπ hf U hu
  refine ⟨⟨x,y,z,P,N,hp.trans hu,hn.trans hu,?_,hd,?_,ball_mono (card_le_card hu) herr⟩⟩
  · intro d h
    exact (mem_filter.mp (union_subset hp hn h)).2
  · have hb : (B.card:ℝ) ≤ 4 * U.card := by exact_mod_cast hz
    linarith [mul_le_mul_of_nonneg_left hb hr.le]

variable {w v : Word B}

private def Record.put (a : Record S F ρ w) (bits : ↥a.P → Bool) : Word B :=
  fun d => if h : d.val ∈ a.P then (true,bits ⟨d.val,h⟩)
    else if d.val ∈ a.N then (false,false) else w d

private lemma no_cross {a : Record S F ρ w} {b : Record S F ρ v}
    {i : ↥a.P → Bool} {j : ↥b.P → Bool} (he : a.put i = b.put j) :
    Disjoint a.P b.N := by
  refine disjoint_left.mpr ?_
  intro d hd hn
  have hn' := disjoint_left.mp b.dis.symm hn
  have ht := congrFun he ⟨d,a.pos hd⟩
  simp [Record.put,hd,hn,hn'] at ht

private lemma decode_word (hs : Separated B F L) (hl : B.card + B.card ≤ L)
    {a : Record S F ρ w} {b : Record S F ρ v}
    {i : ↥a.P → Bool} {j : ↥b.P → Bool}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z)
    (he : a.put i = b.put j) : w = v := by
  have heq : a.P ∪ b.N = b.P ∪ a.N := by
    apply hs _ (union_subset a.pos b.neg) _ (union_subset b.pos a.neg)
    rw [sum_union (no_cross he),sum_union (no_cross he.symm)]
    have ha := a.err
    rw [hx,hy] at ha
    convert ball_mono hl (ball_sub ha b.err) using 1 <;> abel
  have hp : a.P = b.P := by
    ext d
    have h := Finset.ext_iff.mp heq d
    simp only [mem_union] at h
    exact ⟨fun hd => (h.mp (.inl hd)).resolve_right (disjoint_left.mp a.dis hd),
      fun hd => (h.mpr (.inl hd)).resolve_right (disjoint_left.mp b.dis hd)⟩
  have hn : a.N = b.N := by
    ext d
    have h := Finset.ext_iff.mp heq d
    simp only [mem_union] at h
    exact ⟨fun hd => (h.mpr (.inr hd)).resolve_left (disjoint_left.mp a.dis.symm hd),
      fun hd => (h.mp (.inr hd)).resolve_left (disjoint_left.mp b.dis.symm hd)⟩
  funext d
  by_cases hm : d.val ∈ a.P ∪ a.N
  · have hm' : d.val ∈ b.P ∪ b.N := by rwa [← hp,← hn]
    have hh := (a.mono _ hm).trans (hz.trans (b.mono _ hm').symm)
    simpa [paint,d.property] using hh
  · have hP : d.val ∉ a.P := fun h => hm (mem_union_left _ h)
    have hN : d.val ∉ a.N := fun h => hm (mem_union_right _ h)
    have hP' : d.val ∉ b.P := by rwa [← hp]
    have hN' : d.val ∉ b.N := by rwa [← hn]
    simpa [Record.put,hP,hN,hP',hN'] using congrFun he d

private lemma Record.put_injective (a : Record S F ρ w) : Function.Injective a.put := by
  intro i j he
  funext d
  simpa [Record.put,d.property] using congrFun he ⟨d.val, a.pos d.property⟩

/-- A separated family of directions admits a record with one bit per
positive color of a fresh trail. -/
theorem trail_separated_count (hs : Separated B F L) (hl : B.card + B.card ≤ L)
    (hr : 0 < ρ) (hπ : ∀ x, pstate.p x = (Fintype.card Ω : ℝ)⁻¹)
    (hf : ∀ d ∈ B, Nonempty (Flow pstate S (↑F) d ρ)) :
    ∃ q : ℕ, ρ * B.card ≤ 16 * (q:ℝ) ∧ 2^q ≤ (Fintype.card Ω)^2 * 4 := by
  classical
  let a (w : Word B) := Classical.choice (record_exists hr hπ hf w)
  obtain ⟨u,_,hu⟩ := univ.exists_min_image (fun w => (a w).P.card) univ_nonempty
  let q := (a u).P.card
  refine ⟨q,(a u).pay,?_⟩
  have hi (w : Word B) : Nonempty ((Fin q → Bool) ↪ (↥(a w).P → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact Nat.pow_le_pow_right (by simp) (hu w (mem_univ _))
  let e (w : Word B) := Classical.choice (hi w)
  let f : Word B × (Fin q → Bool) → (Ω × Ω × Colour) × Word B := fun t =>
    (((a t.1).x,(a t.1).y,(a t.1).z), (a t.1).put (e t.1 t.2))
  have hinj : Function.Injective f := by
    rintro ⟨w,i⟩ ⟨v,j⟩ he
    simp only [f, Prod.mk.injEq] at he
    obtain ⟨⟨hx,hy,hz⟩,he⟩ := he
    have hw : w = v := decode_word hs hl hx hy hz he
    subst v
    have h := (e w).injective ((a w).put_injective he)
    rw [h]
  have hc := Fintype.card_le_of_injective f hinj
  have bits : Fintype.card (Fin q → Bool) = 2^q := by simp
  have extra : Fintype.card (Ω × Ω × Colour) = (Fintype.card Ω)^2 * 4 := by
    simp [Colour,pow_two,mul_assoc]
  rw [Fintype.card_prod,Fintype.card_prod,bits,extra,mul_comm (Fintype.card (Word B))] at hc
  exact Nat.le_of_mul_le_mul_right hc Fintype.card_pos

variable {α : Type*} [Fintype α] [DecidableEq α] {k r n : ℕ} [NeZero k]

private lemma row_point {ω : Type*} [Fintype ω] {p : Law α} {v : α → G}
    {C : ℝ} {d : G} (h : Many.Rows ω p v r k C F d) :
    ∃ a b : Fin r → α, d - ((∑ i, v (b i)) - ∑ i, v (a i)) ∈ F := by
  obtain ⟨P,a,b,_,_,he⟩ := h
  have hw : Nonempty ω := by
    by_contra h
    letI : IsEmpty ω := ⟨fun w => h ⟨w⟩⟩
    have ht := P.total
    simp at ht
  obtain ⟨w⟩ := hw
  exact ⟨a w,b w,he w⟩

omit [DecidableEq α] [NeZero k] in
private lemma row_card (v : α → G) (hn : 2 ≤ n) (hα : Fintype.card α ≤ 2*n)
    (hs : Separated B F (2*n^(4*r)))
    (hr : ∀ d ∈ B, ∃ a b : Fin r → α, d - ((∑ i, v (b i)) - ∑ i, v (a i)) ∈ F) :
    B.card ≤ n^(4*r) := by
  classical
  let t (a : Fin r → α) := ∑ i, v (a i)
  let T := univ.image t
  have ht : T.card ≤ n^(2*r) := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (hα.trans (by rw [sq]; exact Nat.mul_le_mul_right n hn)) _
  have hL : 1 + 1 ≤ 2*n^(4*r) := by
    have : 1 ≤ n^(4*r) := one_le_pow₀ (by omega)
    omega
  have hw (d) (hd : d ∈ B) : ∃ z ∈ T - T, d-z ∈ F := by
    obtain ⟨a,b,h⟩ := hr d hd
    exact ⟨t b - t a,sub_mem_sub (mem_image_of_mem t (mem_univ b))
      (mem_image_of_mem t (mem_univ a)),h⟩
  have hcard : B.card ≤ (T-T).card := by
    choose! f hf he using hw
    apply card_le_card_of_injOn f
    · exact fun d hd => hf d hd
    intro d hd e he' h
    have hsub := ball_sub (ball_one (he d hd)) (ball_one (he e he'))
    rw [h,sub_sub_sub_cancel_right] at hsub
    have hpair := hs {d} (singleton_subset_iff.mpr hd) {e} (singleton_subset_iff.mpr he')
      (by simpa using ball_mono hL hsub)
    simpa using hpair
  calc
    B.card ≤ (T-T).card := hcard
    _ ≤ n^(2*r) * n^(2*r) := card_sub_le.trans (Nat.mul_le_mul ht ht)
    _ = n^(4*r) := by rw [← pow_add]; congr 1; omega

omit [AddCommGroup G] [DecidableEq G] [DecidableEq α] in
private lemma rank_estimate {q : ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hn : 2 ≤ n) (hr : 0 < r) (hα : Fintype.card α ≤ 2*n)
    (hpay : 1 / (2 * (2 * H)) * B.card ≤ 16 * (q:ℝ))
    (hq : 2^q ≤ Fintype.card (Many.Lists k r α)^2 * 4) :
    (2*(B.card:ℝ)+1) * (((4*r+6:ℕ):ℝ)+1) * log (2*n) ≤
      (r:ℝ) * (1000 * (4*(r:ℝ)+6) * H) * k * log (2*n)^2 := by
  have hH' : 0 < H := by linarith
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (NeZero.pos k)
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have ht := log_two_mul hn
  have ht' : 0 < log (2*n) := by linarith
  let t := (r:ℝ) * k * log (2*n)
  have ht1 : 1 ≤ t := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hr' hk') ht
  have hc : Fintype.card (Many.Lists k r α) ≤ ((2*n)^k)^r := by
    simp only [Many.Lists,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left hα _) _
  have hpow : (2:ℝ)^q ≤ (((2*(n:ℝ))^k)^r)^2 * 4 := by
    exact_mod_cast hq.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _))
  have hh := log_le_log (by positivity) hpow
  rw [log_mul (by positivity) (by norm_num),log_pow,log_pow,log_pow,log_pow] at hh
  push_cast at hh
  have hl : (1:ℝ)/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
    rw [log_inv] at h
    linarith
  have hlog4 : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow] <;> norm_num
  have hshift : ((q:ℝ) - 2) * log 2 ≤ 2*t := by
    rw [hlog4] at hh
    dsimp [t]
    linarith only [hh]
  have hq' : (q:ℝ) ≤ 6*t := by
    by_cases hq2 : (2:ℝ) ≤ q
    · have h := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hq2)
      linarith only [h, hshift, ht1]
    · linarith only [hq2, ht1]
  have hb : (B.card:ℝ) ≤ 384*H*t := by
    rw [one_div,inv_mul_le_iff₀ (by positivity)] at hpay
    linarith [mul_le_mul_of_nonneg_left hq' hH'.le]
  have h1 := one_le_mul_of_one_le_of_one_le hH ht1
  have h2 : 2*(B.card:ℝ)+1 ≤ 800 * H * t := by linarith
  have h3 : (((4*r+6:ℕ):ℝ)+1) ≤ (5/4 : ℝ) * (4*(r:ℝ)+6) := by push_cast; linarith
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h2 h3 (by positivity)
    (by have : 0 < t := by linarith
        positivity)) ht'.le).trans
  unfold t
  exact le_of_eq (by ring)

/-- Quadratic logarithmic cost for polynomially many signed sums.
The only polynomial radius needed for separation comes from the raw
row alphabet, independently of the number of slots. -/
theorem span_bound_uniform {ω : G → Type*} [∀ d, Fintype (ω d)]
    [Nonempty α] (p : Law α) (hp : ∀ x, p.p x = (Fintype.card α : ℝ)⁻¹)
    (v : α → G) (D E : Finset G) {C : ℝ} {b : ℕ}
    (hn : 2 ≤ n) (hC : 1 ≤ C) (hα : Fintype.card α ≤ 2*n)
    (ins : ∀ d ∈ D, d ≠ 0 → Many.Rows (ω d) p v r k C (ball (n^b) E) d) :
    ∃ Z : Finset G, ball (n^4) D ⊆ Z + ball (n^(4*r+6+b)) E ∧
      log Z.card ≤ (r:ℝ) * (1000 * (4*(r:ℝ)+6) * (2^r*C)) * k * log (2*n)^2 := by
  let F := ball (n^b) E
  by_cases hzero : r = 0
  · subst r
    have hi : D ⊆ signed F := by
      intro d hd
      by_cases h : d = 0
      · rw [h]; exact zero_signed _
      obtain ⟨a,c,he⟩ := row_point (ins d hd h)
      apply mem_signed
      simpa [F] using he
    refine ⟨{0},?_,by simp⟩
    rw [show ({0}:Finset G) = 0 from rfl, zero_add]
    apply (ball_inclusion hi).trans
    apply (balls_mul E _ _).trans
    apply ball_mono
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  let H := (2:ℝ)^r*C
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hC
  have hH' : 0 < H := by linarith
  let L := 2*n^(4*r)
  obtain ⟨B,hB,hs,hz,hd⟩ := maximal_basis D F L
  have hrow (d) (h : d ∈ B) := ins d (hB h) (fun e => hz (e ▸ h))
  have hb := row_card v hn hα hs (fun d h => row_point (hrow d h))
  have hl : B.card + B.card ≤ L := by unfold L; omega
  let μ := (p.iid k).iid r
  let S : Many.Lists k r α → G := Many.value v
  have hf : ∀ d ∈ B, Nonempty (Flow μ S (↑F) d (1 / (2*(2*H)))) := by
    intro d h
    obtain ⟨P,a,c,ha,hc,he⟩ := hrow d h
    exact ⟨(Many.insertion v (↑F) d ha hc he).flow (by change 0 < 2 * H; positivity)⟩
  have hμ (x : Many.Lists k r α) : μ.p x = (Fintype.card (Many.Lists k r α) : ℝ)⁻¹ := by
    simp [μ, Law.iid, hp, Many.Lists, Finset.prod_const, Fintype.card_fun, Nat.cast_pow, inv_pow]
  obtain ⟨q,hpay,hq⟩ := trail_separated_count hs hl (by positivity) hμ hf
  have hi : n^4 * L ≤ n^(4*r+6) := by
    calc
      n^4 * L = 2 * n^(4+4*r) := by unfold L; rw [pow_add]; ac_rfl
      _ ≤ n^2 * n^(4+4*r) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = n^(4*r+6) := by rw [← pow_add]; congr 1; omega
  refine ⟨ball (n^(4*r+6)) B,?_,(power_ball_log B hn _).trans
    (rank_estimate hH hn (Nat.pos_of_ne_zero hzero) hα hpay hq)⟩
  apply (split_balls hd).trans
  apply add_subset_add
  · exact (balls_mul B _ _).trans (ball_mono ((Nat.mul_le_mul_left _ hl).trans hi))
  · apply (balls_mul F _ _).trans
    apply (ball_mono hi).trans
    rw [pow_add n _ b]
    exact balls_mul E _ _

end
end Green27.M4.Trail
