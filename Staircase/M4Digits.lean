import Staircase.M4Blocks

open Finset Real
open scoped Pointwise
namespace Green27.M4
variable {G : Type*} [AddCommGroup G] [DecidableEq G]
  {D E Z : Finset G} {n a c : ℕ}

lemma coefficients {x : G} (hx : x ∈ n • D) :
    ∃ f : G → ℕ, (∀ y, f y ≤ n) ∧ x = ∑ y ∈ D, f y • y := by
  induction n generalizing x with
  | zero =>
    simp at hx
    exact ⟨fun _ => 0,fun _ => le_rfl,by simp [hx]⟩
  | succ n ih =>
    rw [succ_nsmul] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    obtain ⟨f,hf,rfl⟩ := ih hu
    refine ⟨fun y => f y + if y = v then 1 else 0,fun y => ?_,?_⟩
    · have := hf y; dsimp only; split <;> omega
    · simp [add_smul,sum_add_distrib,ite_smul,hv]

lemma sum_ball {I : Finset G} {f : G → G} (h : ∀ y ∈ I, f y ∈ ball n D) :
    ∑ y ∈ I, f y ∈ ball (I.card*n) D := by
  induction I using Finset.induction_on with
  | empty => simpa using zero_ball 0 D
  | @insert a I ha ih =>
    rw [sum_insert ha,card_insert_of_notMem ha,add_mul,one_mul,add_comm (I.card*n)]
    exact ball_add (h _ (mem_insert_self ..))
      (ih fun y hy => h y (mem_insert_of_mem hy))

lemma scale_ball {x : G} (hx : x ∈ ball a D) : n • x ∈ ball (n*a) D := by
  induction n with
  | zero => rw [zero_smul]; exact zero_ball ..
  | succ n ih =>
    rw [succ_nsmul,add_mul,one_mul]
    exact ball_add ih hx

lemma digit_mem (hn : 4 ≤ n) (hd : D.card ≤ n^2) (f : G → ℕ) :
    (∑ y ∈ signed D, (f y % n) • y) ∈ ball (n^4) D := by
  have hs : (signed D).card ≤ n^3 := by
    have hi := card_insert_le 0 (D ∪ -D)
    have hu := card_union_le D (-D)
    rw [card_neg] at hu
    unfold signed
    have he := Nat.mul_le_mul_right (n^2) hn
    have hk : 1 ≤ n^2 := one_le_pow₀ (by omega)
    rw [show n^3 = n*n^2 by ring]
    omega
  apply ball_mono (show (signed D).card*n ≤ n^4 by rw [show n^4=n^3*n by ring]; gcongr)
  apply sum_ball
  intro y hy
  have hy' : y ∈ ball 1 D := by simpa [ball] using hy
  have hh := scale_ball (n := f y % n) hy'
  rw [mul_one] at hh
  exact ball_mono (Nat.mod_lt _ (by omega)).le hh

/-- The accumulated errors use at most (n^a - 1)n^c signed offsets. -/
lemma digit_cover (hn : 4 ≤ n) (hd : D.card ≤ n^2)
    (h : ball (n^4) D ⊆ Z + ball (n^c) E) (a : ℕ) :
    ∃ W : Finset G, W.card ≤ Z.card^a ∧
      ∀ f : G → ℕ, (∀ y, f y < n^a) →
        (∑ y ∈ signed D, f y • y) ∈ W + ball ((n^a-1)*n^c) E := by
  induction a with
  | zero =>
    refine ⟨{0},by simp,fun f hf => ?_⟩
    have he (y) : f y = 0 := by have := hf y; simp at this; exact this
    simp [he,ball]
  | succ a ih =>
    obtain ⟨W,hw,hW⟩ := ih
    refine ⟨Z + W.image (fun z => n • z), ?_, fun f hf => ?_⟩
    · rw [pow_succ']
      exact card_add_le.trans (Nat.mul_le_mul_left _ (card_image_le.trans hw))
    have hq (y) : f y / n < n^a :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [← pow_succ]; exact hf y)
    obtain ⟨u,hu,e,he,heq⟩ := mem_add.mp (h (digit_mem (by omega) hd f))
    obtain ⟨v,hv,b,hb,hbq⟩ := mem_add.mp (hW _ hq)
    have hc : n^c + n*((n^a-1)*n^c) ≤ (n^(a+1)-1)*n^c := by
      rw [← mul_assoc, ← one_add_mul, pow_succ']
      apply Nat.mul_le_mul_right
      have h1 : 1 ≤ n^a := one_le_pow₀ (by omega)
      have he : n*(n^a-1) + n = n*n^a := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h1]
      omega
    refine mem_add.mpr ⟨u+n • v,add_mem_add hu (mem_image_of_mem _ hv),
      e+n • b,ball_mono hc (ball_add he (scale_ball hb)),?_⟩
    rw [add_add_add_comm,← smul_add,heq,hbq,smul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rw [smul_smul,← add_smul,Nat.mod_add_div]

lemma ball_lift {E' : Finset G} (he : E' ⊆ E + signed D) :
    ball a E' ⊆ ball a E + ball a D := by
  have hs : signed E' ⊆ signed E + signed D := by
    have h1 : E' ⊆ signed E + signed D := he.trans
      (add_subset_add (fun x hx => mem_insert_of_mem (mem_union_left _ hx)) (Subset.refl _))
    intro x hx
    rcases mem_insert.mp hx with rfl | hh
    · exact mem_add.mpr ⟨_,zero_signed E,_,zero_signed D,add_zero _⟩
    rcases mem_union.mp hh with hh | hh
    · exact h1 hh
    obtain ⟨y,hy,rfl⟩ := mem_neg.mp hh
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (h1 hy)
    rw [neg_add]
    exact add_mem_add (neg_signed hu) (neg_signed hv)
  unfold ball
  rw [← smul_add]
  exact nsmul_subset_nsmul hs (by
    exact mem_add.mpr ⟨_,zero_signed E,_,zero_signed D,add_zero _⟩) le_rfl

theorem digit_cost {E' : Finset G} (hn : 4 ≤ n) (hd : D.card ≤ n^2)
    (h : ball (n^4) D ⊆ Z + ball (n^c) E) (he : E' ⊆ E + signed D) (a : ℕ) :
    log (ball (n^a) E').card ≤ log (ball (n^(a+(c+2))) E).card +
      ((a:ℝ)+1) * log Z.card := by
  obtain ⟨W,hW,hw⟩ := digit_cover hn hd h (a+1)
  have hb : ball (n^a) E' ⊆ ball (n^(a+(c+2))) E + W := by
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp (ball_lift he hx)
    obtain ⟨f,hf,rfl⟩ := coefficients hv
    have ht : n^a < n^(a+1) := by
      rw [pow_succ]; exact lt_mul_of_one_lt_right (pow_pos (by omega) _) (by omega)
    obtain ⟨z,hz,e,he',heq⟩ := mem_add.mp (hw f fun y => (hf y).trans_lt ht)
    have hlen : n^a + (n^(a+1)-1)*n^c ≤ n^(a+(c+2)) := by
      have hl : n^a ≤ n^(a+1+c) := Nat.pow_le_pow_right (by omega) (by omega)
      have hl' := Nat.mul_le_mul_right (n^c) (Nat.sub_le (n^(a+1)) 1)
      rw [← pow_add] at hl'
      rw [show a+(c+2) = a+1+c+1 by omega,pow_succ n (a+1+c)]
      have hh := Nat.mul_le_mul_left (n^(a+1+c)) hn
      omega
    rw [← heq,add_left_comm u z e,add_comm z (u+e)]
    exact add_mem_add (ball_mono hlen (ball_add hu he')) hz
  have hpos : (0:ℝ) < (ball (n^a) E').card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨0,zero_ball ..⟩)
  have hm := (card_le_card hb).trans (card_add_le.trans (Nat.mul_le_mul_left _ hW))
  have hpos' := hpos.trans_le (Nat.cast_le.mpr hm)
  apply (log_le_log hpos (Nat.cast_le.mpr hm)).trans
  rw [Nat.cast_mul] at hpos' ⊢
  rw [log_mul (left_ne_zero_of_mul hpos'.ne') (right_ne_zero_of_mul hpos'.ne'),
    Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one]

end Green27.M4
