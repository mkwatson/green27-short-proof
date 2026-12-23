import Nonabelian.Swap
import CollisionWalk.Collision

/-! A sequence of requests gives a product of interleaved ratios.
We keep the exact order of the requests throughout. -/

open Finset
open scoped Classical
namespace Green27.Product
open Walk
noncomputable section
variable {G : Type} [Group G] {A B : Finset G}

def steps (A B : Finset G) (a : G) : Rule B := fun x y r =>
  ∃ c ∈ A, a*x.val = c*y.val ∧ r = if a = c then 0 else 1

def flat (B : Finset G) (nb : B.Nonempty) : Law B where
  p := fun _ => (B.card:ℝ)⁻¹
  positive := fun _ => inv_pos.mpr (Nat.cast_pos.mpr (card_pos.mpr nb))
  total := by
    have h : 0 < (B.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr nb)
    simp [h.ne']

/-- For a fixed input letter, restrict attention to sets of states
supporting at least one genuine change from every state of the set. -/
def RowBound (A B : Finset G) (a : G) (k : ℕ) : Prop :=
  ∀ T : Finset B, T.Nonempty →
    (∀ x ∈ T, ∃ y ∈ T, ∃ c ∈ A, a*x.val = c*y.val ∧ a ≠ c) → k ≤ T.card

lemma two_states (A B : Finset G) (a : G) : RowBound A B a 2 := by
  rintro T ⟨x,hx⟩ h
  obtain ⟨y,hy,c,_,e,ne⟩ := h x hx
  exact one_lt_card.mpr ⟨x,hx,y,hy,fun eq => ne (mul_right_cancel (by rwa [eq] at e))⟩

private lemma pay_row (nb : B.Nonempty) (rep : Repeats A B)
    {a : G} (ha : a ∈ A) {k : ℕ} (m : RowBound A B a k) :
    Pays (flat B nb) (steps A B a) ((k:ℝ)/B.card) := by
  have out (x : B) : ∃ y : B, ∃ c ∈ A, a*x.val = c*y.val ∧ a ≠ c := by
    obtain ⟨c,hc,y,hy,e,d⟩ := rep a ha _ x.property
    exact ⟨⟨y,hy⟩,c,hc,e,d⟩
  choose f hf using out
  let stable (T : Finset B) := T.Nonempty ∧ ∀ x ∈ T, f x ∈ T
  have ne : (univ.powerset.filter stable).Nonempty := by
    obtain ⟨b,hb⟩ := nb
    exact ⟨univ,mem_filter.mpr ⟨mem_powerset.mpr subset_rfl,⟨⟨b,hb⟩,mem_univ _⟩,
      fun _ _ => mem_univ _⟩⟩
  obtain ⟨T,ht,least⟩ := (univ.powerset.filter stable).exists_min_image card ne
  obtain ⟨nt,closed⟩ := (mem_filter.mp ht).2
  have sub : T.image f ⊆ T := image_subset_iff.mpr closed
  have eq : T.image f = T := eq_of_subset_of_card_le sub (least _
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),nt.image f,
      fun _ h => mem_image_of_mem f (sub h)⟩))
  have size := m T nt (fun x hx => ⟨f x,closed x hx,hf x⟩)
  let F (x : B) := if x ∈ T then f x else x
  have onto : Function.Surjective F := by
    intro y
    by_cases hy : y ∈ T
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp (eq.symm ▸ hy : y ∈ T.image f)
      exact ⟨x,ite_eq_left hx⟩
    exact ⟨y,ite_eq_right hy⟩
  let σ := Equiv.ofBijective F ⟨Finite.injective_iff_surjective.mpr onto,onto⟩
  let g (x : B) : ℝ := if x ∈ T then 1 else 0
  apply pays_of_transport (flat B nb) _ _ (flat B nb).p id σ g
  · exact fun x => ((flat B nb).positive x).le
  · intro v; rfl
  · intro v
    exact Equiv.sum_comp σ (fun x => (B.card:ℝ)⁻¹ * v x)
  · intro x _
    change ∃ c ∈ A, a*x.val = c*(F x).val ∧ g x = _
    by_cases hx : x ∈ T
    · obtain ⟨c,hc,e,d⟩ := hf x
      exact ⟨c,hc,by simpa [F,hx] using e,by simp [g,hx,d]⟩
    exact ⟨a,ha,by simp [F,hx],by simp [g,hx]⟩
  · have h : (∑ x : B, g x) = T.card := by
      unfold g; rw [← sum_filter,filter_mem_eq_inter,univ_inter]; simp
    change (k:ℝ)/B.card ≤ ∑ x : B, (B.card:ℝ)⁻¹ * g x
    rw [← mul_sum,h,mul_comm,← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr size) (by positivity)

/-- Hamming distance for words of equal length. -/
def changes : List G → List G → ℕ
  | a::l, c::r => (if a = c then 0 else 1) + changes l r
  | _, _ => 0

def ratios : List G → List G → G
  | a::l, c::r => (a⁻¹*c) * ratios l r
  | _, _ => 1

private lemma decode {l : List G} {x y : B} {r : ℝ} (p : Route (steps A B) l x y r) :
    ∃ u : List G, u.length = l.length ∧ (∀ a ∈ u, a ∈ A) ∧
      ratios l u * y.val = x.val ∧ r = changes l u := by
  induction p with
  | nil x => exact ⟨[],rfl,by simp,by simp [ratios],by simp [changes]⟩
  | @cons a l x y z r b s _ ih =>
    obtain ⟨u,len,sub,eq,ct⟩ := ih
    obtain ⟨c,hc,e,rfl⟩ := s
    refine ⟨c::u,by simp [len],by simpa using And.intro hc sub,?_,?_⟩
    · rw [ratios,mul_assoc,eq,mul_assoc,← e,inv_mul_cancel_left]
    · simp [changes,ct]

/-- Simultaneous ordered ratio obstruction. Any endpoint scores are allowed.
No commuting of requests, increments or states occurs here. -/
theorem ratio_walk (nb : B.Nonempty) (h : Repeats A B) (l : List G)
    (sub : ∀ a ∈ l, a ∈ A) (k : G → ℕ) (m : ∀ a ∈ l, RowBound A B a (k a))
    (s t : B → ℝ) :
    ∃ x y : B, ∃ u : List G, u.length = l.length ∧ (∀ c ∈ u, c ∈ A) ∧
      ratios l u = x.val*y.val⁻¹ ∧
      ((∑ b, s b) + ((l.map k).sum:ℝ) + ∑ b, t b) / B.card ≤
        s x + changes l u + t y := by
  let q (a : G) := (k a:ℝ)/B.card
  obtain ⟨x,y,r,p,e⟩ := collisionWalk (flat B nb) (steps A B) q l
    (fun a ha => pay_row nb h (sub a ha) (m a ha)) s t
  obtain ⟨u,len,mem,eq,ct⟩ := decode p
  refine ⟨x,y,u,len,mem,(mul_inv_eq_iff_eq_mul.mpr eq.symm).symm,?_⟩
  have val (w : List G) : (w.map q).sum = ((w.map k).sum:ℝ)/B.card := by
    induction w with
    | nil => simp
    | cons a w ih => simp only [List.map_cons,List.sum_cons,Nat.cast_add,ih,add_div,q]
  rw [ct,val] at e
  change (∑ b, (B.card:ℝ)⁻¹ * s b) + _ + (∑ b, (B.card:ℝ)⁻¹ * t b) ≤ _ at e
  rw [← mul_sum,← mul_sum] at e
  rw [add_div,add_div]
  simpa only [div_eq_mul_inv,mul_comm] using e

omit [Group G] in
lemma changes_le (l u : List G) : changes l u ≤ l.length := by
  induction l generalizing u with
  | nil => simp [changes]
  | cons a l ih =>
    cases u with
    | nil => simp [changes]
    | cons c u =>
      have := ih u
      rw [changes,List.length_cons]
      split <;> omega

/-- Forbidden endpoints cost at most one word length apiece. -/
theorem avoid_endpoints (nb : B.Nonempty) (h : Repeats A B) (l : List G)
    (sub : ∀ a ∈ l, a ∈ A) (k : G → ℕ) (m : ∀ a ∈ l, RowBound A B a (k a))
    (X Y : Finset B) (budget : l.length * (X.card + Y.card) < (l.map k).sum) :
    ∃ x y : B, x ∉ X ∧ y ∉ Y ∧ ∃ u : List G, u.length = l.length ∧
      (∀ c ∈ u, c ∈ A) ∧ ratios l u = x.val*y.val⁻¹ ∧
      (l.map k).sum ≤ B.card * changes l u + l.length * (X.card + Y.card) := by
  let fee (Z : Finset B) (x : B) : ℝ := if x ∈ Z then -(l.length:ℝ) else 0
  have total (Z : Finset B) : ∑ x, fee Z x = -(l.length:ℝ) * Z.card := by
    unfold fee
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    simp [mul_comm]
  have nonpos (Z : Finset B) (x : B) : fee Z x ≤ 0 := by
    unfold fee
    split <;> simp
  obtain ⟨x,y,u,len,mem,e,score⟩ := ratio_walk nb h l sub k m (fee X) (fee Y)
  rw [total,total] at score
  have pos : (0:ℝ) < B.card := Nat.cast_pos.mpr (card_pos.mpr nb)
  have room : (l.length:ℝ) * (X.card + (Y.card:ℝ)) < (l.map k).sum := by exact_mod_cast budget
  have win : 0 < fee X x + (changes l u:ℝ) + fee Y y :=
    lt_of_lt_of_le (div_pos (by linarith) pos) score
  have cap : (changes l u:ℝ) ≤ l.length := by exact_mod_cast changes_le l u
  have hx : x ∉ X := by
    intro bad
    rw [show fee X x = -(l.length:ℝ) from ite_eq_left bad] at win
    linarith [nonpos Y y]
  have hy : y ∉ Y := by
    intro bad
    rw [show fee Y y = -(l.length:ℝ) from ite_eq_left bad] at win
    linarith [nonpos X x]
  refine ⟨x,y,hx,hy,u,len,mem,e,?_⟩
  rw [show fee X x = 0 from ite_eq_right hx,show fee Y y = 0 from ite_eq_right hy,
    zero_add,add_zero,div_le_iff₀ pos] at score
  have bound : ((l.map k).sum:ℝ) ≤ B.card * (changes l u:ℝ) +
      (l.length:ℝ) * (X.card + (Y.card:ℝ)) := by linarith
  exact_mod_cast bound

end
end Green27.Product
