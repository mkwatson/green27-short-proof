module

public import SpotProgram.InverseAxis
public import SpotProgram.SharpProfile

@[expose] public section

/-!
# Separated binary grids

Pair sums recover both coordinate sums. This bounds the size of any
translated self-sum contained in the square.
-/
namespace Spot.Inverse
open Green27 Square Finset Real
open scoped Pointwise Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {A B S C : Finset (ZMod p)}
  {a : ZMod p} {f g : ZMod p → ZMod p}

def Reads (A S : Finset (ZMod p)) (f : ZMod p → ZMod p) : Prop :=
  (∀ x ∈ A, f x ∈ S) ∧ ∀ x ∈ A, ∀ y ∈ A, ∀ u ∈ A, ∀ v ∈ A, x+y=u+v →
    f x+f y=f u+f v

lemma coords (hi : Set.InjOn (code a) ↑((S+S) ×ˢ (S+S))) :
    ∃ f g, Reads (square S a) S f ∧ Reads (square S a) S g ∧
      ∀ x ∈ square S a, x=f x+a*g x := by
  have h : ∀ x ∈ square S a, ∃ i j, i ∈ S ∧ j ∈ S ∧ x=i+a*j := by
    intro x hx
    obtain ⟨⟨i,j⟩,hij,rfl⟩ := mem_image.mp hx
    exact ⟨i,j,(mem_product.mp hij).1,(mem_product.mp hij).2,rfl⟩
  choose! f g hf hg he using h
  have reads (x) (hx : x ∈ square S a) (y) (hy : y ∈ square S a)
      (u) (hu : u ∈ square S a) (v) (hv : v ∈ square S a) (e : x+y=u+v) :
      (f x+f y,g x+g y) = (f u+f v,g u+g v) := by
    have mem (x) (hx : x ∈ square S a) (y) (hy : y ∈ square S a) :
        (f x+f y,g x+g y) ∈ (S+S) ×ˢ (S+S) := mem_product.mpr
      ⟨add_mem_add (hf x hx) (hf y hy),add_mem_add (hg x hx) (hg y hy)⟩
    refine hi (mem x hx y hy) (mem u hu v hv) ?_
    change f x + f y + a * (g x + g y) = f u + f v + a * (g u + g v)
    rw [he x hx,he y hy,he u hu,he v hv] at e
    linear_combination e
  exact ⟨f,g,⟨hf,fun x hx y hy u hu v hv e => congrArg Prod.fst
    (reads x hx y hy u hu v hv e)⟩,⟨hg,fun x hx y hy u hu v hv e => congrArg Prod.snd
      (reads x hx y hy u hu v hv e)⟩,he⟩

lemma axis_image (hp : 3 ≤ p) (hs : S ⊆ Binary.seed p)
    (hf : Reads A S f) (t : ZMod p) (hc : ∀ x ∈ C, ∀ y ∈ C, t+(x+y) ∈ A) :
    (C.image (fun x => f (t+(x+x)))).card ≤ 5 := by
  refine small_axis hp hs (image_subset_iff.mpr fun x hx => hf.1 _ (hc x hx x hx)) ?_
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have h := hc u hu v hv
  exact ⟨_,hf.1 _ h,hf.2 _ (hc u hu u hu) _ (hc v hv v hv) _ h _ h (by abel)⟩

lemma inner_bound (hp : 3 ≤ p) (hs : S ⊆ Binary.seed p)
    (hf : Reads A S f) (hg : Reads A S g) (he : ∀ x ∈ A, x=f x+a*g x)
    (t : ZMod p) (hc : ∀ x ∈ C, ∀ y ∈ C, t+(x+y) ∈ A) :
    C.card ≤ 25 := by
  let d (x : ZMod p) := t+(x+x)
  refine le_trans ?_ (show ((C.image (f ∘ d)) ×ˢ (C.image (g ∘ d))).card ≤ 25 by
    rw [card_product]
    exact Nat.mul_le_mul (axis_image hp hs hf t hc) (axis_image hp hs hg t hc))
  refine card_le_card_of_injOn (fun x => (f (d x),g (d x))) (fun x hx => mem_product.mpr
    ⟨mem_image_of_mem (f ∘ d) hx,mem_image_of_mem (g ∘ d) hx⟩) ?_
  intro x hx y hy e
  have hh : d x=d y := (he _ (hc x hx x hx)).trans
    ((congrArg (code a) e).trans (he _ (hc y hy y hy)).symm)
  exact Binary.double_injective (Fact.out : p.Prime) hp _ _ (add_left_cancel hh)

private lemma log_room {l : ℕ} (hl : 128 ≤ l) : (2*(l+1))^8 < 2^l := by
  have linear (n : ℕ) : 16*(8+n+1) ≤ 2^(8+n) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [show 8+(n+1) = (8+n)+1 by omega, pow_succ]
      omega
  have hq : 8 ≤ l/16 := by omega
  have bound : 2*(l+1) ≤ 2^(l/16+1) := by
    rw [pow_succ]
    have h := linear (l/16-8)
    rw [show 8+(l/16-8) = l/16 by omega] at h
    omega
  refine (Nat.pow_le_pow_left bound _).trans_lt ?_
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem grid (hp : 2^128 ≤ p) :
    ∃ A : Finset (ZMod p), A.Nonempty ∧ NoUniqueSums A ∧
      A.card ≤ (2*(Nat.log 2 p + 1))^2 ∧
      ∀ t, ∀ C : Finset (ZMod p), (∀ x ∈ C, ∀ y ∈ C, t+(x+y) ∈ A) → C.card ≤ 25 := by
  have hq := (Fact.out : p.Prime)
  have hp3 := (by decide : 3 ≤ 2^128).trans hp
  obtain ⟨S,hS,hcore⟩ := core hp3
  have hsize := (card_le_card hS).trans (Binary.card_le p)
  have hl : 128 ≤ Nat.log 2 p := (Nat.le_log_iff_pow_le (by decide) hq.ne_zero).mpr hp
  have hpow : (S+S).card^4 < p := calc
    _ ≤ (S.card*S.card)^4 := Nat.pow_le_pow_left card_add_le _
    _ = S.card^8 := by rw [← sq, ← pow_mul]
    _ ≤ (2*(Nat.log 2 p+1))^8 := Nat.pow_le_pow_left hsize _
    _ < 2^(Nat.log 2 p) := log_room hl
    _ ≤ p := Nat.pow_log_le_self _ hq.ne_zero
  obtain ⟨a,ha,hi⟩ := slope (hcore.nonempty.add hcore.nonempty) hpow
  obtain ⟨o,ho⟩ := hcore.nonempty
  have hi₁ : Set.InjOn (code a) ↑(S ×ˢ S) := by
    rintro ⟨x,y⟩ hxy ⟨u,v⟩ huv e
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have eq := hi (x₁ := (x+o,y+o)) (x₂ := (u+o,v+o))
      (mem_product.mpr ⟨add_mem_add hx ho, add_mem_add hy ho⟩)
      (mem_product.mpr ⟨add_mem_add hu ho, add_mem_add hv ho⟩) (by
        dsimp [code] at e ⊢
        linear_combination e)
    exact Prod.ext (add_right_cancel (congrArg Prod.fst eq))
      (add_right_cancel (congrArg Prod.snd eq))
  have hcard : (square S a).card = S.card^2 := by
    rw [square, card_image_of_injOn hi₁, card_product, sq]
  obtain ⟨f,g,hf,hg,he⟩ := coords hi
  exact ⟨square S a, ⟨_, mem_square ho ho⟩, square_noUnique hcore ha hi₁,
    hcard.le.trans (Nat.pow_le_pow_left hsize 2), fun t C hc => inner_bound hp3 hS hf hg he t hc⟩

end
end Spot.Inverse
