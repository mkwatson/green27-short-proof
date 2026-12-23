module

public import SpotProgram.InverseGrid
public import SpotProgram.InverseLayout

@[expose] public section

/-!
# Keeping the inner obstruction under the addition of a frame

A scalar separates all two-sums of the old labels and the offsets.
If the old labels have small midpoint cliques, the only cost in the
number of contained sums is linear in the number of offsets.
-/
namespace Spot.Inverse
open Finset Green27 Square
open scoped Pointwise Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {F G A : Finset (ZMod p)} {a : ZMod p}

def SmallMid (G : Finset (ZMod p)) : Prop :=
  ∀ Y ⊆ G, (∀ x ∈ Y, ∀ y ∈ Y, ∃ z ∈ G, x+y=z+z) → Y.card ≤ 25

lemma zero_grid (hp : 2^128 ≤ p) :
    ∃ G : Finset (ZMod p), 0 ∈ G ∧ NoUniqueSums G ∧
      G.card ≤ (2*(Nat.log 2 p + 1))^2 ∧ SmallMid G := by
  have hq := (Fact.out : p.Prime)
  have hd := Binary.double_injective hq ((by decide : 3 ≤ 2^128).trans hp)
  obtain ⟨S,hs,hu,hc,hi⟩ := grid hp
  obtain ⟨w,hw⟩ := hs
  let G := S+{-w}
  have hg (x) (hx : x ∈ G) : w+x ∈ S := by
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    rw [mem_singleton.mp hv,show w+(u+ -w)=u by abel]
    exact hu
  refine ⟨G,mem_add.mpr ⟨w,hw,-w,mem_singleton_self _,add_neg_cancel _⟩,
    Blueprint.Boundary.thick hd hu _,by simpa [G],?_⟩
  intro Y hy hmid
  have he : Function.Injective (fun x : ZMod p => x+x) := fun x y => hd x y
  choose f hf using (Finite.surjective_of_injective he)
  change ∀ b, f b + f b = b at hf
  have hin : Function.Injective f := fun x y e => by
    simpa only [hf] using congrArg (fun x : ZMod p => x+x) e
  rw [← card_image_of_injective Y hin]
  apply hi w
  intro x hx y hy'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy'
  obtain ⟨z,hz,ez⟩ := hmid u hu v hv
  have he : f u+f v=z := hd _ _ (by
    rw [add_add_add_comm,hf,hf,ez])
  rw [he]
  exact hg z hz

lemma scaled (ha : a ≠ 0) (hg : NoUniqueSums G) :
    NoUniqueSums (G.image (a*·)) := by
  intro x hx y hy
  obtain ⟨x,hx₀,rfl⟩ := mem_image.mp hx
  obtain ⟨y,hy₀,rfl⟩ := mem_image.mp hy
  obtain ⟨u,hu,v,hv,e,h⟩ := hg x hx₀ y hy₀
  exact ⟨_,mem_image_of_mem (a*·) hu,_,mem_image_of_mem (a*·) hv,by rw [← mul_add,e,mul_add],
    fun he => h (he.imp (fun h => ⟨mul_left_cancel₀ ha h.1,mul_left_cancel₀ ha h.2⟩)
      (fun h => ⟨mul_left_cancel₀ ha h.1,mul_left_cancel₀ ha h.2⟩))⟩

lemma separates (hg : 0 ∈ G) (hp : ((F.card^2+G.card^2)^4) < p) :
    ∃ a : ZMod p, a ≠ 0 ∧ Set.InjOn (code a) ↑((F+F) ×ˢ (G+G)) := by
  let S := (F+F) ∪ (G+G)
  have hh : S.card ≤ F.card^2+G.card^2 := by
    rw [sq,sq]
    exact (card_union_le _ _).trans (Nat.add_le_add card_add_le card_add_le)
  have hn : S.Nonempty := ⟨_,mem_union_right _ (add_mem_add hg hg)⟩
  obtain ⟨a,ha,hi⟩ := slope hn ((Nat.pow_le_pow_left hh _).trans_lt hp)
  refine ⟨a,ha,hi.mono ?_⟩
  exact fun _ h => mem_product.mpr ⟨mem_union_left _ (mem_product.mp h).1,
    mem_union_right _ (mem_product.mp h).2⟩

lemma small_projection (hp : 3 ≤ p) (hg : SmallMid G)
    (hi : Set.InjOn (code a) ↑((F+F) ×ˢ (G+G))) (hs : A ⊆ G.image (a*·) + F)
    (t : ZMod p) (C : Finset (ZMod p)) (hc : ∀ x ∈ C, ∀ y ∈ C, t+(x+y) ∈ A) :
    (C+C).card ≤ F.card * 625 := by
  have rep (x) (hx : x ∈ A) : ∃ u v, u ∈ F ∧ v ∈ G ∧ x=u+a*v := by
    obtain ⟨w,hw,u,hu,rfl⟩ := mem_add.mp (hs hx)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨_,_,hu,hv,add_comm _ _⟩
  choose! f g hf hv he using rep
  let d (x : ZMod p) := g (t+(x+x))
  let D := C.image d
  have mid (x) (hx : x ∈ C) (y) (hy : y ∈ C) :
      d x + d y = g (t+(x+y)) + g (t+(x+y)) := by
    have m (x y) (hx : x ∈ A) (hy : y ∈ A) :
        (f x + f y,g x + g y) ∈ (F+F) ×ˢ (G+G) :=
      mem_product.mpr ⟨add_mem_add (hf _ hx) (hf _ hy),add_mem_add (hv _ hx) (hv _ hy)⟩
    apply congrArg Prod.snd (hi (m _ _ (hc x hx x hx) (hc y hy y hy))
      (m _ _ (hc x hx y hy) (hc x hx y hy)) ?_)
    simp only [code,mul_add,add_add_add_comm (f _) (f _)]
    have h (x y) (hx : x ∈ A) (hy : y ∈ A) :
        f x + a*g x + (f y + a*g y) = x+y := by rw [← he x hx,← he y hy]
    rw [h _ _ (hc x hx x hx) (hc y hy y hy),h _ _ (hc x hx y hy) (hc x hx y hy)]
    abel
  have hd : D.card ≤ 25 := by
    refine hg _ (image_subset_iff.mpr fun x hx => hv _ (hc x hx x hx)) ?_
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hy
    exact ⟨_,hv _ (hc u hu v hv'),mid u hu v hv'⟩
  have hm (w) (hw : w ∈ C+C) : t+w ∈ A := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hw
    exact hc x hx y hy
  have hsize : (F ×ˢ (D+D)).card ≤ F.card*625 := by
    rw [card_product]
    exact Nat.mul_le_mul_left _ (card_add_le.trans (Nat.mul_le_mul hd hd))
  refine le_trans (card_le_card_of_injOn (fun w => (f (t+w),g (t+w)+g (t+w))) ?_ ?_) hsize
  · intro w hw
    refine mem_product.mpr ⟨hf _ (hm w hw),?_⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hw
    change g (t+(x+y)) + g (t+(x+y)) ∈ D+D
    rw [← mid x hx y hy]
    exact add_mem_add (mem_image_of_mem d hx) (mem_image_of_mem d hy)
  intro w hw z hz e
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
  have hh := Binary.double_injective (Fact.out : p.Prime) hp _ _ h₂
  exact add_left_cancel ((he _ (hm w hw)).trans
    ((congrArg₂ (fun u v => u+a*v) h₁ hh).trans (he _ (hm z hz)).symm))

end
end Spot.Inverse
