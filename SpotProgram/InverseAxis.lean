module

public import SpotProgram.InverseSeed

@[expose] public section

/-!
# The signed binary quotient alphabet

Two copies of a lacunary set and one zero suffice. A set of its points
whose mutual midpoints are still in the alphabet has at most five points.
-/
namespace Spot.Inverse
open Green27 Finset
open scoped Pointwise Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {x y u v : ZMod p} {S : Finset (ZMod p)}

lemma bounds {a : ℕ} (ha : a ∈ Q p) :
    0 < a ∧ 2*a ≤ p ∧ (a = p/2 ∨ 4*a ≤ p) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,hj⟩ := mem_erase.mp hi
  rw [mem_range] at hj
  have hp := (Fact.out : p.Prime).pos
  have hu : 2^i ≤ p := (Nat.pow_le_pow_right (by decide) (show i ≤ Nat.log 2 p by omega)).trans
    (Nat.pow_log_le_self _ hp.ne')
  refine ⟨Nat.div_pos hu (by positivity),?_,?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 1 ≤ i by omega))).trans (Nat.mul_div_le _ _)
  by_cases he : i = 1
  · left; simp [he]
  right
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 2 ≤ i by omega))).trans (Nat.mul_div_le _ _)

omit [Fact p.Prime] in
lemma gap {a b : ℕ} (ha : a ∈ Q p) (hb : b ∈ Q p) (hl : a < b) : 2*a ≤ b := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have h : j+1 ≤ i := by
    by_contra! he
    exact hl.not_ge (Nat.div_le_div_left
      (Nat.pow_le_pow_right (by decide) (show i ≤ j by omega)) (by positivity))
  rw [mul_comm]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp
  rw [Nat.div_div_eq_div_mul,← pow_succ]
  exact Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) h) (by positivity)

lemma split_sign (hx : x ∈ Binary.seed p) : x = 0 ∨ x ∈ pos p ∨ -x ∈ pos p := by
  simpa [Binary.seed, mem_neg', or_assoc] using hx

lemma odd_bounds (hp : 3 ≤ p) : 2*(p/2)+1 = p := by
  have ho := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  obtain ⟨k,hk⟩ := ho
  omega

lemma sum_eq {a b c d : ℕ} (hp : 3 ≤ p) (ha : a ∈ Q p) (hb : b ∈ Q p)
    (hc : c ∈ Q p) (hd : d ∈ Q p)
    (he : (a : ZMod p) + b = (c : ZMod p) + d) : a+b = c+d := by
  have := bounds ha
  have := bounds hb
  have := bounds hc
  have := bounds hd
  have := odd_bounds hp
  rwa [← Nat.cast_add,← Nat.cast_add,ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (by omega : a+b < p),Nat.mod_eq_of_lt (by omega : c+d < p)] at he

def Mutual (T S : Finset (ZMod p)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, ∃ z ∈ S, x+y=z+z

lemma tiny {a b : ℕ} (hp : 3 ≤ p) (ha : a ∈ Q p) (hb : b ∈ Q p)
    (ha' : 4*a ≤ p) (hb' : 4*b ≤ p) (hx : x ∈ Binary.seed p)
    (h : (a : ZMod p)+b = x+x) : a=b := by
  have := (bounds ha).1
  have := (bounds hb).1
  have hh := odd_bounds hp
  rcases split_sign hx with hx|hx|hx
  · rw [hx,zero_add,← Nat.cast_add,ZMod.natCast_eq_zero_iff] at h
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) h).elim
  · obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    have he := sum_eq hp ha hb hc hc h
    have : a ≤ c := le_of_not_gt fun hl => by have := gap hc ha hl; omega
    have : b ≤ c := le_of_not_gt fun hl => by have := gap hc hb hl; omega
    omega
  obtain ⟨c,hc,he⟩ := mem_image.mp hx
  have hv := bounds hc
  have hz : ((a+b+(c+c) : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [h,he]; abel
  have hu : p ∣ a+b+(c+c) := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hn := Nat.le_of_dvd (by omega) hu
  have hd : p ∣ (a+b+(c+c))-p := Nat.dvd_sub hu (dvd_refl p)
  exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hd).elim

lemma small_positive {T : Finset (ZMod p)} (hp : 3 ≤ p) (ht : Mutual T (Binary.seed p)) :
    (T ∩ pos p).card ≤ 2 := by
  let b : ZMod p := ↑(p/2 : ℕ)
  have hs : ((T ∩ pos p).erase b).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hxt,hxq⟩ := (show x ≠ b ∧ x ∈ T ∧ x ∈ pos p by simpa using hx)
    obtain ⟨hy,hyt,hyq⟩ := (show y ≠ b ∧ y ∈ T ∧ y ∈ pos p by simpa using hy)
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hxq
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hyq
    obtain ⟨w,hw,he⟩ := ht _ hxt _ hyt
    have h₁ := (bounds ha).2.2.resolve_left (fun h => hx (congrArg _ h))
    have h₂ := (bounds hc).2.2.resolve_left (fun h => hy (congrArg _ h))
    rw [tiny hp ha hc h₁ h₂ hw he]
  have hu := card_le_card (insert_erase_subset b (T ∩ pos p))
  have hv := card_insert_le b ((T ∩ pos p).erase b)
  omega

lemma small_axis {T : Finset (ZMod p)} (hp : 3 ≤ p) (hs : S ⊆ Binary.seed p)
    (hT : T ⊆ S) (ht : Mutual T S) : T.card ≤ 5 := by
  have hu : Mutual T (Binary.seed p) := by
    intro x hx y hy
    obtain ⟨w,hw,e⟩ := ht x hx y hy
    exact ⟨_,hs hw,e⟩
  have hv : Mutual (-T) (Binary.seed p) := by
    intro x hx y hy
    obtain ⟨w,hw,e⟩ := hu _ (mem_neg'.mp hx) _ (mem_neg'.mp hy)
    exact ⟨_,Binary.neg_mem hw,by rw [← neg_add] at e; rw [← neg_add,← e,neg_neg]⟩
  have sub : T ⊆ {0} ∪ (T ∩ pos p) ∪ -(-T ∩ pos p) := by
    intro x hx
    rcases split_sign (hs (hT hx)) with h|h|h
    · simp [h]
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx,h⟩))
    exact mem_union_right _ (mem_neg'.mpr (mem_inter.mpr ⟨by simpa using hx,h⟩))
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))
  rw [card_neg,card_singleton] at h
  have := small_positive hp hu
  have := small_positive hp hv
  omega

end
end Spot.Inverse
