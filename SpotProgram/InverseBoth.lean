module

public import SpotProgram.InverseProjection
public import SpotProgram.InverseOuter

@[expose] public section

/-!
# A single family defeating both directions

Use the free columns at a slightly smaller scale, with the separated
grid as the old set. Its unmatched columns exceed the capacity of any
logarithmic base. The frame itself costs o(log² p) offsets.
-/
namespace Spot.Inverse
open Finset Green27 Spot.Inverse.Frame
open scoped Pointwise Classical
noncomputable section
variable {m p : ℕ}

lemma space (hm : 128 ≤ m) (hp : p.Prime) (hl : m^13 ≤ Nat.log 2 p) :
    m^216 < p := by
  have h : 216*m ≤ m^13 := by
    have hh : 216 ≤ m^2 := (by decide : 216 ≤ 128^2).trans (Nat.pow_le_pow_left hm _)
    exact (Nat.mul_le_mul_right _ hh).trans ((pow_succ m 2).symm.le.trans
      (Nat.pow_le_pow_right (by omega) (by decide)))
  apply (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by decide : 216 ≠ 0)).trans_le
  rw [← pow_mul,mul_comm m]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (h.trans hl)).trans
    (Nat.pow_log_le_self _ hp.ne_zero)

lemma slope_cost {f g : ℕ} (hm : 128 ≤ m) (hf : f ≤ 26*m^24) (hg : g ≤ 16*m^26) :
    (f^2+g^2)^4 ≤ m^216 := by
  have h₁ := hf.trans (Nat.mul_le_mul_left 26
    (Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 24 ≤ 26)))
  have h₂ : 932 ≤ m^2 := (by decide : 932 ≤ 128^2).trans (Nat.pow_le_pow_left hm 2)
  have hh : f^2+g^2 ≤ m^54 := calc
    _ ≤ (26*m^26)^2+(16*m^26)^2 := Nat.add_le_add (Nat.pow_le_pow_left h₁ _) (Nat.pow_le_pow_left hg _)
    _ = 932*m^52 := by ring
    _ ≤ m^2*m^52 := Nat.mul_le_mul_right _ h₂
    _ = _ := by ring
  exact (Nat.pow_le_pow_left hh 4).trans_eq (by rw [← pow_mul])

theorem both_obstructions (hp : p.Prime) (hl : 128^13 ≤ Nat.log 2 p) :
    ∃ m : ℕ, 128 ≤ m ∧ m^13 ≤ Nat.log 2 p ∧ Nat.log 2 p + 1 ≤ 2*m^13 ∧
      ∃ A : Finset (ZMod p), 0 ∈ A ∧ NoUniqueSums A ∧ A.card ≤ 266*m^26 ∧
        (∀ t, ∀ C : Finset (ZMod p), (∀ x ∈ C, ∀ y ∈ C, t+(x+y) ∈ A) →
          (C+C).card ≤ 16250*m^24) ∧
        ∀ B : Finset (ZMod p), B.card ≤ m^14 → m^24 < 64*(A \ (B+B)).card := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨m,hm,h₁,h₂⟩ := scale_choice (e:=13) (by decide) (by decide) hl
  have hm' : 0 < m := by omega
  have h₃ : 128 ≤ m^2 := hm.trans ((pow_one m).symm.le.trans (Nat.pow_le_pow_right hm' (by decide)))
  have h₄ : (m^2)^6 ≤ Nat.log 2 p := by
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right hm' (by decide : 2*6 ≤ 13)).trans h₁
  have h₅ := room h₃ hp h₄
  have hn : (m^2)^12 < p := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) h₅
  have hp' : 2^128 ≤ p := (Nat.le_log_iff_pow_le (by decide) hp.ne_zero).mp (by omega)
  have hp3 := (by decide : 3 ≤ 2^128).trans hp'
  obtain ⟨I,hi,hard⟩ := hard_columns (by positivity) (by positivity) h₅.le
    (column_budget h₃) (word_budget h₃)
  let F := made ({0} : Finset (ZMod p)) I ((m^2)^4)
  have hcost : I.card*(m^2)^4 ≤ m^24 :=
    (Nat.mul_le_mul_right _ hi).trans_eq (by ring)
  have hpow : (m^2)^12 = m^24 := by ring
  have hf : F.card ≤ 26*m^24 := by
    have hF := layout_size (p:=p) I ((m^2)^4)
    change F.card ≤ _ at hF
    have : 0 < m^24 := by positivity
    omega
  obtain ⟨G,hz,hg,hcard,hmid⟩ := zero_grid hp'
  have hs : G.card ≤ 16*m^26 :=
    hcard.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 h₂) 2).trans_eq (by ring))
  obtain ⟨a,ha,hslope⟩ := separates (F:=F) hz ((slope_cost hm hf hs).trans_lt (space hm hp h₁))
  let B := G.image (a*·)
  have hB : 0 ∈ B := mem_image.mpr ⟨0,hz,mul_zero _⟩
  obtain ⟨A,hA,hz',hb,hgrid,he⟩ := frame (Binary.double_injective hp hp3)
    (scaled ha hg) hB (by positivity) hn I ((m^2)^4)
  refine ⟨m,hm,h₁,h₂,A,hz',hA,?_,?_,?_⟩
  · have hcard : B.card ≤ 16*m^26 := card_image_le.trans hs
    change A.card ≤ 16*B.card + 8*(m^2)^12 + 2*(I.card*(m^2)^4) at hb
    have hle : m^24 ≤ m^26 := Nat.pow_le_pow_right hm' (by decide)
    omega
  · intro t C hc
    have hs : A ⊆ B + F := he ▸ layout hB I ((m^2)^4)
    exact (small_projection hp3 hmid hslope hs t C hc).trans
      ((Nat.mul_le_mul_right 625 hf).trans_eq (by ring))
  intro U hu
  have h := hard A hgrid U (hu.trans_eq (by ring))
  have hx : m^2 ≤ (m^2)^8 := (pow_one _).symm.le.trans
    (Nat.pow_le_pow_right (by positivity) (by decide))
  have h₆ : (m^2)^8 < 32*((m^2)^8/16) := by omega
  calc
    _ = (m^2)^8*(m^2)^4 := by ring
    _ < 32*((m^2)^8/16)*(m^2)^4 := Nat.mul_lt_mul_of_pos_right h₆ (by positivity)
    _ = 32*(((m^2)^8/16)*(m^2)^4) := by ring
    _ < 32*(2*(A \ (U+U)).card) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = _ := by ring

end
end Spot.Inverse
