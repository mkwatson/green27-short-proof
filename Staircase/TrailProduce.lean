import Staircase.TrailProduct

/-! PROVED. The product of two expansion records and the table row
supply a double with exact rank and bounded equation errors. -/

namespace Green27.M4.Trail
open Finset Filter

variable {k : ℕ} {s : Scale} {T : ℕ → GroupTable k} [NeZero k]

private theorem power_error_budget {n : ℕ} (hn : 4 ≤ n) (c : ℕ) :
    n^c + n^c + n^4 ≤ n^(c + 6) := by
  have h₁ : n^c ≤ n^(c + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  have h₂ : n^4 ≤ n^(c + 4) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ 3 * n^(c + 4) := by omega
    _ ≤ n^2 * n^(c + 4) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = n^(c + 6) := by
      rw [← pow_add]
      congr 1
      omega

theorem produce (hc : ∀ i, (T i).R.card = s.m i) (E : Expansion s T) : Nonempty (Double E) := by
  classical
  let C : Product.Choice T := fun i => Classical.choice (Classes.tables (T i).classes)
  let P (i : ℕ) : Finset (Product.Rec E i) := E.F.S i ×ˢ E.F.S i
  have hs : s.Has (fun i => (P i).card) (E.F.d + E.F.d) := by
    simpa only [P, card_product] using E.F.reg.1.mul E.F.reg.1
  have hcard (i : ℕ) : Fintype.card (T i).R = s.m i := by simpa using hc i
  obtain ⟨U, r, hU, hr⟩ := regular hcard P (Product.read E C) hs
  let F : Frame s T := ⟨Product.V E, Product.Rec E, U, Product.read E C, E.F.d + E.F.d, r, hr⟩
  have hpaired := Product.paired E C hU hr
  obtain ⟨hM, hpair⟩ := Product.rows E C hr hpaired
  refine ⟨{
    F := F
    a := Product.a E
    paired := hpaired
    x := Product.x E
    M := Product.M E
    roots := Product.roots E
    mem := Product.slots E
    total := hM
    pair := hpair
    eqn := ?_
    diff := ?_ }⟩
  · intro j t
    obtain ⟨c, heqn⟩ := E.eqn
    refine ⟨c + 6, ?_⟩
    filter_upwards [heqn] with i hi
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := mem_product.mp (hU i hw)
    have h₁ := hi w.1 hw₁
    have h₂ := hi w.2 hw₂
    let v (q : Product.V E) : (T i).G := Product.read E C i w q
    let inp := Product.input E i w
    have herr :
        v (Product.a E false E.z) + v (Product.a E true E.z) -
          (v (Product.x E j false) + v (Product.x E j true)) ∈ ball ((T i).n^4) (T i).E := by
      have h := (C i).err j s(inp.1, inp.2)
      rw [← (C i).row_eq j inp] at h
      exact h
    have he := ball_mono (power_error_budget (T i).size c) (ball_sub (ball_add h₁ h₂) herr)
    change
      v (Product.x E j t) -
        ((∑ q, v (dPos (F := F) E (Product.a E) q)) -
          ∑ q, v (dNeg (F := F) E (Product.a E) (Product.x E) j t q)) ∈
        ball ((T i).n^(c + 6)) (T i).E
    cases t <;>
      simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, v, dPos, dNeg,
        Product.a, Product.x, Product.read, Bool.not_false, Bool.not_true] at he ⊢
    all_goals convert he using 1 <;> abel
  · intro j l hjl u v
    refine Eventually.of_forall fun i w _ => ?_
    by_contra! h
    apply hjl
    let inp := Product.input E i w
    apply (C i).disjoint s(inp.1, inp.2)
    change (C i).σ j s(inp.1, inp.2) = (C i).σ l s(inp.1, inp.2)
    rw [← (C i).row_eq j inp, ← (C i).row_eq l inp]
    apply Sym2.eq_iff.mpr
    cases u <;> cases v
    · exact Or.inl ⟨h.1, h.2⟩
    · exact Or.inr ⟨h.1, h.2⟩
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩

end Green27.M4.Trail
