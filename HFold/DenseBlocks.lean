import HFold.Blocks
import HFold.Density

open Finset
open scoped Pointwise
namespace HFold.Table

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {F : Finset G}

lemma neg_budget (sym : ∀ x ∈ F, -x ∈ F) (n : ℕ) (x : G) (hx : x ∈ n • F) :
    -x ∈ n • F := by
  induction n generalizing x with
  | zero => simpa using hx
  | succ n ih =>
    rw [succ_nsmul] at hx ⊢
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    rw [neg_add]
    exact add_mem_add (ih _ ha) (sym _ hb)

lemma offset_sum {A : Finset G} (rep : G → G)
    (hoff : ∀ a ∈ A, a - rep a ∈ F) (u : Multiset G) (hu : ∀ a ∈ u, a ∈ A) :
    u.sum - (u.map rep).sum ∈ u.card • F := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    rw [Multiset.sum_cons,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,
        add_comm u.card,add_nsmul,one_nsmul,add_sub_add_comm]
    exact add_mem_add (hoff _ (hu _ (by simp))) (ih (fun y hy => hu _ (by simp [hy])))

lemma enumerate {ι : Type*} (I : Finset ι) {h : ℕ} (hc : I.card = h) :
    ∃ i : Fin h → ι, (↑(List.ofFn i) : Multiset ι) = I.val := by
  obtain ⟨l,hl⟩ : ∃ l : List ι, (l : Multiset ι) = I.val :=
    ⟨I.val.toList,Multiset.coe_toList _⟩
  have : l.length = h := by rw [← Multiset.coe_card,hl]; exact hc
  rw [← this]
  exact ⟨l.get,by rw [List.ofFn_get,hl]⟩

def Exits (A : Finset G) (h K : ℕ) : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (b : G → ι) (I : Finset ι), I.card = h →
    (∀ j ∈ I, ∃ a ∈ A, b a = j) →
    (∀ j ∈ I, (A.filter fun a => b a = j).card < K) →
    ∃ u v : Multiset G, u.card = h ∧ v.card = h ∧
      (∀ x ∈ u, x ∈ A) ∧ (∀ x ∈ v, x ∈ A) ∧ u.sum = v.sum ∧
      u.map b = I.val ∧ v.map b ≠ u.map b

/-- Preparing a dense arity from exits works over any abelian group. -/
theorem dense_blocks {ι : Type} [DecidableEq ι] {h K : ℕ}
    (A : Finset G) (hu : Exits A h K) (hh : 2 ≤ h) (b : G → ι) (x : ι → G)
    (M : Finset ι) (hm : 2*h ≤ M.card)
    (hb : ∀ j ∈ M, ∃ a ∈ A, b a = j)
    (small : ∀ j ∈ M, (A.filter fun a => b a = j).card < K)
    (F : Finset G) (hz : 0 ∈ F) (sym : ∀ y ∈ F, -y ∈ F)
    (hoff : ∀ a ∈ A, a - x (b a) ∈ F) :
    ∃ (T : Finset (Finset ι)) (out : T → Multiset ι),
      (∀ I ⊆ M, I.card = h → ∃ J ∈ T, J ⊆ I) ∧
      (∀ i : T, i.val ⊆ M ∧ 1 ≤ i.val.card ∧ i.val.card ≤ h ∧
        (out i).card = i.val.card ∧ (∀ a ∈ i.val, a ∉ out i) ∧
        total x i.val.val - total x (out i) ∈ (2*h*2^h) • F) ∧
      (∀ i j k, out i = out j → out i = out k → i = j ∨ i = k ∨ j = k) ∧
      ∃ r ∈ Icc 1 h, M.card ^ r ≤
        (2^h * h.factorial * h) * (T.filter fun J => J.card = r).card := by
  classical
  let cost (r : ℕ) := 2*h*2^(h-r)
  let err (r : ℕ) : Set G := ↑(cost r • F)
  have dbl (r : ℕ) (hr : 1 ≤ r) (hrh : r ≤ h) (a) (ha : a ∈ err r) (c) (hc : c ∈ err r) :
      a - c ∈ err (r-1) := by
    -- Only lengths at most h are processed.
    change a - c ∈ cost (r-1) • F
    rw [show cost (r-1) = cost r + cost r by
      unfold cost
      rw [show h-(r-1) = h-r+1 by omega,pow_succ]; ring, add_nsmul, sub_eq_add_neg]
    exact add_mem_add ha (neg_budget sym _ _ hc)
  have start (I : Finset ι) (hI : I ⊆ M) (hc : I.card = h) : ∃ u, Raw x err I u := by
    obtain ⟨u,v,huc,hvc,hua,hva,he,hui,hne⟩ :=
      hu ι b I hc (fun j hj => hb j (hI hj)) (fun j hj => small j (hI hj))
    refine ⟨v.map b,by simp [hvc,hc],by rwa [← hui],?_⟩
    have eu := offset_sum (x ∘ b) hoff u hua
    have ev := offset_sum (x ∘ b) hoff v hva
    rw [huc,he] at eu
    rw [hvc] at ev
    change _ ∈ cost I.card • F
    rw [hc,show cost h = h+h by simp [cost,two_mul], add_nsmul,← hui]
    unfold total
    rw [Multiset.map_map, Multiset.map_map, show
        (u.map (x ∘ b)).sum - (v.map (x ∘ b)).sum =
        (v.sum - (v.map (x ∘ b)).sum) + -(v.sum - (u.map (x ∘ b)).sum) by abel]
    exact add_mem_add ev (neg_budget sym h _ eu)
  obtain ⟨T,o,cov,rows,mult⟩ := make_table h x err (fun _ => zero_mem_nsmul hz) dbl M start
  refine ⟨T,o,cov,?_,mult,dense M h (by omega) hm T cov ?_⟩
  · intro i
    obtain ⟨a,c,d,e,f,g⟩ := rows i
    exact ⟨a,c,d,e,f,nsmul_subset_nsmul_right hz (show cost (i.val.card-1) ≤ 2*h*2^h from
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))) g⟩
  · intro J hj
    exact ⟨(rows ⟨J,hj⟩).2.1,(rows ⟨J,hj⟩).2.2.1⟩

end HFold.Table
