import HFold.Sample

open Finset Green27
namespace HFold
noncomputable section
variable {W ι : Type*} [Fintype W] [Fintype ι] [DecidableEq ι] {k r C : ℕ}

lemma all_words (a : Fin r → ι) :
    (univ : Finset (Fin r)).val.map a = ↑(List.ofFn a) := by
  have e : (↑(List.ofFn (id : Fin r → Fin r)) : Multiset (Fin r)) = univ.val := by
    have h : (List.ofFn (id : Fin r → Fin r)).Nodup :=
      List.nodup_ofFn.mpr Function.injective_id
    let S : Finset (Fin r) := ⟨↑(List.ofFn (id : Fin r → Fin r)),by simpa using h⟩
    change S.val = _
    apply congrArg Finset.val
    ext i
    simp [S]
  rw [← e]
  simp [List.map_ofFn]

lemma words_bound (k : ℕ) (hn : Fintype.card ι ≤ k^2) (U : Finset W)
    (L : W → Multiset ι) (hl : ∀ w, (L w).card = r)
    (ht : ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, L a = L b → L a = L c →
      a = b ∨ a = c ∨ b = c) :
    U.card ≤ 2 * (k^2)^r := by
  let f (w : W) := word (L w) (hl w)
  have h {a b} (e : f a = f b) : L a = L b := by
    simpa only [f,word_spec] using congrArg (fun g => (↑(List.ofFn g) : Multiset ι)) e
  have count := twice_count U f fun a ha b hb c hc ab ac => ht a ha b hb c hc (h ab) (h ac)
  rw [Fintype.card_fun,Fintype.card_fin] at count
  exact count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))

lemma residual_bound (k : ℕ) (hn : Fintype.card ι ≤ k^2) (L A : W → Multiset ι)
    {d : ℕ} (hl : ∀ w, (L w).card = r) (ha : ∀ w, (A w).card = d)
    (le : ∀ w, A w ≤ L w) (ht : Twice L) (a : Multiset ι) (S : Finset W)
    (hs : ∀ w ∈ S, A w = a) :
    S.card ≤ 2 * (k^2)^(r-d) := by
  have eq (w) : L w - A w + A w = L w := tsub_add_cancel_of_le (le w)
  have same {u v} (hu : u ∈ S) (hv : v ∈ S) (e : L u - A u = L v - A v) : L u = L v := by
    exact (eq u).symm.trans ((congrArg₂ (· + ·) e ((hs u hu).trans (hs v hv).symm)).trans (eq v))
  apply words_bound k hn S (fun w => L w - A w)
  · intro w
    have h := congrArg Multiset.card (eq w)
    rw [Multiset.card_add,ha,hl] at h
    omega
  · exact fun u hu v hv w hw ab ac => ht u v w (same hu hv ab) (same hu hw ac)

lemma balance {d e t : ℕ} (hd : d ≤ r+1) (he : e ≤ r+1) (ht : t + 1 = d + e)
    (hk : 0 < k)
    (left : 2 * k^(2*r-t) < 2*(k^2)^(r+1-d))
    (right : 2 * k^(2*r-t) < 2*(k^2)^(r+1-e)) : d = e := by
  rw [← pow_mul] at left right
  rcases lt_trichotomy d e with h|h|h
  · exact False.elim (right.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))))
  · exact h
  · exact False.elim (left.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk (by omega))))

lemma fixed_prefix {d : ℕ} (hk : 0 < k) (hn : Fintype.card ι ≤ k^2)
    (R : Finset W) (A : W → Multiset ι) (ha : ∀ w, (A w).card = d)
    (mass : (k^2)^r ≤ C * R.card) (hdr : d ≤ r) :
    ∃ a, (k^2)^(r-d) ≤ C * (R.filter (fun w => A w = a)).card := by
  classical
  let D := R.image A
  have size : D.card ≤ (k^2)^d := by
    have le : D.card ≤ Fintype.card (Fin d → ι) := by
      let f (a : D) := word a.val (show a.val.card = d by
        obtain ⟨w,_,e⟩ := mem_image.mp a.property
        exact e ▸ ha w)
      rw [← Fintype.card_coe]
      apply Fintype.card_le_of_injective f
      intro a b h
      apply Subtype.ext
      simpa only [f,word_spec] using congrArg (fun g => (↑(List.ofFn g) : Multiset ι)) h
    simpa only [Fintype.card_fun,Fintype.card_fin] using
      (le.trans (show Fintype.card (Fin d → ι) ≤ (k^2)^d by
        rw [Fintype.card_fun,Fintype.card_fin]; exact Nat.pow_le_pow_left hn _))
  have pos : 0 < R.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) mass)
  obtain ⟨a,_,maxi⟩ := D.exists_max_image (fun a => (R.filter fun w => A w = a).card)
    ((card_pos.mp pos).image A)
  refine ⟨a,Nat.le_of_mul_le_mul_left ?_ (pow_pos (by positivity : 0 < k^2) d)⟩
  rw [← pow_add, Nat.add_sub_of_le hdr]
  have total := card_eq_sum_card_fiberwise (s := R) (t := D) (f := A)
    (fun _ hw => mem_image_of_mem A hw)
  have bound := (le_of_eq total).trans (sum_le_sum maxi)
  rw [sum_const,smul_eq_mul] at bound
  apply mass.trans
  exact (Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_right _ size))).trans_eq (by ring)


lemma few_outputs {d : ℕ} (hk : 0 < k) (hd : 1 ≤ d) (hdr : d ≤ r)
    (A B : W → Multiset ι) (R : Finset W) (a : Multiset ι)
    (ha : ∀ w ∈ R, A w = a)
    (upper : (univ.filter fun w => A w = a).card ≤ 2*(k^2)^(r-d))
    (lower : ∀ w ∈ R, 2*k^(2*(r-d)-1) ≤
      (univ.filter fun v => A v = A w ∧ B v = B w).card) (hlt : d < r) :
    (R.image B).card ≤ k := by
  classical
  let S := univ.filter fun w => A w = a ∧ B w ∈ R.image B
  have sub : S ⊆ univ.filter fun w => A w = a :=
    fun w h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1⟩
  have bound (b) (hb : b ∈ R.image B) : 2*k^(2*(r-d)-1) ≤ (S.filter fun v => B v = b).card := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hb
    apply (lower w hw).trans
    apply card_le_card
    intro v hv
    obtain ⟨_,e,g⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e.trans (ha w hw),g.symm ▸ hb⟩,g⟩
  have total := card_eq_sum_card_fiberwise (s := S) (t := R.image B) (f := B)
    (fun _ hw => (mem_filter.mp hw).2.2)
  have le := (sum_le_sum bound).trans ((le_of_eq total.symm).trans ((card_le_card sub).trans upper))
  rw [sum_const,smul_eq_mul,← pow_mul,show 2*(r-d) = 2*(r-d)-1+1 by omega] at le
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2*k^(2*(r-d)-1))
  convert le using 1
  · simp
  · rw [pow_succ]; ring

end
end HFold
