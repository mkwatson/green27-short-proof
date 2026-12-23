import Nonabelian.Layer
import Staircase.Chart

/-! A small rectangle in a finite nilpotent group has a product that
identifies the two labelled inputs, even allowing the opposite order. -/

open Finset Subgroup
open scoped IsMulCommutative Classical Pointwise
namespace Green27.Product
open Coincidence
noncomputable section

lemma chart3 {H : Type} [AddCommGroup H] [Finite H] [DecidableEq H] (S : Finset H)
    (hz : 0 ∈ S) {m : ℕ} (hd : Nat.card H ∣ m) (hp : 8^(S.card+2) < m.minFac) :
    ∃ w : H → ℤ, Set.InjOn w S ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, ∀ e ∈ S, ∀ f ∈ S,
      a+b+c = d+e+f → w a+w b+w c = w d+w e+w f := by
  cases subsingleton_or_nontrivial H with
  | inl hs => exact ⟨fun _ => 0,fun _ _ _ _ _ => hs.elim ..,by simp⟩
  | inr h =>
    let := Fintype.ofFinite H
    have big : 1 < Nat.card H := by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
    have bound := hp.trans_le (Nat.minFac_le_of_dvd ((Nat.minFac_prime
      big.ne').two_le) (dvd_trans (Nat.minFac_dvd _) hd))
    obtain ⟨g,hg⟩ := chart_of_cover (X := S) (a := Subtype.val) (b := 3) (L := 1)
      (by decide) (by decide) hz (fun x => by rw [one_nsmul]; exact x.property) bound
    let w (a : H) := if h : a ∈ S then g ⟨a,h⟩ else 0
    have ww (a) (ha : a ∈ S) : w a = g ⟨a,ha⟩ := dite_eq_left ha
    refine ⟨w,?_,?_⟩
    · intro a ha b hb e
      rw [ww a ha,ww b hb] at e
      exact congrArg Subtype.val (hg.injective (by decide) Subtype.val_injective e)
    intro a ha b hb c hc d hd e he f hf eq
    let u : Fin 3 → S := ![⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩]
    let v : Fin 3 → S := ![⟨d,hd⟩,⟨e,he⟩,⟨f,hf⟩]
    have hv : diagram 3 g u v := by
      rw [← (show diagram 3 (Subtype.val : S → H) = diagram 3 g from hg)]
      simpa [diagram,total,Fin.sum_univ_succ,u,v,add_assoc] using eq
    rw [ww a ha,ww b hb,ww c hc,ww d hd,ww e he,ww f hf]
    simpa [diagram,total,Fin.sum_univ_succ,u,v,add_assoc] using hv

variable {G : Type} [Group G] [Finite G] {A B : Finset G} {I : Finset Bool} {n : ℕ}

/-- A product determines its row and column. Its orientation may remain ambiguous. -/
def Corner (A B : Finset G) (I : Finset Bool) :=
  ∃ i ∈ I, ∃ x ∈ A, ∃ y ∈ B, ∀ j ∈ I, ∀ u ∈ A, ∀ v ∈ B,
    oriented i x y = oriented j u v → x = u ∧ y = v

theorem corner_of_near (hA : Near A n) (hB : Near B n)
    (na : A.Nonempty) (nb : B.Nonempty) (ni : I.Nonempty)
    (hp : 8^(A.card+B.card+5) < (Nat.card G).minFac) : Corner A B I := by
  induction n generalizing A B I with
  | zero =>
    obtain ⟨x,hx⟩ := na
    obtain ⟨y,hy⟩ := nb
    obtain ⟨i,hi⟩ := ni
    exact ⟨i,hi,x,hx,y,hy,fun _ _ _ hu _ hv _ => ⟨hA.zero hx hu,hB.zero hy hv⟩⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := na
    obtain ⟨b,hb⟩ := nb
    obtain ⟨d,hd⟩ := two_orders hA hB ha hb
    let f := label n a
    let g := label n b
    let S := insert 0 ((A.image f ∪ B.image g) ∪ I.image d)
    have size : S.card+2 ≤ A.card+B.card+5 := by
      have hI : I.card ≤ 2 := by simpa using (card_le_univ I)
      have u := card_union_le (A.image f) (B.image g)
      have v := card_union_le (A.image f ∪ B.image g) (I.image d)
      have z := card_insert_le (0 : Section G n) ((A.image f ∪ B.image g) ∪ I.image d)
      have := card_image_le (s := A) (f := f)
      have := card_image_le (s := B) (f := g)
      have := card_image_le (s := I) (f := d)
      unfold S
      omega
    obtain ⟨w,inj,pres⟩ := chart3 S (mem_insert_self ..) (section_dvd G n)
      ((Nat.pow_le_pow_right (by decide : 0 < 8) size).trans_lt hp)
    have hf (x) (hx : x ∈ A) : f x ∈ S :=
      mem_insert_of_mem (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hx)))
    have hg (x) (hx : x ∈ B) : g x ∈ S :=
      mem_insert_of_mem (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ hx)))
    have hi (i) (h : i ∈ I) : d i ∈ S :=
      mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ h))
    obtain ⟨x,hx,mx⟩ := A.exists_max_image (fun x => w (f x)) ⟨a,ha⟩
    obtain ⟨y,hy,my⟩ := B.exists_max_image (fun y => w (g y)) ⟨b,hb⟩
    obtain ⟨i,hi',mi⟩ := I.exists_max_image (fun i => w (d i)) ni
    let U := A.filter fun u => w (f u) = w (f x)
    let V := B.filter fun v => w (g v) = w (g y)
    let J := I.filter fun j => w (d j) = w (d i)
    have un : Near U n := by
      intro u hu r hr
      obtain ⟨hu,eu⟩ := mem_filter.mp hu
      obtain ⟨hr,er⟩ := mem_filter.mp hr
      exact hA.down ha hu hr (inj (hf u hu) (hf r hr) (eu.trans er.symm))
    have vn : Near V n := by
      intro v hv s hs
      obtain ⟨hv,ev⟩ := mem_filter.mp hv
      obtain ⟨hs,es⟩ := mem_filter.mp hs
      exact hB.down hb hv hs (inj (hg v hv) (hg s hs) (ev.trans es.symm))
    have ij : U.card+V.card+5 ≤ A.card+B.card+5 :=
      Nat.add_le_add (Nat.add_le_add (card_filter_le _ _) (card_filter_le _ _)) le_rfl
    obtain ⟨l,hl,r,hr,s,hs,uniq⟩ := ih un vn
      ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩ ⟨y,mem_filter.mpr ⟨hy,rfl⟩⟩
      (I := J) ⟨i,mem_filter.mpr ⟨hi',rfl⟩⟩
      ((Nat.pow_le_pow_right (by decide : 0 < 8) ij).trans_lt hp)
    obtain ⟨hl',el⟩ := mem_filter.mp hl
    obtain ⟨hr',er⟩ := mem_filter.mp hr
    obtain ⟨hs',es⟩ := mem_filter.mp hs
    refine ⟨l,hl',r,hr',s,hs',?_⟩
    intro j hj u hu v hv e
    have eq := pres _ (hf r hr') _ (hg s hs') _ (hi l hl') _ (hf u hu) _ (hg v hv)
      _ (hi j hj) (hd _ _ _ hr' _ hs' _ hu _ hv e)
    have ma := mx u hu
    have mb := my v hv
    have mo := mi j hj
    exact uniq j (mem_filter.mpr ⟨hj,by omega⟩) u (mem_filter.mpr ⟨hu,by omega⟩)
      v (mem_filter.mpr ⟨hv,by omega⟩) e

theorem nilpotent_corner [Group.IsNilpotent G] (na : A.Nonempty) (nb : B.Nonempty)
    (hp : 8^(A.card+B.card+5) < (Nat.card G).minFac) : Corner A B univ :=
  corner_of_near (near_top A) (near_top B) na nb univ_nonempty hp

end
end Green27.Product
