module
public import SpotProgram.Blueprint
@[expose] public section

/-!
A chain of translates. The interior of the tile uses ordinary midpoints.
Its two extrema use a jump to the preceding or following translate.
-/

namespace Spot.Chain
open Finset
open scoped Pointwise Classical
noncomputable section
variable {G : Type*} [CommRing G] [DecidableEq G]
variable {A B X D : Finset G} {a b c d x y u v : G}

def Alt (A : Finset G) (a b : G) :=
  ∃ c ∈ A, ∃ d ∈ A, a+b=c+d ∧ a ≠ c ∧ b ≠ c

def Mid (A : Finset G) (x : G) :=
  ∃ u ∈ A, ∃ v ∈ A, x+x=u+v ∧ x ≠ u ∧ x ≠ v ∧ u ≠ v

lemma Mid.exchange (h : Mid X x) (ha : a ∈ B) (hb : b ∈ B) :
    Alt (B+X) (a+x) (b+x) := by
  obtain ⟨u,hu,v,hv,e,xu,xv,uv⟩ := h
  by_cases k : b+x = a+u
  · exact ⟨_,add_mem_add ha hv,_,add_mem_add hb hu,by linear_combination e,
      by simpa using xv, by rw [k]; simpa using uv⟩
  exact ⟨_,add_mem_add ha hu,_,add_mem_add hb hv,by linear_combination e,
    by simpa using xu,k⟩

/-- On the bottom edge choose positive jumps. On the top choose their negatives. -/
def Edge (B X : Finset G) (x : G) :=
  ∃ E : Finset G, (∀ d ∈ E, d ≠ 0 ∧ x+d ∈ X) ∧
    (∀ d ∈ E, ∀ e ∈ E, d+e ≠ 0) ∧ ∀ b ∈ B, ∃ d ∈ E, b-d ∈ B

lemma Edge.mid (h : Edge B X x) (hb : b ∈ B) (hx : x ∈ X) : Mid (B+X) (b+x) := by
  obtain ⟨E,hE,hh,run⟩ := h
  obtain ⟨d,hd,he⟩ := run b hb
  obtain ⟨dn,xd⟩ := hE d hd
  refine ⟨_,add_mem_add he hx,_,add_mem_add hb xd,by abel,?_,?_,?_⟩
  · intro e
    apply dn
    linear_combination e
  · intro e
    apply dn
    linear_combination -e
  · intro e
    apply hh d hd d hd
    linear_combination -e

lemma Edge.exchange (h : Edge B X x) (ha : a ∈ B) (hb : b ∈ B) (hx : x ∈ X) :
    Alt (B+X+X) (a+x+x) (b+x+x) := by
  obtain ⟨E,hE,hh,run⟩ := h
  obtain ⟨d,hd,hda⟩ := run a ha
  obtain ⟨dn,xd⟩ := hE d hd
  by_cases k : b+x+x = a-d+x+x
  · obtain ⟨e,he,heb⟩ := run b hb
    obtain ⟨en,xe⟩ := hE e he
    refine ⟨_,add_mem_add (add_mem_add heb hx) hx,
      _,add_mem_add (add_mem_add ha hx) xe,by abel,?_,?_⟩
    · intro l
      apply hh d hd e he
      linear_combination k + l
    · intro l
      apply en
      linear_combination l
  refine ⟨_,add_mem_add (add_mem_add hda hx) hx,
    _,add_mem_add (add_mem_add hb hx) xd,by abel,?_,k⟩
  intro l
  apply dn
  linear_combination l

lemma tile_nus (tile : ∀ x ∈ X, Mid X x ∨ Edge B X x) :
    Green27.NoUniqueSums (B+X+X) := by
  have mid : ∀ z ∈ B+X, Mid (B+X) z := by
    intro z hz
    obtain ⟨a,ha,x,hx,rfl⟩ := mem_add.mp hz
    rcases tile x hx with h|h
    · obtain ⟨u,hu,v,hv,e,xu,xv,uv⟩ := h
      exact ⟨_,add_mem_add ha hu,_,add_mem_add ha hv,by linear_combination e,
        by simpa using xu,by simpa using xv,by simpa using uv⟩
    exact h.mid ha hx
  have swap {s t x y : G} (hs : s ∈ B+X) (ht : t ∈ B+X) (hx : x ∈ X) (hy : y ∈ X)
      (hne : x ≠ y) : Alt (B+X+X) (s+x) (t+y) := by
    by_cases e : s=t
    · subst t
      rw [add_comm s x,add_comm s y,add_comm (B+X) X]
      exact (mid s hs).exchange hx hy
    exact ⟨_,add_mem_add hs hy,_,add_mem_add ht hx,by abel,
      by simpa using hne,by simpa using (Ne.symm e)⟩
  have all : ∀ a ∈ B+X+X, ∀ b ∈ B+X+X, Alt (B+X+X) a b := by
    intro a ha b hb
    obtain ⟨s,hs,x,hx,rfl⟩ := mem_add.mp ha
    obtain ⟨t,ht,y,hy,rfl⟩ := mem_add.mp hb
    by_cases hxy : x=y
    case neg => exact swap hs ht hx hy hxy
    subst y
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_add.mp hs
    obtain ⟨j,hj,v,hv,rfl⟩ := mem_add.mp ht
    by_cases hux : u=x
    case neg =>
      rw [add_right_comm i u x]
      exact swap (add_mem_add hi hx) (add_mem_add hj hv) hu hx hux
    subst u
    by_cases hvx : v=x
    case neg =>
      rw [add_right_comm j v x]
      exact swap (add_mem_add hi hx) (add_mem_add hj hx) hx hv (Ne.symm hvx)
    subst v
    rcases tile x hx with h|h
    · exact h.exchange (add_mem_add hi hx) (add_mem_add hj hx)
    exact h.exchange hi hj hx
  intro a ha b hb
  obtain ⟨c,hc,d,hd,e,ac,bc⟩ := all a ha b hb
  exact ⟨c,hc,d,hd,e,fun h => h.elim (fun k => ac k.1) (fun k => bc k.2)⟩

end
end Spot.Chain
