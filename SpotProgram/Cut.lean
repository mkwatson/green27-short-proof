module
public import SpotProgram.Readout
@[expose] public section

/-! Cut at an unused cell. Matching endpoints of a collision have the
same unwrapped index even if the code read the right endpoint of one
cell and the left endpoint of its neighbor. -/
namespace Spot
variable {p : ℕ}

/-- An integral Freiman lift of the given labels. -/
def Liftable (S : Finset (ZMod p)) : Prop :=
  ∃ f : ZMod p → ℤ, (∀ a ∈ S, (f a : ZMod p) = a) ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a+b = c+d → f a+f b = f c+f d

end Spot

namespace Spot.Chain
open Finset
open scoped Classical
noncomputable section
variable {p m L c a b : ℕ} {x y z w : ZMod p}

def tag (m c a : ℕ) := if a%m ≤ c then a%m+m else a%m

namespace Label

def lift (u : Label p m x) (c : ℕ) := if u.t < c then u.y + p else u.y

lemma lift_cast (u : Label p m x) (c : ℕ) : (u.lift c : ZMod p) = x := by
  unfold lift
  split <;> simp [u.cast]

lemma at_tag (u : Label p m x) (hc : c < m) (hu : u.t ≠ c) (ha : a=u.t ∨ a=u.t+1) :
    p*tag m c a ≤ m*u.lift c + 2*p ∧ m*u.lift c ≤ p*tag m c a + 4*p := by
  have ht := u.mem
  have he : tag m c a = if u.t < c then a + m else a := by
    unfold tag
    by_cases ham : a=m
    · rw [ham,Nat.mod_self]
      split_ifs <;> omega
    rw [Nat.mod_eq_of_lt (by omega : a < m)]
    split_ifs <;> omega
  have hlo := u.lo
  have hhi := u.hi
  rw [he,lift]
  rcases ha with rfl|rfl <;> split_ifs <;>
    (try simp only [mul_add,mul_one,mul_comm p m]) <;> omega

lemma aligned (u : Label p m x) (v : Label p m y) (hc : c < m) (hu : u.t ≠ c)
    (hv : v.t ≠ c) (ha : a=u.t ∨ a=u.t+1) (hb : b=v.t ∨ b=v.t+1) (he : a%m=b%m) :
    m*u.lift c ≤ m*v.lift c + 6*p ∧ m*v.lift c ≤ m*u.lift c + 6*p := by
  have h₁ := u.at_tag hc hu ha
  have h₂ := v.at_tag hc hv hb
  unfold tag at h₁ h₂
  rw [he] at h₁
  omega

lemma window (u : Label p m x) (v : Label p m y) (r : Label p m z) (s : Label p m w) :
    ∃ j < 13, j ∉ u.lost ∧ j ∉ v.lost ∧ j ∉ r.lost ∧ j ∉ s.lost := by
  have h : (u.lost ∪ v.lost ∪ r.lost ∪ s.lost).card < (range 13).card := by
    rw [card_range]
    have := card_union_le u.lost v.lost
    have := card_union_le (u.lost ∪ v.lost) r.lost
    have := card_union_le (u.lost ∪ v.lost ∪ r.lost) s.lost
    have := u.size
    have := v.size
    have := r.size
    have := s.size
    omega
  obtain ⟨j,hj,hg⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_union,not_or] at hg
  exact ⟨j,mem_range.mp hj,hg.1.1.1,hg.1.1.2,hg.1.2,hg.2⟩

end Label

namespace Scale
variable (s : Scale p m L)
include s

lemma short_eq {u v : ℕ} (e : (u:ZMod p) = v)
    (h : m*u ≤ m*v + 12*p) (h' : m*v ≤ m*u + 12*p) : u=v := by
  have close (i j : ℕ) (hh : m*i ≤ m*j + 12*p) : i < j+p := by
    by_contra! he
    have ht := Nat.mul_le_mul_left m he
    rw [mul_add] at ht
    have := Nat.mul_le_mul_right p s.large
    have := s.ppos
    omega
  have hd : (p:ℤ) ∣ (u:ℤ)-v := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [e,sub_self]
  have := close _ _ h
  have := close _ _ h'
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

lemma preserve (u : Label p m x) (v : Label p m y) (r : Label p m z) (q : Label p m w)
    (hc : c < m) (hu : u.t ≠ c) (hv : v.t ≠ c) (hr : r.t ≠ c) (hq : q.t ≠ c)
    (e : x+y=z+w) : u.lift c + v.lift c = r.lift c + q.lift c := by
  obtain ⟨j,hj,ju,jv,jr,jq⟩ := u.window v r q
  obtain ⟨a,ha,ra⟩ := u.read j hj ju
  obtain ⟨b,hb,rb⟩ := v.read j hj jv
  obtain ⟨d,hd,rd⟩ := r.read j hj jr
  obtain ⟨f,hf,rf⟩ := q.read j hj jq
  have eq : (u.y:ZMod p)+v.y = r.y+q.y := by rwa [u.cast,v.cast,r.cast,q.cast]
  have eq' : ((u.lift c + v.lift c : ℕ):ZMod p) = ((r.lift c + q.lift c : ℕ):ZMod p) := by
    rwa [Nat.cast_add,Nat.cast_add,u.lift_cast,v.lift_cast,r.lift_cast,q.lift_cast]
  rcases s.decode ra rb rd rf eq with ⟨ea,eb⟩|⟨ea,eb⟩
  · have := u.aligned r hc hu hr ha hd ea
    have := v.aligned q hc hv hq hb hf eb
    apply s.short_eq eq' <;> rw [mul_add,mul_add] <;> omega
  have := u.aligned q hc hu hq ha hf ea
  have := v.aligned r hc hv hr hb hd eb
  apply s.short_eq eq' <;> rw [mul_add,mul_add] <;> omega

theorem liftable {S : Finset (ZMod p)} (hs : S ⊆ alphabet p m L) (small : S.card < m) :
    Liftable S := by
  let u (x : S) : Label p m x.val := Classical.choice (s.label (hs x.property))
  have h : (S.attach.image fun x => (u x).t).card < (range m).card := by
    rw [card_range]
    exact card_image_le.trans_lt (by rwa [card_attach])
  obtain ⟨c,hc,hfree⟩ := exists_mem_notMem_of_card_lt_card h
  have free (x : S) : (u x).t ≠ c :=
    fun he => hfree (mem_image.mpr ⟨x,mem_attach _ _,he⟩)
  let F (x : ZMod p) : ℤ := if hx : x ∈ S then ((u ⟨x,hx⟩).lift c : ℤ) else 0
  have red (x : ZMod p) (hx : x ∈ S) : (F x : ZMod p) = x := by
    simp only [F,dite_eq_left hx,Int.cast_natCast,Label.lift_cast]
  refine ⟨F,red,?_⟩
  intro a ha b hb d hd f hf e
  have h₀ := s.preserve (u ⟨a,ha⟩) (u ⟨b,hb⟩) (u ⟨d,hd⟩) (u ⟨f,hf⟩)
    (mem_range.mp hc) (free _) (free _) (free _) (free _) e
  simp only [F,dite_eq_left ha,dite_eq_left hb,dite_eq_left hd,dite_eq_left hf]
  exact_mod_cast h₀

theorem rectify {S : Finset (ZMod p)} (hs : S ⊆ alphabet p m L) (small : S.card < m) :
    Rectifiable S := by
  obtain ⟨F,red,hom⟩ := s.liftable hs small
  refine ⟨F,?_,?_⟩
  · intro x hx y hy he
    exact (red x hx).symm.trans ((congrArg (Int.cast : ℤ → ZMod p) he).trans (red y hy))
  intro a ha b hb d hd f hf
  refine ⟨hom a ha b hb d hd f hf,?_⟩
  intro e
  have h₀ := congrArg (Int.cast : ℤ → ZMod p) e
  rwa [Int.cast_add,Int.cast_add,red a ha,red b hb,red d hd,red f hf] at h₀

end Scale
end
end Spot.Chain
