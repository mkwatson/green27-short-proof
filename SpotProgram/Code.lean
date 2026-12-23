module
public import SpotProgram.Scale
@[expose] public section

/-! A cyclic index is stored as two digits, its value and square.
The rational denominator m^10 - 1 repeats these digits. -/
namespace Spot.Chain
noncomputable section

def mark (m t : ℕ) := t%m + 2*m*(t%m)^2
def period (m : ℕ) := radix m - 1
def node (p m t : ℕ) := p*(t*period m + mark m t)/(m*period m)

variable {p m L t j : ℕ}

namespace Scale
variable (s : Scale p m L)
include s

lemma size_mark (t : ℕ) : mark m t < 3*m^3 := by
  have h := Nat.mod_lt t s.pos
  have h₂ := Nat.pow_le_pow_left h.le 2
  have h₃ : m ≤ m^3 := by simpa using Nat.pow_le_pow_right s.pos (show 1 ≤ 3 by decide)
  unfold mark
  nlinarith only [h,h₃,Nat.mul_le_mul_left (2*m) h₂]

lemma space (t : ℕ) : 10000*mark m t < period m ∧ 2*mark m t < width m := by
  have hm := s.large
  have h : 100000 ≤ m^2 := le_trans (by decide : 100000 ≤ 10000^2) (Nat.pow_le_pow_left hm 2)
  have h₁ := Nat.mul_le_mul_left (m^3) h
  have h₂ := Nat.pow_le_pow_right s.pos (show 5 ≤ 10 by decide)
  have h₃ := s.size_mark t
  have h₄ : 0 < m^3 := pow_pos s.pos _
  rw [← pow_add,show (3:ℕ)+2=5 by decide] at h₁
  unfold period radix width
  omega

lemma per : 0 < period m := by have := s.space 0; omega

lemma headroom (t : ℕ) : p*mark m t ≤ period m * unitErr p := by
  have h := s.space t
  have hl := s.many
  have hp := s.pos
  have h₁ : p ≤ 10000*unitErr p := by unfold unitErr; omega
  calc p*mark m t ≤ (10000*unitErr p)*mark m t := Nat.mul_le_mul_right _ h₁
       _ = (10000*mark m t)*unitErr p := by ring
       _ ≤ _ := Nat.mul_le_mul_right _ h.1.le

lemma node_bounds (t : ℕ) :
    p*t < m*node p m t + m ∧ m*node p m t ≤ p*t + unitErr p := by
  have hd := s.per
  have hmd := Nat.mul_pos s.pos hd
  have lo := Nat.div_mul_le_self (p*(t*period m+mark m t)) (m*period m)
  have hi := Nat.lt_div_mul_add (a:=p*(t*period m+mark m t)) hmd
  change node p m t * _ ≤ _ at lo
  change _ < node p m t * _ + _ at hi
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=period m)
    nlinarith only [hi,Nat.zero_le (p*mark m t)]
  · apply Nat.le_of_mul_le_mul_right _ hd
    nlinarith only [lo,s.headroom t]

lemma node_gap (t : ℕ) : node p m t < node p m (t+1) ∧
    node p m (t+1) < node p m t + 2*jump p m 0 := by
  obtain ⟨lo,hi⟩ := s.node_bounds t
  obtain ⟨lo',hi'⟩ := s.node_bounds (t+1)
  rw [mul_add,mul_one] at lo' hi'
  have := s.many
  have := s.head
  have := s.ppos
  unfold unitErr at hi hi'
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_left m h
    omega
  · by_contra! h
    have h' := Nat.mul_le_mul_left m h
    rw [mul_add,mul_left_comm m 2] at h'
    omega

lemma end_node : node p m m = p := by
  simp only [node,mark,Nat.mod_self,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero]
  exact Nat.mul_div_cancel _ (Nat.mul_pos s.pos s.per)

lemma sidon {a b c d : ℕ} (e : mark m a + mark m b = mark m c + mark m d) :
    (a%m=c%m ∧ b%m=d%m) ∨ (a%m=d%m ∧ b%m=c%m) := by
  have h (x y : ℕ) : x%m + y%m < 2*m := by
    have := Nat.mod_lt x s.pos
    have := Nat.mod_lt y s.pos
    omega
  have rewrite (x y : ℕ) :
      mark m x + mark m y = (x%m+y%m) + 2*m*((x%m)^2+(y%m)^2) := by unfold mark; ring
  rw [rewrite,rewrite] at e
  have sum := congrArg (· % (2*m)) e
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h _ _)] at sum
  rw [sum] at e
  have sq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide : 0 < 2) s.pos)
    (Nat.add_left_cancel e)
  have eq : ((a%m:ℕ):ℤ) + (b%m:ℕ) = ((c%m:ℕ):ℤ) + (d%m:ℕ) := by exact_mod_cast sum
  have eq' : ((a%m:ℕ):ℤ)^2 + ((b%m:ℕ):ℤ)^2 = ((c%m:ℕ):ℤ)^2 + ((d%m:ℕ):ℤ)^2 :=
    by exact_mod_cast sq
  have prod : 2 * ((((a%m:ℕ):ℤ) - (c%m:ℕ)) * (((a%m:ℕ):ℤ) - (d%m:ℕ))) = 0 := by
    linear_combination eq' + (((a%m:ℕ):ℤ) - (b%m:ℕ) - (c%m:ℕ) - (d%m:ℕ)) * eq
  rcases mul_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (by norm_num)) with h'|h' <;> omega

end Scale

lemma node_zero (p m : ℕ) : node p m 0 = 0 := by simp [node,mark]

/-- w*x/p is within E/p of a number congruent to z modulo b. -/
def Reads (p b w x z E : ℕ) : Prop :=
  ∃ k : ℤ, |(w:ℤ)*x - p*((b:ℤ)*k+z)| ≤ E

namespace Reads
variable {b w x y z z' E D : ℕ}

lemma mono (h : Reads p b w x z E) (he : E ≤ D) : Reads p b w x z D := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,hk.trans (by exact_mod_cast he)⟩

lemma nat (k : ℕ) (lo : p*(b*k+z) ≤ w*x + E) (hi : w*x ≤ p*(b*k+z)+E) :
    Reads p b w x z E := by
  refine ⟨k,abs_le.mpr ?_⟩
  have h : (p:ℤ)*(b*(k:ℤ)+z) ≤ w*(x:ℤ)+E := by exact_mod_cast lo
  have h' : (w:ℤ)*x ≤ p*(b*(k:ℤ)+z)+E := by exact_mod_cast hi
  omega

lemma add (h : Reads p b w x z E) (h' : Reads p b w y z' D) :
    Reads p b w (x+y) (z+z') (E+D) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  refine ⟨k+l,?_⟩
  push_cast
  rw [show (w:ℤ)*(x+y) - p*(b*(k+l)+((z:ℤ)+z')) =
    ((w:ℤ)*x - p*(b*k+z)) + ((w:ℤ)*y-p*(b*l+z')) by ring]
  exact (abs_add_le _ _).trans (add_le_add hk hl)

lemma sub (h : Reads p b w x 0 E) (h' : Reads p b w y 0 D) (hy : y ≤ x) :
    Reads p b w (x-y) 0 (E+D) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  simp only [Nat.cast_zero,add_zero] at hk hl
  refine ⟨k-l,?_⟩
  rw [Nat.cast_sub hy, Nat.cast_add, Nat.cast_zero,add_zero]
  rw [show (w:ℤ)*(x-y)-p*(b*(k-l)) = (w*x-p*(b*k)) - (w*y-p*(b*l)) by ring]
  exact (abs_sub _ _).trans (add_le_add hk hl)

lemma close (h : Reads p b w y z E) (hle : x ≤ y) (hsmall : w*y ≤ w*x+D) :
    Reads p b w x z (E+D) := by
  obtain ⟨k,hk⟩ := h
  have hu := Nat.mul_le_mul_left w hle
  refine ⟨k,?_⟩
  rw [Nat.cast_add]
  rw [abs_le] at hk ⊢
  have a : (w:ℤ)*y ≤ w*(x:ℤ)+D := by exact_mod_cast hsmall
  have a' : (w:ℤ)*x ≤ w*(y:ℤ) := by exact_mod_cast hu
  omega

end Reads

lemma repeat_code (m j : ℕ) (hm : 0 < m) :
    ∃ h, radix m^(j+1) = 1 + period m*(1+width m*h) := by
  have he : radix m = 1 + period m := by
    have : 0 < radix m := pow_pos hm _
    unfold period
    omega
  obtain ⟨u,hu⟩ : width m ∣ radix m := pow_dvd_pow m (by decide : 5 ≤ 10)
  induction j with
  | zero => exact ⟨0,by simpa using he⟩
  | succ j ih =>
    obtain ⟨h,hh⟩ := ih
    refine ⟨u*(1+width m*h),?_⟩
    rw [pow_succ,hh]
    conv_rhs => rw [← mul_assoc,← hu]
    nlinarith only [he]


lemma Scale.node_reads (s : Scale p m L) (hj : j < 13) (t : ℕ) :
    Reads p (width m) (freq m j) (node p m t) (mark m t) (unitErr p) := by
  obtain ⟨h,hh⟩ := repeat_code m j s.pos
  obtain ⟨u,hu⟩ : width m ∣ radix m ^ (j+1) := by
    rw [pow_succ]
    exact dvd_mul_of_dvd_right (pow_dvd_pow m (by decide : 5 ≤ 10)) _
  let k := u*t + h*mark m t
  have expand :
      freq m j * (p*(t*period m+mark m t)) =
      m*period m*(p*(width m*k+mark m t)) + m*(p*mark m t) := by
    unfold freq k
    have h₁ := congrArg (fun a => m*p*a*(t*period m)) hu
    have h₂ := congrArg (fun a => m*p*a*mark m t) hh
    linear_combination (norm := ring) h₁ + h₂
  have hd := Nat.mul_pos s.pos s.per
  have lo := Nat.div_mul_le_self (p*(t*period m+mark m t)) (m*period m)
  have hi := Nat.lt_div_mul_add (a:=p*(t*period m+mark m t)) hd
  change node p m t * _ ≤ _ at lo
  change _ < node p m t * _ + _ at hi
  have h₀ := Nat.mul_le_mul_left (freq m j) lo
  have h₁ := Nat.mul_le_mul_left (freq m j) hi.le
  rw [expand] at h₀ h₁
  apply Reads.nat k
  · apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [h₁,Nat.mul_le_mul_left (m*period m) (s.freq_le hj),
      Nat.zero_le (m*(p*mark m t))]
  · apply Nat.le_of_mul_le_mul_left _ hd
    nlinarith only [h₀,Nat.mul_le_mul_left m (s.headroom t)]

lemma Reads.agree {b w x y z v E : ℕ} (h : Reads p b w x z E)
    (h' : Reads p b w y v E) (hw : b ∣ w) (hz : z < b) (hv : v < b)
    (he : 2*E < p) (eq : (x:ZMod p) = y) : z=v := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := h'
  obtain ⟨q,hq⟩ := hw
  have d : (p:ℤ) ∣ (x:ℤ)-y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [eq,sub_self]
  obtain ⟨a,ha⟩ := d
  let e := (w:ℤ)*x - p*(b*k+z) - ((w:ℤ)*y - p*(b*l+v))
  have heq : e = p*((b:ℤ)*(q*a-k+l)+v-z) := by
    unfold e
    rw [hq,Nat.cast_mul]
    linear_combination (b:ℤ)*q*ha
  have small : e.natAbs < (p:ℤ).natAbs := by
    unfold e
    rw [abs_le] at hk hl
    omega
  have van := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show (p:ℤ) ∣ e from ⟨_,heq⟩) small
  rw [heq] at van
  have hd : (b:ℤ) ∣ (z:ℤ)-v := by
    refine ⟨q*a-k+l,?_⟩
    have := (mul_eq_zero.mp van).resolve_left (by omega)
    omega
  have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

end
end Spot.Chain
