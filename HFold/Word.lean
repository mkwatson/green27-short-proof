import Mathlib.Data.Multiset.Basic
import Mathlib.Data.List.OfFn

namespace HFold
noncomputable section
variable {ι : Type*} {r : ℕ}

def word (s : Multiset ι) (e : s.card = r) : Fin r → ι :=
  fun i => s.toList.get (i.cast (by simp [e]))

lemma word_spec (s : Multiset ι) (e : s.card = r) :
    (↑(List.ofFn (word s e)) : Multiset ι) = s := by
  have he : ∀ (r : ℕ) (l : List ι) (d : l.length = r), List.ofFn (fun i : Fin r =>
      l.get (i.cast d.symm)) = l := by
    intro r l d
    subst r
    exact List.ofFn_get l
  unfold word
  rw [he r s.toList (by simp [e]),Multiset.coe_toList]

end
end HFold
