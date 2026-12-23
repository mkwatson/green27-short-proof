import Staircase.Support
import Staircase.M4Cost

namespace Green27.M4
variable {G : Type*} [AddCommGroup G]
def pairSum (R : Finset G) : Sym2 R → G :=
  Sym2.lift ⟨fun x y => (x:G) + (y:G), fun _ _ => add_comm _ _⟩

end Green27.M4
