-- spec 043 FR17: an instance added to a module elaborates the importers whose instance
-- resolution may find it.
-- incr-lake: Ws/A.lean
class Size (α : Type) where
  size : Nat
instance : Size Nat := ⟨1⟩
-- incr-lake: Ws/B.lean
import Ws.A
def b : Nat := Size.size Nat
theorem b_eq : b = 1 := rfl
-- incr-lake: edit Ws/A.lean rebuilt=Ws.B
class Size (α : Type) where
  size : Nat
instance : Size Nat := ⟨1⟩
instance (priority := high) natSize2 : Size Nat := ⟨1⟩
