-- spec 043 FR17: a `@[simp]` lemma added to a module changes the importers that run `simp`, and
-- not one that runs none.
-- incr-lake: Ws/A.lean
def f (n : Nat) : Nat := n + 0
theorem f_eq (n : Nat) : f n = n := rfl
-- incr-lake: Ws/B.lean
import Ws.A
theorem t (n : Nat) : f n + 0 = n := by simp [f]
-- incr-lake: Ws/C.lean
import Ws.A
def c : Nat := f 2
-- incr-lake: edit Ws/A.lean
def f (n : Nat) : Nat := n + 0
@[simp] theorem f_eq (n : Nat) : f n = n := rfl
