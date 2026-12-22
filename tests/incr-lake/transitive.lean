-- spec 043 FR17: A → B → C. An edit of `A` no module reads, then one `C` reads through its kernel
-- check (`rfl` unfolds `c`, `b` and `a`) while `B`'s outputs stay the same.
-- incr-lake: Ws/A.lean
def a : Nat := 1
def a2 : Nat := 2
-- incr-lake: Ws/B.lean
import Ws.A
def b : Nat := a
-- incr-lake: Ws/C.lean
import Ws.B
def c : Nat := b + 1
theorem tc : c = 2 := rfl
-- incr-lake: edit Ws/A.lean
def a : Nat := 1
def a2 : Nat := 3
-- incr-lake: edit Ws/A.lean
def a : Nat := 0 + 1
def a2 : Nat := 3
