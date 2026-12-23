-- spec 043 FR17: an edit reverted. Lake's artifact cache restores the module's earlier version,
-- and its importers' that were built against it.
-- incr-lake: Ws/A.lean
def f : Nat := 1
-- incr-lake: Ws/B.lean
import Ws.A
def g : Nat := 2
theorem tg : g = 2 := rfl
-- incr-lake: Ws/C.lean
import Ws.B
def h : Nat := g + 1
-- incr-lake: edit Ws/A.lean
def f : Nat := 1
def unused : Nat := 5
-- incr-lake: edit Ws/A.lean
def f : Nat := 1
