-- spec 043 FR17: a macro's new expansion elaborates the importers that expand it.
-- incr-lake: Ws/A.lean
macro "mynum" : term => `(1)
def a : Nat := 0
-- incr-lake: Ws/B.lean
import Ws.A
def b : Nat := mynum
-- incr-lake: edit Ws/A.lean rebuilt=Ws.B
macro "mynum" : term => `(2)
def a : Nat := 0
