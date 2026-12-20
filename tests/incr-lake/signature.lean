-- spec 043 FR17: a change of a definition's type elaborates the importer that reads it; the
-- importer of that importer, which reads none of what it changed, is kept.
-- incr-lake: Ws/A.lean
def f (n : Nat) : Nat := n + 1
def k : Nat := 7
-- incr-lake: Ws/B.lean
import Ws.A
def g : Nat := 5
#check f
-- incr-lake: Ws/C.lean
import Ws.B
def c : Nat := g
-- incr-lake: edit Ws/A.lean rebuilt=Ws.B cut=Ws.C
def f (n : Nat) : Int := n + 1
def k : Nat := 7
