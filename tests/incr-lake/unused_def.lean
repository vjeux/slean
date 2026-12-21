-- spec 043 FR17: an edit of a definition no importer reads keeps the importers that read
-- something else of the module (`Ws.B` reads `g`, `Ws.C` reads `Ws.B`'s `h`), and elaborates
-- the importer that reads it (`Ws.D` reads `f`).
-- incr-lake: Ws/A.lean
def f : Nat := 1
theorem t : f = 1 := rfl
def g : Nat := 2
-- incr-lake: Ws/B.lean
import Ws.A
def h : Nat := g + 1
-- incr-lake: Ws/C.lean
import Ws.B
theorem c : h = 3 := rfl
-- incr-lake: Ws/D.lean
import Ws.A
def d : Nat := f + 1
-- incr-lake: edit Ws/A.lean cut=Ws.B,Ws.C rebuilt=Ws.D
def f : Nat := 0 + 1
theorem t : f = 1 := rfl
def g : Nat := 2
-- incr-lake: edit Ws/A.lean rebuilt=Ws.B,Ws.C
def f : Nat := 0 + 1
theorem t : f = 1 := rfl
def g : Nat := 1 + 1
