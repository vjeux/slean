-- spec 043 FR17: a constant added to a module under a name an importer looked up and did not
-- find elaborates that importer (absent names are reads too: `one` inside `namespace Y` asks for
-- `Y.one` first); an importer that never asked for it is kept.
-- incr-lake: Ws/A.lean
def one : Nat := 1
-- incr-lake: Ws/B.lean
import Ws.A
namespace Y
def b : Nat := one
end Y
-- incr-lake: Ws/C.lean
import Ws.A
def c : Nat := one
-- incr-lake: edit Ws/A.lean rebuilt=Ws.B cut=Ws.C
def one : Nat := 1
def Y.one : Nat := 2
