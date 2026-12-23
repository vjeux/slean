-- spec 043 FR17: a constant added to a module under a name an importer looked up and did not
-- find changes that importer (`one` inside `namespace Y` asks for `Y.one` first), and not one
-- that never asked for it.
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
-- incr-lake: edit Ws/A.lean
def one : Nat := 1
def Y.one : Nat := 2
