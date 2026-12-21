-- spec 043 FR17: a notation changed (how importers parse) elaborates every importer: a parse
-- reads what no recording sees.
-- incr-lake: Ws/A.lean
def plus (a b : Nat) : Nat := a + b
infixl:65 " +++ " => plus
-- incr-lake: Ws/B.lean
import Ws.A
def b : Nat := 1 +++ 2 * 3
-- incr-lake: Ws/C.lean
import Ws.A
def c : Nat := plus 1 2
-- incr-lake: edit Ws/A.lean rebuilt=Ws.B,Ws.C
def plus (a b : Nat) : Nat := a + b
infixl:75 " +++ " => plus
