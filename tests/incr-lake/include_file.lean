-- spec 043 FR13, FR16: a file a module read through I/O (`include_str`) is kept with its reads
-- by what the module saw of it: the module is cut off while the file holds it, and elaborated
-- again once it does not (Lake itself tracks no such file).
-- incr-lake: Ws/A.lean
def a : Nat := 1
-- incr-lake: Ws/data.txt
hello
-- incr-lake: Ws/B.lean
import Ws.A
def s : String := include_str "data.txt"
-- incr-lake: edit Ws/A.lean cut=Ws.B
def a : Nat := 2
-- incr-lake: edit Ws/A.lean rebuilt=Ws.B
def a : Nat := 3
-- incr-lake: also Ws/data.txt
world
