-- spec 043 FR17: a file a module read through I/O (`include_str`), unchanged and then changed
-- while the module's import is edited (Lake itself tracks no such file).
-- incr-lake: Ws/A.lean
def a : Nat := 1
-- incr-lake: Ws/data.txt
hello
-- incr-lake: Ws/B.lean
import Ws.A
def s : String := include_str "data.txt"
-- incr-lake: edit Ws/A.lean
def a : Nat := 2
-- incr-lake: edit Ws/A.lean
def a : Nat := 3
-- incr-lake: also Ws/data.txt
world
