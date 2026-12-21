-- spec 017 FR45: modules whose last components are `2607.27197` (a `.` of its own) and `103`
-- (digits only) build as their own `.slean` files, are found by their importers, and an edit of
-- one cuts off or rebuilds what reads it, every output a clean build's (a key split at every `.`
-- looked for `Ws/Arxiv/2607.olean` and failed the build; `103` was stored as a number).
-- incr-lake: Ws/Base.lean
def base : Nat := 1
-- incr-lake: Ws/Arxiv/2607.27197.lean
import Ws.Base
def arxiv : Nat := base + 1
-- incr-lake: Ws/ErdosProblems/103.lean
import Ws.Base
def erdos : Nat := base + 2
-- incr-lake: Ws/Use.lean
import Ws.Arxiv.«2607.27197»
import Ws.ErdosProblems.«103»
theorem use : arxiv + erdos = 5 := rfl
-- incr-lake: edit Ws/ErdosProblems/103.lean cut=Ws.Use
import Ws.Base
def erdos : Nat := base + 2
def erdos2 : Nat := 7
-- incr-lake: edit Ws/Arxiv/2607.27197.lean rebuilt=Ws.Use
import Ws.Base
def arxiv : Nat := 1 + base
