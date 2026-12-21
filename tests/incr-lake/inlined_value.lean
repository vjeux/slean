-- spec 043 FR17: an importer whose compiled code inlined an imported definition's value
-- elaborates again when that value changes, though no declaration it names changed: `c`'s code
-- folds `8 + b` with `b`'s compiled body `9 + a`. The edit changes `b`'s compiler declarations
-- (`Lean.Compiler.LCNF.baseExt`, `monoExt`, its IR), which the importer's compiler read by name.
-- In a module file the compiler's declarations are the `.ir` part's.
-- incr-lake: Ws/A.lean
def a : Nat := 10
-- incr-lake: Ws/B.lean
import Ws.A
def b : Nat := 9 + a
-- incr-lake: Ws/C.lean
import Ws.B
def c : Nat := 8 + b
-- incr-lake: Ws/MA.lean
module
@[expose] public def ma : Nat := 10
-- incr-lake: Ws/MB.lean
module
public import Ws.MA
@[expose] public def mb : Nat := 9 + ma
-- incr-lake: Ws/MC.lean
module
public import Ws.MB
public def mc : Nat := 8 + mb
-- incr-lake: edit Ws/A.lean rebuilt=Ws.B,Ws.C
def a : Nat := 9
-- incr-lake: edit Ws/MA.lean rebuilt=Ws.MB,Ws.MC
module
@[expose] public def ma : Nat := 9
