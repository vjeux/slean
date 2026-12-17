import Lean
/-!
The specializer's traces (spec 023 FR69): candidates with their `SpecEntry`, the cache keys, each
round's working and resulting declarations, and the next round's parameter information, listed
in `localSpecParamInfo`'s own order (`Std.HashMap.toList`).
-/
set_option trace.Compiler.specialize.step true in
set_option trace.Compiler.specialize.info true in
set_option trace.Compiler.specialize.candidate true in
def g (xs : List Nat) : List Nat := xs.map (· + 1) |>.filter (· > 2)
