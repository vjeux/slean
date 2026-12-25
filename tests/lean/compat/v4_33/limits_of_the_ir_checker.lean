import Lean

/-!
spec 036 FR3: `Lean.IR.Checker`'s limits, whose functions `lean.h` has inline up to Lean 4.35: a file that calls one gets its number, and the constants made of them are the same. (From Lean 4.35 on they are `Lean`'s own, in
`Lean.Runtime`.)
-/

open Lean.IR.Checker

#eval (getMaxCtorFields (), getMaxCtorScalarsSize (), getMaxCtorTag (), getUSizeSize ())
#eval (maxCtorFields, maxCtorScalarsSize, maxCtorTag, usizeSize)
/-- The same from compiled code: a closure of one, and a call that no constant takes out. -/
@[noinline] def limits (u : Unit) : List Nat := [getMaxCtorFields, getMaxCtorScalarsSize, getMaxCtorTag, getUSizeSize].map (· u)
#eval limits ()
#eval (List.range 300).foldl (fun n _ => n + (limits ()).foldl (· + ·) 0) 0
