import Lean
/-! The declarations that an environment linter names stand in the order of their lines, two of them that read alike without quotes included. -/
open Lean Linter.EnvLinter

namespace T
def «a.b» := 1
def x := 2
def a.b := 3
def «y z» := 4
def y.z := 5
end T

#eval show CoreM Unit from do
  let names := [`T.y.z, `T.a.b, `T.x, .str `T "y z", .str `T "a.b"]
  let sorted ← sortResults (names.foldl (fun m n => m.insert n ()) (∅ : Std.HashMap Name Unit))
  IO.println (sorted.map (·.1))
  logInfo (← printWarnings (names.foldl (fun m n => m.insert n m!"said") ∅))
