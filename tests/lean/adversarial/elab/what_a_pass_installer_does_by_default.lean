import Lean
/-! `PassInstaller`'s `default` on Lean 4.37: its installer throws, as `CoreM`'s default does. (specs/002-port-structure/spec.md, FR36) -/
open Lean Compiler LCNF

run_meta do
  for passes in [#[], #[(default : Pass)]] do
    try
      let after ← (default : PassInstaller).install passes
      IO.println s!"{after.size} passes"
    catch e => IO.println s!"throws {← e.toMessageData.toString}"
