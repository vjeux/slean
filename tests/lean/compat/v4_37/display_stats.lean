import Lean

/-!
spec 036 FR5 (v4.37 drift: `Lean.Environment.displayStats`, the statistics `lean --stats` prints):
v4.37 counts the imported constants over their trees (`ImportedConsts.size`), and it no longer
prints a "number of buckets" line, since `map₁` stopped being a hash map. The output is compared
with stock Lean's.
-/

open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let (out, _) ← IO.FS.withIsolatedStreams env.displayStats
  let lines := out.splitOn "\n"
  IO.println (lines.filter (·.startsWith "number of imported consts"))
  IO.println (lines.any (·.startsWith "number of buckets"))
  IO.println (lines.filter (·.startsWith "number of imported consts") ==
    [s!"number of imported consts:             {env.constants.map₁.size}"])
