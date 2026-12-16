module
public meta import Lean.Elab.Command
/-!
spec 017 FR6: the import of a module system file gives every imported module the IR phases and
flags Lean's `importModulesCore` gives it. A `meta import` reaches `Init.SizeOf` and
`Init.Meta.Defs` both at compile time and at run time, so their phases are `all`; slean once gave
them `comptime`, because the recursion read the flags after they were raised.
-/
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.header.modules
  let cnt (p : IRPhases) := (mods.filter (fun m => m.irPhases == p)).size
  logInfo m!"modules {mods.size} runtime {cnt .runtime} comptime {cnt .comptime} all {cnt .all} hasData {(mods.filter (·.hasData)).size} importAll {(mods.filter (·.importAll)).size} exported {(mods.filter (·.isExported)).size}"
  for m in mods do
    if m.module == `Init.SizeOf || m.module == `Init.Meta.Defs || m.module == `Lean.Elab.Command then
      logInfo m!"{m.module} {repr m.irPhases} {m.hasData} {m.importAll} {m.isExported} {m.isMeta}"
