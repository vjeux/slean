import Lean
open Lean Parser

/-- How many small objects `x` allocates. -/
def allocates {ε α : Type} (x : EIO ε α) : IO (Nat × Bool) := do
  let before ← IO.getNumHeartbeats
  let r ← x.toBaseIO
  let after ← IO.getNumHeartbeats
  return (after - before, r matches .ok _)

/-- What the parsers in the entries of the parsers' extension allocate while they're made: each is a constant that's evaluated, and isn't the
extension's state yet. (Lean has machine code for the core library's, which makes its strings and names once a process; slean evaluates them
at each import, with twice as many objects in all. From Lean 4.37.0 on a parser is evaluated when it's first used, and by no import.) -/
unsafe def ofParsers (state : ParserExtension.State) (entries : Array (Array EnvExtensionEntry)) (ctx : ImportM.Context) : IO Nat := do
  if version.minor ≥ 37 then return 0
  let mut all := 0
  for e in entries.flatten do
    let e : ScopedEnvExtension.Entry ParserExtension.OLeanEntry := unsafeCast e
    if let .global (.parser _ constant ..) := e then
      let (n, true) ← allocates ((mkParserOfConstant state.categories constant) ctx) | throw (IO.userError s!"{constant}")
      all := all + n
  return all

/-- What each extension's `addImportedFn` allocates for the entries of an import: its name, how many entries there are, and the heartbeats
(one for each small object that's allocated), those of the parsers' own making left out. -/
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let imports : List Import := args.map fun m => { module := m.toName }
  let env ← importModules imports.toArray {} (loadExts := true)
  for ext in ← persistentEnvExtensionsRef.get do
    let entries := (ext.toEnvExtension.getState env).importedEntries
    let n : Nat := entries.foldl (fun n a => n + a.size) 0
    if n > 0 then
      let (all, ok) ← allocates ((ext.addImportedFn entries) { env, opts := {} })
      let parsers ← if ext.name == ``parserExtension then ofParsers (parserExtension.getState env) entries { env, opts := {} } else pure 0
      IO.println s!"{ext.name} {n} {all - parsers} {if ok then "ok" else "error"}"
