import Lean
import Lake
/-!
spec 017 FR27: each extension has of each module just the array that the module lists for it, as `setImportedEntries` gives them out, and `setImportedIREntries` those of its code. And where a program puts an
extension into the list a second time, under another name and with the same state, that state has of each module what the module lists last for one of the two names.
-/
open Lean

unsafe def sameUnsafe (a b : Array EnvExtensionEntry) : Bool := a.isEmpty && b.isEmpty || ptrEq a b
@[implemented_by sameUnsafe] opaque same (a b : Array EnvExtensionEntry) : Bool

run_cmd do
  let env ← getEnv
  let exts ← persistentEnvExtensionsRef.get
  let mut places : Std.HashMap Name Nat := {}
  for (e, i) in exts.zipIdx do places := places.insert e.name i
  let mut right : Nat := 0
  let mut some' : Nat := 0
  let mut wrong : Array (Name × Name) := #[]
  for (d, m) in env.header.moduleData.zipIdx do
    let mut listed : Std.HashMap Nat (Array EnvExtensionEntry) := {}
    for (n, es) in d.entries do
      if let some i := places[n]? then listed := listed.insert i es
    for (e, i) in exts.zipIdx do
      let its := (e.toEnvExtension.getState env).importedEntries[m]!
      if same its (listed[i]?.getD #[]) then
        right := right + 1
        unless its.isEmpty do some' := some' + 1
      else if wrong.size < 5 then wrong := wrong.push (env.header.moduleNames[m]!, e.name)
  logInfo m!"{right} of an extension and a module are right, {some'} of these with something; wrong: {wrong}"
  let mut entries : Nat := 0
  let mut arrays : Nat := 0
  for e in exts do
    for m in [0:env.header.moduleNames.size] do
      let its := e.getModuleIREntries env m
      entries := entries + its.size
      unless its.isEmpty do arrays := arrays + 1
  logInfo m!"{entries} entries of the modules' code in {arrays} arrays"

/-- What the extension of the name `n` in `exts` has in an import of `mods`, in all. -/
def count (env : Environment) (n : Name) : Elab.Command.CommandElabM (Array Nat) := do
  let exts ← persistentEnvExtensionsRef.get
  return (exts.filter (·.name == n)).map fun e => (e.toEnvExtension.getState env).importedEntries.foldl (init := 0) fun k es => k + es.size

run_cmd do
  let mods : Array Import := #[{ module := `Init.Data.List.Basic }, { module := `Lean.Elab.Command }]
  let before ← persistentEnvExtensionsRef.get
  let names := #[`Lean.aliasExtension, `Lean.Meta.instanceExtension, `no.such, `Lean.protectedExt]
  let say (what : String) : Elab.Command.CommandElabM Unit := do
    let env ← importModules mods {} (loadExts := false)
    let all ← names.mapM (count env)
    let size := (env.find? `List.map).isSome
    logInfo m!"{what}: {all}, {size}"
  say "as it is"
  let some alias := before.find? (·.name == `Lean.aliasExtension) | throwError "no aliases"
  let some protect := before.find? (·.name == `Lean.protectedExt) | throwError "no protected names"
  try
    -- one of another name that nobody has anything for
    persistentEnvExtensionsRef.set (before.push { alias with name := `no.such })
    say "the aliases' once more, for nothing"
    -- and one whose name has something: both have one state
    persistentEnvExtensionsRef.set (before.push { alias with name := `Lean.Meta.instanceExtension })
    say "the aliases' once more, for the instances"
    persistentEnvExtensionsRef.set (before.push { protect with name := `Lean.aliasExtension })
    say "the protected names' once more, for the aliases"
    persistentEnvExtensionsRef.set (#[{ alias with name := `no.such }] ++ before)
    say "ahead of all, for nothing"
  finally persistentEnvExtensionsRef.set before
