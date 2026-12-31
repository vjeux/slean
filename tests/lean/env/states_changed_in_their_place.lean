import Lean
open Lean

/-!
A program's function that changes an extension's state is given that state alone, as by stock Lean (spec 002 FR34): so an array or a map in it is changed in
its place. `dbgTraceIfShared` says "copied" where somebody else holds it, too.
-/

@[noinline] def add (s : AliasState) (n : Name) : AliasState := (dbgTraceIfShared "  copied" s).insert n [n]
@[noinline] def addTo (s : List AliasEntry × AliasState) (n : Name) : List AliasEntry × AliasState :=
  let (entries, state) := dbgTraceIfShared "  the pair copied" s
  ((n, n) :: entries, add state n)

/-- A table of Lean's, with a program's function for an entry more. -/
def mine : SimplePersistentEnvExtension AliasEntry AliasState := { aliasExtension with addEntryFn := fun s (n, _) => addTo s n }

/-- Three writes to a table that nobody else has. -/
def says (what : String) (env : Environment) (write : Name → Environment → Environment) : IO Unit := do
  IO.eprintln what
  let env := aliasExtension.toEnvExtension.setState env { importedEntries := #[], state := ([], SMap.empty.insert `a [`a]) }
  let env := (List.range 3).foldl (fun env i => write (.num `n i) env) env
  let (entries, state) := (aliasExtension.toEnvExtension.getState env).state
  IO.println s!"{what}: {entries.map (·.1)}, {(state.find? (.num `n 2)).isSome}"

#eval show CoreM Unit from do
  let env ← getEnv
  says "PersistentEnvExtension.addEntry" env fun n env => PersistentEnvExtension.addEntry mine env (n, n)
  says "PersistentEnvExtension.modifyState" env fun n env => PersistentEnvExtension.modifyState aliasExtension env fun s => addTo s n
  says "SimplePersistentEnvExtension.modifyState" env fun n env => SimplePersistentEnvExtension.modifyState aliasExtension env fun s => add s n
  says "EnvExtension.modifyState" env fun n env => aliasExtension.toEnvExtension.modifyState env fun s => { s with state := addTo s.state n }
