import Lean
/-!
spec 017 FR72: Lean code that reads the imported entries itself, from an extension's state or from the
modules' data, finds them all. An import from a pack leaves six extensions' entries to be built when
they are read: `lean --stats` and code that counted them found none (adversarial-tests, Dec 21).

The totals leave out `Lean.Elab.ConfigEval.DeriveEvalConfigItem`: the compiler lifts one function there
out of two copies of a loop, and takes the two for one only where their join points' parameters come in
the same order, which may be another in slean (spec 001 DEC-9).
-/
open Lean Elab Command

def count (es : Array (Array EnvExtensionEntry)) : Nat := es.foldl (fun n e => n + e.size) 0

/-- One module's entries of the extension `ext`, from its data. -/
def ofModule (env : Environment) (mod ext : Name) : Array EnvExtensionEntry := Id.run do
  let some i := env.getModuleIdx? mod | return #[]
  for (n, es) in env.header.moduleData[i]!.entries do
    if n == ext then return es
  return #[]

unsafe def docStringsImpl (es : Array EnvExtensionEntry) : Array (Name × String) := unsafeCast es
@[implemented_by docStringsImpl]
opaque docStrings (es : Array EnvExtensionEntry) : Array (Name × String)

unsafe def entriesImpl (α : Type) (es : Array (Array α)) : Array (Array EnvExtensionEntry) := unsafeCast es
@[implemented_by entriesImpl]
opaque entries (α : Type) (es : Array (Array α)) : Array (Array EnvExtensionEntry)

-- One module's data, before anything reads the extension otherwise.
run_cmd do
  let env ← getEnv
  let docs := ofModule env `Init.Prelude ``Lean.docStringExt
  logInfo m!"{docs.size} {(docStrings docs).any (·.1 == ``Nat)} {(ofModule env `Init.Prelude ``Lean.declRangeExt).size}"

-- A state's imported entries, taken with its function and seen by a function that changes it.
run_cmd do
  let env ← getEnv
  logInfo m!"{count (entries _ (declRangeExt.toEnvExtension.getState env).importedEntries)}"
  let env := docStringExt.toEnvExtension.modifyState (asyncMode := .local) env fun s =>
    dbg_trace "{count (entries _ s.importedEntries)}"; s
  logInfo m!"{env.header.moduleNames.size}"

-- Every extension's, both ways.
run_cmd do
  let env ← getEnv
  let mut ofModules : NameMap Nat := {}
  let mut totals : NameMap Nat := {}
  for d in env.header.moduleData, m in env.header.moduleNames do
    for (n, es) in d.entries do
      ofModules := ofModules.insert n (ofModules.getD n 0 + es.size)
      unless m == `Lean.Elab.ConfigEval.DeriveEvalConfigItem do
        totals := totals.insert n (totals.getD n 0 + es.size)
  for ext in ← persistentEnvExtensionsRef.get do
    let n := count (ext.toEnvExtension.getState env).importedEntries
    unless n == ofModules.getD ext.name 0 do logInfo m!"{ext.name}: {n} {ofModules.getD ext.name 0}"
  let all := (← persistentEnvExtensionsRef.get).foldl (fun n e => n + totals.getD e.name 0) 0
  logInfo m!"{all}"
  for n in [``Lean.declRangeExt, ``Lean.docStringExt, `Lean.IR.declMapExt, `Lean.Compiler.LCNF.baseExt, `Lean.Compiler.LCNF.monoExt,
      `Lean.Compiler.LCNF.impureSigExt, `Lean.protectedExt] do
    logInfo m!"{n} {totals.getD n 0}"
