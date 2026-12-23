module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
/-!
spec 017 FR72: the imported entries in the environment's other two arrays of states, the interpreter's
(`irBaseExts`) and the language server's (`serverBaseExts`), read by Lean code itself. (Without those of
`Lean.Elab.ConfigEval.DeriveEvalConfigItem`: imported_entries_read.lean says why.)
-/
open Lean Elab Command

meta unsafe def countImpl (leftOut : Option ModuleIdx) (exts : Array EnvExtensionState) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) : Nat :=
  let es := (ext.toEnvExtension.getStateImpl exts).importedEntries
  es.foldl (fun n e => n + e.size) 0 - (leftOut.bind (es[·.toNat]?)).elim 0 Array.size

@[implemented_by countImpl]
meta opaque count (leftOut : Option ModuleIdx) (exts : Array EnvExtensionState) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) : Nat

meta def show' (exts : Array EnvExtensionState) : CommandElabM Unit := do
  let leftOut := (← getEnv).getModuleIdx? `Lean.Elab.ConfigEval.DeriveEvalConfigItem
  for ext in ← persistentEnvExtensionsRef.get do
    if ext.name matches ``Lean.declRangeExt | ``Lean.docStringExt | `Lean.IR.declMapExt | `Lean.Compiler.LCNF.baseExt | `Lean.Compiler.LCNF.monoExt | `Lean.Compiler.LCNF.impureSigExt | `Lean.protectedExt then
      logInfo m!"{ext.name} {count leftOut exts ext}"

run_cmd show' (← getEnv).base.private.irBaseExts
run_cmd show' (← getEnv).serverBaseExts
