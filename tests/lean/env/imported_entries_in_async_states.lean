module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
/-!
spec 017 FR72: Lean code that takes the extensions' states an asynchronous constant's elaboration left
(`AsyncConst.exts?`) finds each imported entry in them.
-/
open Lean Elab Command

meta unsafe def countImpl (env : Environment) (c : Name) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) : Option Nat := do
  let c ← env.asyncConstsMap.private.find? c
  let exts ← c.exts?
  return (ext.toEnvExtension.getStateImpl exts.get).importedEntries.foldl (fun n e => n + e.size) 0

@[implemented_by countImpl]
meta opaque count (env : Environment) (c : Name) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) : Option Nat

theorem A.x : 1 + 1 = 2 := by simp

run_cmd do
  let env ← getEnv
  for ext in ← persistentEnvExtensionsRef.get do
    if ext.name matches ``Lean.declRangeExt | ``Lean.docStringExt | `Lean.IR.declMapExt | `Lean.Compiler.LCNF.baseExt | `Lean.Compiler.LCNF.monoExt | `Lean.Compiler.LCNF.impureSigExt | `Lean.protectedExt then
      logInfo m!"{ext.name} {count env ``A.x ext}"
