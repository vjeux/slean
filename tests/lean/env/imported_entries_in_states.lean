module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
/-!
spec 017 FR72: Lean code that takes the extensions' states from the environment's own array finds each
state as an import computes it, with every imported entry. slean kept a function in the place of a
state nothing had read yet: this file crashed `lean` (Dec 21).
-/
open Lean Elab Command

meta unsafe def protectedImpl (env : Environment) : Nat × Bool × Nat :=
  let s := protectedExt.toEnvExtension.getStateImpl env.base.private.extensions
  (s.state.1.length, s.state.2.contains `A.x, s.importedEntries.foldl (fun n e => n + e.size) 0)

@[implemented_by protectedImpl]
meta opaque protected' (env : Environment) : Nat × Bool × Nat

meta unsafe def countImpl (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) : Nat :=
  (ext.toEnvExtension.getStateImpl env.base.private.extensions).importedEntries.foldl (fun n e => n + e.size) 0

@[implemented_by countImpl]
meta opaque count (env : Environment) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) : Nat

run_cmd logInfo m!"{(protected' (← getEnv))}"

protected def A.x := 1

run_cmd logInfo m!"{(protected' (← getEnv))}"

run_cmd do
  let env ← getEnv
  for ext in ← persistentEnvExtensionsRef.get do
    if ext.name matches ``Lean.declRangeExt | ``Lean.docStringExt | `Lean.IR.declMapExt | `Lean.Compiler.LCNF.baseExt | `Lean.Compiler.LCNF.monoExt | `Lean.Compiler.LCNF.impureSigExt | `Lean.protectedExt then
      logInfo m!"{ext.name} {count env ext}"
