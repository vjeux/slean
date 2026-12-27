module
public import Lean
import all Lean.Environment
meta import all Lean.Environment
public meta import Lean
/-!
spec 017 FR72: Lean code that changes an environment in place, on one of two ways, and reads the extensions' states behind them finds
every imported entry. The code may have let go of a part of the object by then, so nobody looks at anything but the field that's read.
-/
open Lean Elab Command

meta unsafe def countImpl (exts : Array EnvExtensionState) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) : Nat :=
  (ext.toEnvExtension.getStateImpl exts).importedEntries.foldl (fun n e => n + e.size) 0

@[implemented_by countImpl]
meta opaque count (exts : Array EnvExtensionState) (ext : PersistentEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState) : Nat

@[noinline] meta def other (d : Kernel.Diagnostics) (i : Nat) : Kernel.Diagnostics := { d with enabled := i % 2 == 0 }

/-- Changes the environment that it's given twice or once, a few times, and then gives its states. -/
meta partial def statesOf (i : Nat) : StateM Kernel.Environment (Array EnvExtensionState) := do
  modify fun env => { env with diagnostics := other env.diagnostics i }
  if (← get).diagnostics.enabled then modify fun env => { env with diagnostics := other env.diagnostics (i + 1) }
  if i > 2 then return (← get).extensions
  statesOf (i + 1)

meta partial def irStatesOf (i : Nat) : StateM Kernel.Environment (Array EnvExtensionState) := do
  modify fun env => { env with diagnostics := other env.diagnostics i }
  if (← get).diagnostics.enabled then modify fun env => { env with diagnostics := other env.diagnostics (i + 1) }
  if i > 2 then return (← get).irBaseExts
  irStatesOf (i + 1)

@[noinline] meta def no (c : Option AsyncContext) (i : Nat) : Option AsyncContext := if i > 100 then c else none

meta partial def serverStatesOf (i : Nat) : StateM Environment (Array EnvExtensionState) := do
  modify fun env => { env with asyncCtx? := no env.asyncCtx? i }
  if (← get).asyncCtx?.isNone then modify fun env => { env with asyncCtx? := no env.asyncCtx? (i + 1) }
  if i > 2 then return (← get).serverBaseExts
  serverStatesOf (i + 1)

meta def show' (states : Array EnvExtensionState) : CommandElabM Unit := do
  for ext in ← persistentEnvExtensionsRef.get do
    if ext.name matches ``Lean.declRangeExt | ``Lean.docStringExt | `Lean.IR.declMapExt | `Lean.Compiler.LCNF.baseExt | `Lean.Compiler.LCNF.monoExt | `Lean.Compiler.LCNF.impureSigExt | `Lean.protectedExt then
      logInfo m!"{ext.name} {count states ext}"

run_cmd do show' ((statesOf 0).run' (← getEnv).base.private)
run_cmd do show' ((irStatesOf 0).run' (← getEnv).base.private)
run_cmd do show' ((serverStatesOf 0).run' (← getEnv))
