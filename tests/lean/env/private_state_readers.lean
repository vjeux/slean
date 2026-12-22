import Lean
/-! The private functions of `Lean.Environment` that take the extensions' states themselves, reached by
name as `open private` does: no option is set, and no function of Lean's library calls them by name.
slean computes an extension's state when it is first read, and these must find the state like any other
reader (spec 015 FR84, spec 017 FR23). -/
open Lean Meta Elab Command
/-- `priv% n` is the private `n` of `Lean.Environment`. -/
elab "priv% " n:ident : term => do
  let p := mkPrivateNameCore `Lean.Environment n.getId
  unless (← getEnv).contains p do throwError "no {p}"
  let info ← getConstInfo p
  return mkConst p (← mkFreshLevelMVars info.levelParams.length)
@[noinline] def held (x : α) : α := x
def statesOf (env : Environment) : Array EnvExtensionState :=
  (priv% Lean.Kernel.Environment.extensions) ((priv% Lean.VisibilityMap.private) ((priv% Lean.Environment.base) env))

unsafe def ask : CommandElabM Unit := do
  let env ← getEnv
  let states := statesOf env
  let modules := env.header.moduleNames.size
  let get {σ : Type} [Inhabited σ] (ext : EnvExtension σ) (states : Array EnvExtensionState) : σ :=
    (priv% Lean.EnvExtension.getStateImpl) ext states
  -- a persistent extension's state, and one whose entries are kept by scope
  let classes := (held classExtension).toEnvExtension
  let insts := (held instanceExtension).ext.toEnvExtension
  IO.println s!"getStateImpl: {(get classes states).importedEntries.size == modules}"
  IO.println s!"a class it finds: {((get classes states).state.2.outParamMap.find? ``Membership).isSome}"
  match (get insts states).state.stateStack with
  | top :: _ => IO.println s!"instances: {!top.state.instanceNames.isEmpty}"
  | [] => IO.println "no scope"
  -- every persistent extension of the library
  let mut n := 0
  for e in ← persistentEnvExtensionsRef.get do n := n + (get e.toEnvExtension states).importedEntries.size
  IO.println s!"all: {decide (n > modules)}"

unsafe def change : CommandElabM Unit := do
  let env ← getEnv
  let states := statesOf env
  let modules := env.header.moduleNames.size
  let ext := (held classExtension).toEnvExtension
  let get := (priv% Lean.EnvExtension.getStateImpl) ext
  let more := (priv% Lean.EnvExtension.modifyStateImpl) ext states fun s =>
    { s with importedEntries := s.importedEntries.push #[] }
  IO.println s!"modifyStateImpl: {(get more).importedEntries.size - modules} more, {(get states).importedEntries.size - modules} here"
  let back := (priv% Lean.EnvExtension.setStateImpl) ext more (get states)
  IO.println s!"setStateImpl: {(get back).importedEntries.size - modules} more"
  let insts := (held instanceExtension).ext.toEnvExtension
  let gone := (priv% Lean.EnvExtension.modifyStateImpl) insts states fun s =>
    match s.state.stateStack with
    | top :: rest => { s with state := { s.state with stateStack := { top with state := { top.state with erased := top.state.erased.insert `gone } } :: rest } }
    | [] => s
  match ((priv% Lean.EnvExtension.getStateImpl) insts gone).state.stateStack with
  | top :: _ => IO.println s!"a scope's state changed: {top.state.erased.contains `gone} {!top.state.instanceNames.isEmpty}"
  | [] => IO.println "no scope"
#eval change
#eval ask
