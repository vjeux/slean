import Lean
open Lean

/-!
A write to an extension's state that its mode doesn't allow panics and gives the environment back; any other changes it, the generation
first (`EnvExtension.modifyStateCore`). And what a program's calls of the scope operations make of the stacks of all scoped extensions
and of their generations.
-/

/-- An environment in a branch of its own: that of the theorem `n`, whose elaboration has begun. -/
def branch (env : Environment) (n : Name) : IO Environment :=
  return (← env.unlockAsync.addConstAsync n .thm (reportExts := false)).asyncEnv

def gen (ext : EnvExtension σ) (env : Environment) : Nat := (ext.genIdx?.map (EnvExtension.getGenAt env ·)).getD 0

/-- `ext` with these indices: past what an environment has, where they're large. (Its constructor is private: it's named as Lean names it.) -/
elab "private_constructor" : term => return mkConst (mkPrivateNameCore `Lean.Environment `Lean.EnvExtension.mk)
def at_ (ext : EnvExtension σ) (idx : Nat) (genIdx? : Option Nat) : EnvExtension σ :=
  private_constructor idx ext.mkInitial ext.asyncMode ext.replay? ext.name genIdx? ext.logWrites

run_cmd
  let env ← getEnv
  let inside ← branch env `a.b
  let ext := Meta.instanceExtension.ext.toEnvExtension
  for (place, env) in [("the main branch", env), ("a theorem's", inside)] do
    for (how, mode) in [("local", EnvExtension.AsyncMode.local), ("mainOnly", .mainOnly), ("sync", .sync), ("async", .async .mainEnv), ("asyncEnv", .async .asyncEnv)] do
      for decl in [Name.anonymous, `a.b, `a.b.c, `x] do
        for bump in [true, false] do
          let to := ext.modifyState env id (asyncMode := mode) (asyncDecl := decl) (bumpGen := bump) (log := .unlogged)
          IO.println s!"{place}, {how}, {decl}, {bump}: {gen ext to - gen ext env}"

run_cmd
  let env ← getEnv
  let inside ← branch env `a.b
  let ext := Meta.instanceExtension.ext.toEnvExtension
  for (place, env) in [("the main branch", env), ("a theorem's", inside)] do
    for (which, far) in [("no such generation", at_ ext ext.idx (some 1000)), ("no such state", at_ ext 100000 ext.genIdx?), ("neither", at_ ext 100000 (some 1000))] do
      for (how, mode) in [("local", EnvExtension.AsyncMode.local), ("mainOnly", .mainOnly), ("sync", .sync)] do
        for bump in [true, false] do
          let to := far.modifyState env id (asyncMode := mode) (bumpGen := bump) (log := .unlogged)
          IO.println s!"{which}, {place}, {how}, {bump}: {gen ext to - gen ext env} {(ext.getState to).state.stateStack.length}"

/-- How many states all scoped extensions have, and of four of them each state (does it delimit, has it changed, by which declarations, how
many namespaces are active) and the generation. -/
def scopes (env : Environment) : IO String := do
  let mut said := ""
  let mut all := 0
  for ext in ← scopedEnvExtensionsRef.get do
    let s := (ext.ext.toEnvExtension.getState env).state
    all := all + s.stateStack.length
    let its := s.stateStack.map fun s => (s.delimitsLocal, s.scopeChanged, s.scopeChangedDecls, s.activeScopes.size)
    let gen := gen ext.ext.toEnvExtension env
    if [`Lean.Meta.simpExtension, `Lean.Meta.instanceExtension, `Lean.Parser.parserExtension, `Lean.Meta.unificationHintExtension].contains ext.ext.name then
      said := said ++ s!"\n  {ext.ext.name}: {its} {gen}"
  return s!"{all} states{said}"

namespace Some.Where
scoped notation "⟪" x "⟫" => x + 1
@[scoped simp] theorem two : ⟪1⟫ = 2 := rfl
scoped instance : Inhabited Nat := ⟨7⟩
end Some.Where

abbrev Scoped := ScopedEnvExtension EnvExtensionEntry EnvExtensionEntry EnvExtensionState

/-- `f` for each scoped extension, one after the other, as `pushScope` and its like do in a monad. -/
def all (f : Scoped → Environment → Environment) (env : Environment) : IO Environment :=
  return (← scopedEnvExtensionsRef.get).foldl (fun env ext => f ext env) env

run_cmd
  let mut env ← getEnv
  let steps : List (String × (Scoped → Environment → Environment)) := [
    ("popScope of one state", (·.popScope ·)),
    ("pushScope", (·.pushScope ·)),
    ("activateScoped", (·.activateScoped · `Some.Where)),
    ("the same again", (·.activateScoped · `Some.Where)),
    ("pushScope", (·.pushScope ·)),
    ("setDelimitsLocal 0", (·.setDelimitsLocal · 0)),
    ("setDelimitsLocal 1", (·.setDelimitsLocal · 1)),
    ("a namespace without entries", (·.activateScoped · `Nobody.S)),
    ("setDelimitsLocal 9", (·.setDelimitsLocal · 9)),
    ("popScope", (·.popScope ·)),
    ("popScope", (·.popScope ·)),
    ("popScope of one state", (·.popScope ·))]
  IO.println (← scopes env)
  for (what, f) in steps do
    env ← all f env
    IO.println s!"{what}: {← scopes env}"
