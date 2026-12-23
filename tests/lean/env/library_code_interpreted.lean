import Lean
/-!
`interpreter.prefer_native := false` asks for Lean's own compiled code in place of what the process has
natively. slean keeps objects of its own where that code reads others (an extension's state, computed when it
is first read), so a function of Lean's library that slean has runs natively all the same: every line below
is stock Lean's, whoever runs the code (spec 015 FR84).
-/
set_option interpreter.prefer_native false
open Lean Meta Elab Command

/-! Recursion by a measure: `simp` runs simprocs that are closures of the interpreter's. -/
def down : Nat → Nat
  | 0 => 0
  | n + 1 => down n
termination_by n => n
def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)
#eval ack 2 3
example (a b : Nat) (h : a = b) : (if a = b then 1 else 2) = 1 := by simp [h]
example (xs : List Nat) (h : 0 < xs.length) : xs ≠ [] := by intro e; simp [e] at h
example (f : Nat → Nat) (a b : Nat) (h : a = b) : f a = f b := by grind
example (x y : Nat) (h : x < y) : ¬ y ≤ x := by omega

/-! Every public way into the array of the extensions' states, through a closure so that none is inlined
away. -/
@[noinline] def held (x : α) : α := x
def say (s : String) : CommandElabM Unit := IO.println s
def ask : CommandElabM Unit := do
  let env ← getEnv
  let ce := held classExtension
  let ext := ce.toEnvExtension
  let one : ModuleIdx := (env.getModuleIdxFor? ``Nat).get!
  let modules := env.header.moduleNames.size
  say s!"getState: {(ext.getState env).importedEntries.size == modules}"
  for m in [EnvExtension.AsyncMode.sync, .mainOnly, .local] do
    say s!"getState in another mode: {(ext.getState (asyncMode := m) env).importedEntries.size == modules}"
  say s!"a persistent extension's: {((ce.getState env).outParamMap.find? ``Membership).isSome}"
  say s!"getModuleEntries: {(PersistentEnvExtension.getModuleEntries ce env one).size}"
  let env2 := ext.modifyState (log := .unlogged) env fun s => { s with importedEntries := s.importedEntries.push #[] }
  say s!"modifyState: {(ext.getState env2).importedEntries.size - modules}"
  let env3 := ext.setState (log := .unlogged) env2 (ext.getState env)
  say s!"setState: {(ext.getState env3).importedEntries.size - modules}"
  say s!"a scoped extension's: {((held instanceExtension).getState env).instanceNames.isEmpty}"
  say s!"simp's: {((held simpExtension).getState env).toUnfold.isEmpty}"
  say s!"an attribute's: {(getReducibilityStatusCore env ``Nat.add) == .reducible}"
  say s!"protected: {(held protectedExt).isTagged env ``Nat.add}"
  let env4 ← env.replayConsts env env2 (skipExisting := true)
  say s!"replayConsts: {(ext.getState env4).importedEntries.size - modules}"
#eval ask

/-! The same on threads of their own, each the first to ask for some state. -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let tasks := (List.range 16).map fun i => Task.spawn fun _ =>
    let ext := (held classExtension).toEnvExtension
    (i, (ext.getState env).importedEntries.size == env.header.moduleNames.size,
      ((held simpExtension).getState env).toUnfold.isEmpty, isClass env ``Membership)
  for t in tasks do IO.println s!"{t.get}"
