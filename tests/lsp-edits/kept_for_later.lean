-- lsp-edits: module KeptForLater
import Lean
open Lean Elab Command

def keep (ext : EnvExtension (Option α)) (new : CommandElabM α) : CommandElabM Unit := do
  let it ← new
  modifyEnv (ext.setState · (some it))

def of (ext : EnvExtension (Option α)) : CommandElabM α := do
  let some it := ext.getState (← getEnv) | throwError "nobody kept one"
  return it

/-- How many constants the proof of `n` names in `env`. -/
def names (env : Environment) (n : Name) : Nat :=
  match env.find? n with
  | some (.thmInfo i) => i.value.foldConsts 0 fun _ n => n + 1
  | _ => 1000

/-- What a command leaves for others below it, and what goes on after it. -/
initialize env : EnvExtension (Option Environment) ← registerEnvExtension (pure none)
initialize function : EnvExtension (Option (Unit → Nat)) ← registerEnvExtension (pure none)
initialize thunk : EnvExtension (Option (Thunk Nat)) ← registerEnvExtension (pure none)
initialize cell : EnvExtension (Option (IO.Ref (Option Environment))) ← registerEnvExtension (pure none)
initialize entries : SimplePersistentEnvExtension (Unit → Nat) (List (Unit → Nat)) ←
  registerSimplePersistentEnvExtension { addEntryFn := fun l f => f :: l, addImportedFn := fun _ => [] }
initialize ofNames : MapDeclarationExtension (Unit → Nat) ← mkMapDeclarationExtension
initialize constant : EnvExtension (Option AsyncConstantInfo) ← registerEnvExtension (pure none)
initialize token : EnvExtension (Option IO.CancelToken) ← registerEnvExtension (pure none)
initialize context : EnvExtension (Option Core.Context) ← registerEnvExtension (pure none)
initialize work : EnvExtension (Option (BaseIO Unit × Task (CoreM Nat))) ← registerEnvExtension (pure none)

elab "keep_env" : command => keep env getEnv
elab "ask_env " n:ident : command => do logInfo m!"{names (← of env) n.getId}"
elab "keep_function " n:ident : command => do
  let env ← getEnv
  keep function (return fun _ => names env n.getId)
elab "ask_function" : command => do logInfo m!"{(← of function) ()}"
elab "keep_thunk " n:ident : command => do
  let env ← getEnv
  keep thunk (return .mk fun _ => names env n.getId)
elab "ask_thunk" : command => do logInfo m!"{(← of thunk).get}"
partial def loop (n : Nat) : Nat := loop (n + 1)
elab "keep_endless_thunk" : command => keep thunk (return .mk fun _ => loop 0)
/-- One that a task is running for as long as the file is open. -/
elab "keep_running_thunk" (num)? : command => do
  let n := (← getFileMap).source.length
  let t : Thunk Nat := .mk fun _ => dbgSleep 4000000000 fun _ => n
  keep thunk (return t)
  let task := Task.spawn (prio := .dedicated) fun _ => t.get
  IO.sleep 20
  if ← IO.hasFinished task then throwError "it has ended"
/-- The environment comes into the cell once that is kept. -/
elab "keep_cell" : command => do
  let r ← IO.mkRef none
  keep cell (return r)
  r.set (some (← getEnv))
elab "ask_cell " n:ident : command => do logInfo m!"{(← (← of cell).get).map (names · n.getId)}"
elab "keep_entry " n:ident : command => do
  let env ← getEnv
  modifyEnv (entries.addEntry · fun _ => names env n.getId)
elab "ask_entry" : command => do logInfo m!"{(entries.getState (← getEnv)).map (· ())}"
elab "keep_for_name " n:ident : command => do
  let env ← getEnv
  modifyEnv (ofNames.insert · n.getId fun _ => names env n.getId)
elab "ask_name " n:ident : command => do logInfo m!"{(ofNames.find? (← getEnv) n.getId).map (· ())}"
elab "keep_constant " n:ident : command => keep constant do
  let some c := (← getEnv).findAsync? n.getId | throwError "none"
  return c
elab "ask_constant" : command => do
  let some proof := (← of constant).toConstantInfo.value? (allowOpaque := true) | throwError "no proof"
  let named : Nat := proof.foldConsts 0 fun _ n => n + 1
  logInfo m!"{named}"
/-- By which the server ends the command's own work. -/
elab "keep_token" : command => keep token do
  let some tk := (← read).cancelTk? | throwError "no token"
  return tk
elab "ask_token" : command => do logInfo m!"{(← getFileMap).source.length / 100000}, set: {← (← of token).isSet}"
elab "keep_context" : command => keep context (liftCoreM (readThe Core.Context))
elab "say_under_it" : command => do
  let ctx ← of context
  liftCoreM <| withReader (fun _ => ctx) do
    Core.checkSystem "test"
    logInfo m!"{(← getFileMap).source.length / 100000}, said"
def untilEnded : CoreM Nat := do
  for i in [0:300] do
    if let some tk := (← read).cancelTk? then
      if ← tk.isSet then return i
    IO.sleep 10
  return 1000
elab "keep_work" : command => keep work (liftCoreM untilEnded.asTask)
elab "ask_work" : command => do logInfo m!"ended: {← IO.hasFinished (← of work).2}"
elab "end_work" : command => do (← of work).1; discard <| IO.wait (← of work).2
-- lsp-edits: first version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk 1
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨id hp, hq⟩
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk 1
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import KeptForLater
-- spec 043 FR28: what a command keeps for one below it that knows the file as it was, or goes on after the command: each
-- right below an edit of its own, the last first; then one is in a command that keeps something itself, and two in a
-- theorem that was edited before. Stock Lean makes a new one after every edit.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem inFunction (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_function inFunction
ask_function
theorem inEnv (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_env
ask_env inEnv
theorem inThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_thunk inThunk
ask_thunk
theorem inCell (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_cell
ask_cell inCell
theorem inEntry (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_entry inEntry
ask_entry
theorem ofName (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_for_name ofName
ask_name ofName
theorem inConstant (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
keep_constant inConstant
ask_constant
theorem aboveToken (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_token
ask_token
theorem aboveContext (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_context
say_under_it
theorem aboveWork (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_work
ask_work
end_work
theorem aboveThunk (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_endless_thunk
theorem aboveRunning (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
keep_running_thunk 1
theorem last (n : Nat) : n + 0 = n := rfl
