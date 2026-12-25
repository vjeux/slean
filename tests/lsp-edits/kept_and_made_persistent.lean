-- lsp-edits: module Marked
-- spec 043 FR28: a program can make an object persistent, as what's imported is. A command that keeps such a function, with
-- an environment in it, is elaborated again below an edit like one that keeps it otherwise.
import Lean
open Lean Elab Command

initialize keptFn : EnvExtension (Option (Unit → Nat)) ← registerEnvExtension (pure none)
/-- How many constants the proof of `above` has, as this command sees it. -/
unsafe def markedFn : CommandElabM (Unit → Nat) := do
  let env ← getEnv
  let size : Unit → Nat := fun _ => match (env.find? `above).bind (·.value? (allowOpaque := true)) with
    | some proof => proof.getUsedConstants.size
    | none => 0
  Runtime.markPersistent size
@[implemented_by markedFn] opaque theFn : CommandElabM (Unit → Nat)
elab "keeps_a_marked_function" : command => do
  let f ← theFn
  modifyEnv (keptFn.setState · (some f))
elab "asks_it" : command => do
  let some f := keptFn.getState (← getEnv) | throwError "none"
  logInfo m!"{f ()}"
-- lsp-edits: first version
import Marked

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem below : 1 + 1 = 2 := rfl
keeps_a_marked_function
asks_it
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Marked

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := And.intro hp (id hq)

theorem below : 1 + 1 = 2 := rfl
keeps_a_marked_function
asks_it
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Marked

theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩

theorem below : 1 + 1 = 2 := rfl
keeps_a_marked_function
asks_it
theorem last (n : Nat) : n + 0 = n := rfl
