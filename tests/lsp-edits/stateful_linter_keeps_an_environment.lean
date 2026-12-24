-- lsp-edits: module LinterKeeps
import Lean
open Lean Elab Command

/-- How many constants the proof of `n` names in `env`. -/
def names (env : Environment) (n : Name) : Nat :=
  match env.find? n with
  | some (.thmInfo i) => i.value.foldConsts 0 fun _ n => n + 1
  | _ => 1000

/-- Keeps the environment of a `#check` for the linters of the commands after it. -/
initialize keeps : StatefulLinter (Option Environment) Unit ←
  registerStatefulLinter (σ := Option Environment) (τ := Unit) none (post := fun stx before _ _ _ => do
    if stx.isOfKind ``Parser.Command.check then return some (← getEnv)
    if let some env := before then
      if stx.isOfKind ``Lean.runCmd then logInfo m!"the environment before has {names env `above}"
    return before)
-- lsp-edits: first version
import LinterKeeps
-- spec 043 FR28: a stateful linter keeps the environment of one command for the next.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := ⟨hp, hq⟩
#check Nat
run_cmd logInfo m!"{(← getFileMap).source.length / 100000}"
theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import LinterKeeps
-- spec 043 FR28: a stateful linter keeps the environment of one command for the next.
-- lsp-edits: after the same edits
open Lean Elab Command
theorem above (p q : Prop) (hp : p) (hq : q) : p ∧ q := id (Iff.mpr Iff.rfl (And.intro hp hq))
#check Nat
run_cmd logInfo m!"{(← getFileMap).source.length / 100000}"
theorem last (n : Nat) : n + 0 = n := rfl
