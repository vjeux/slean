-- lsp-edits: module Seen
import Lean
open Lean Elab Command

/-- How often a declaration was linted. -/
initialize runs : IO.Ref (NameMap Nat) ← IO.mkRef {}

/-- The proof that `value` has in `env`. -/
def valueIn (env : Environment) : MessageData := match env.find? `value with
  | some (.thmInfo d) => m!"{d.value}"
  | _ => "none"

/-- Says what `value` is, in the environment after the command and in those of its info trees, and how often it did. -/
initialize addLinter { run := fun stx => do
  let some id := (stx.find? (·.isOfKind ``Parser.Command.declId)).map (·[0]) | return
  runs.modify fun m => m.insert id.getId (m.getD id.getId 0 + 1)
  let mut inTrees : Array MessageData := #[]
  for t in ← getInfoTrees do
    if let .context (.commandCtx c) _ := t then inTrees := inTrees.push (valueIn c.env)
  logInfoAt id m!"{id}, {(← runs.get).getD id.getId 0}: {valueIn (← getEnv)}, {inTrees}" }
-- lsp-edits: first version
import Seen
-- spec 043 FR21: linters that run again without their command see what the edit made, in the environments of the
-- command's info trees too.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by simp [h]

theorem value : ∃ n : Nat, n = n := ⟨5, rfl⟩

theorem later (a b : Nat) : a + b = b + a := by omega

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version, spliced
import Seen
-- spec 043 FR21: linters that run again without their command see what the edit made, in the environments of the
-- command's info trees too.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by simp [h]

theorem value : ∃ n : Nat, n = n := ⟨6, rfl⟩

theorem later (a b : Nat) : a + b = b + a := by omega

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version, spliced
import Seen
-- spec 043 FR21: linters that run again without their command see what the edit made, in the environments of the
-- command's info trees too.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by (simp [h])

theorem value : ∃ n : Nat, n = n := ⟨6, rfl⟩

theorem later (a b : Nat) : a + b = b + a := by omega

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version, spliced
import Seen
-- spec 043 FR21: linters that run again without their command see what the edit made, in the environments of the
-- command's info trees too.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by (simp [h])

theorem value : ∃ n : Nat, n = n := ⟨7, rfl⟩

theorem later (a b : Nat) : a + b = b + a := by omega

theorem last (n : Nat) : n + 0 = n := rfl
-- lsp-edits: next version
import Seen
-- spec 043 FR21: linters that run again without their command see what the edit made, in the environments of the
-- command's info trees too.
-- lsp-edits: after the same edits

theorem first (a : Nat) (h : a = 1) : 1 = a := by simp [h]

theorem value : ∃ n : Nat, n = n := ⟨5, rfl⟩

theorem later (a b : Nat) : a + b = b + a := by omega

theorem last (n : Nat) : n + 0 = n := rfl
