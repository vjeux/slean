import Lean
-- spec 043 FR5: a message that looks something up when it is printed, after its command ended: a
-- theorem's proof, its statement. Its command is elaborated again after an
-- edit of what the message looks up, though the command itself read none of it.
open Lean Elab Command

axiom cheat (p : Prop) : p

/-- The value of the constant `n`, looked up when the message is printed. -/
def valueOf (n : Name) : MessageData :=
  .lazy fun ctx => return match (ctx.env.find? n).bind (·.value? (allowOpaque := true)) with
    | some v => m!"{n} := {v}"
    | none => m!"{n} has no value"

theorem t (p : Prop) (hp : p) : p ∧ p := ⟨hp, hp⟩

run_cmd logInfo (valueOf `t)

run_cmd logInfo (.signature `t)

run_cmd logInfo "nothing"
-- lsp-edits: next version
import Lean
-- spec 043 FR5: a message that looks something up when it is printed, after its command ended: a
-- theorem's proof, its statement. Its command is elaborated again after an
-- edit of what the message looks up, though the command itself read none of it.
open Lean Elab Command

axiom cheat (p : Prop) : p

/-- The value of the constant `n`, looked up when the message is printed. -/
def valueOf (n : Name) : MessageData :=
  .lazy fun ctx => return match (ctx.env.find? n).bind (·.value? (allowOpaque := true)) with
    | some v => m!"{n} := {v}"
    | none => m!"{n} has no value"

theorem t (p : Prop) (hp : p) : p ∧ p := cheat _

run_cmd logInfo (valueOf `t)

run_cmd logInfo (.signature `t)

run_cmd logInfo "nothing"
-- lsp-edits: next version
import Lean
-- spec 043 FR5: a message that looks something up when it is printed, after its command ended: a
-- theorem's proof, its statement. Its command is elaborated again after an
-- edit of what the message looks up, though the command itself read none of it.
open Lean Elab Command

axiom cheat (p : Prop) : p

/-- The value of the constant `n`, looked up when the message is printed. -/
def valueOf (n : Name) : MessageData :=
  .lazy fun ctx => return match (ctx.env.find? n).bind (·.value? (allowOpaque := true)) with
    | some v => m!"{n} := {v}"
    | none => m!"{n} has no value"

theorem t (p : Prop) (hp : p) : p ∨ p := cheat _

run_cmd logInfo (valueOf `t)

run_cmd logInfo (.signature `t)

run_cmd logInfo "nothing"
