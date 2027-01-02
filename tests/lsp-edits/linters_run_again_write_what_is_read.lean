-- lsp-edits: module Linted
import Lean
open Lean Elab Command

/-- How often each declaration was linted. -/
initialize linted : IO.Ref (NameMap Nat) ← IO.mkRef {}

/-- The declarations looked up so far, as a cache has them. -/
initialize seen : IO.Ref NameSet ← IO.mkRef {}

/-- The name `stx` declares. -/
def declared (stx : Syntax) : Option Syntax := (stx.find? (·.isOfKind ``Parser.Command.declId)).map (·[0])

initialize addLinter { run := fun stx => do
  let some id := declared stx | return
  let n := id.getId
  linted.modify fun m => m.insert n (m.getD n 0 + 1)
  logInfoAt id m!"{n}: linted {(← linted.get).getD n 0} times" }

initialize addLinter { run := fun stx => do
  let some id := declared stx | return
  unless (← seen.get).contains id.getId do
    seen.modify (·.insert id.getId)
    logInfoAt id m!"{id.getId}: looked up" }

/-- A reference that a command makes and leaves in the environment for others. -/
initialize box : EnvExtension (Option (IO.Ref Nat)) ← registerEnvExtension (pure none)

elab "make_box" : command => do
  let r ← IO.mkRef 0
  modifyEnv (box.setState · (some r))

elab "make_box_on_a_task" : command => do
  let r ← IO.ofExcept (← IO.asTask (IO.mkRef 0)).get
  modifyEnv (box.setState · (some r))

elab "count_up" : command => do
  let some r := box.getState (← getEnv) | throwError "no box"
  r.modify (· + 1)
  logInfo m!"count {← r.get}"

/-- The declarations in the order in which they were linted, and `end` where the file's end was. -/
initialize order : IO.Ref (Array Name) ← IO.mkRef #[]

initialize addLinter { run := fun stx => do
  if let some id := declared stx then order.modify (·.push id.getId)
  if stx.isOfKind ``Parser.Command.eoi then order.modify (·.push `end) }

/-- All that was linted, once the declarations `xs` above it are: since the file's end was last, for the references go on from one version to the next in the editor. -/
elab "total " "of " xs:ident+ : command => do
  for _ in [0:20000] do
    let since := (← order.get).toList.reverse.takeWhile (· != `end)
    if xs.all fun x => since.contains x.getId then
      logInfo m!"linted in all {(← linted.get).foldl (fun s _ n => s + n) 0}"
      return
    IO.sleep 1
  throwError "nobody lints them"
-- lsp-edits: first version
import Linted
-- spec 043 FR21: `total`, the last command, reads a reference that only the linters of the theorem above it write. The
-- theorem is given back after an edit above it, and its linters run again: `total` is elaborated again after them.
-- lsp-edits: after the same edits

example (a : Nat) (h : a = 1) : 1 = a := by simp [h]

theorem later (a b : Nat) : a + b = b + a := by omega

theorem more (n : Nat) : n + 0 = n := rfl

total of later more
-- lsp-edits: next version, spliced
import Linted
-- spec 043 FR21: `total`, the last command, reads a reference that only the linters of the theorem above it write. The
-- theorem is given back after an edit above it, and its linters run again: `total` is elaborated again after them.
-- lsp-edits: after the same edits

example (a : Nat) (h : a = 1) : 1 = a := by (simp [h])

theorem later (a b : Nat) : a + b = b + a := by omega

theorem more (n : Nat) : n + 0 = n := rfl

total of later more
-- lsp-edits: next version, spliced
import Linted
-- spec 043 FR21: `total`, the last command, reads a reference that only the linters of the theorem above it write. The
-- theorem is given back after an edit above it, and its linters run again: `total` is elaborated again after them.
-- lsp-edits: after the same edits

example (a : Nat) (h : a = 1) : 1 = a := by
  simp [h]

theorem later (a b : Nat) : a + b = b + a := by omega

theorem more (n : Nat) : n + 0 = n := rfl

total of later more
-- lsp-edits: next version, spliced
import Linted
-- spec 043 FR21: `total`, the last command, reads a reference that only the linters of the theorem above it write. The
-- theorem is given back after an edit above it, and its linters run again: `total` is elaborated again after them.
-- lsp-edits: after the same edits

example (a : Nat) (h : a = 1) : 1 = a := by simp [h]

theorem later (a b : Nat) : a + b = b + a := by omega

theorem more (n : Nat) : n + 0 = n := rfl

total of later more
