-- lsp-edits: module Again
-- spec 043 FR42: the linters of the commands that are given back run again and write a reference, a command behind these runs again, and one behind that has read the reference: before these linters have
-- written it, as it stands.
import Lean
open Lean Elab Command Meta

/-- All that the file has so far. (It asks for everything, so it runs again each time.) -/
elab "whole_file" : command => do
  let env ← getEnv
  let mut all : Array String := #[]
  let consts := env.constants.map₂.foldl (init := #[]) fun (all : Array (Name × ConstantInfo)) n c => all.push (n, c)
  for (n, c) in consts.qsort (fun a b => a.1.toString < b.1.toString) do
    let value := (c.value? (allowOpaque := true)).map (·.hash) |>.getD 0
    let lines := match declRangeExt.find? (level := .server) env n with
      | some r => s!" {r.range.pos.line}:{r.range.pos.column}-{r.range.endPos.line}:{r.range.endPos.column}, {r.selectionRange.pos.line}"
      | none => ""
    all := all.push s!"{n} {c.type.hash} {value} {env.containsOnBranch n}{lines}"
  for ext in (← persistentEnvExtensionsRef.get) do
    let n := (ext.exportEntriesFn env (ext.getState env)).server.size
    if n > 0 then all := all.push s!"{ext.name}: {n}"
  for d in getMainModuleDoc env do
    all := all.push s!"{d.declarationRange.pos.line}: {d.doc}"
  logInfo ("\n".intercalate all.toList)
/-- (it asks what time it is, so it runs again each time) -/
elab "each_time" : command => discard IO.monoMsNow
initialize seen : IO.Ref (Array Name) ← IO.mkRef #[]
/-- A linter that notes in a reference which theorems there are below one whose proof is a `sorry`, a while after they're made. -/
def notes : Linter where
  name := `notes
  run := fun stx => do
    let some id := stx.find? (·.isOfKind ``Parser.Command.declId) | return
    let some (.thmInfo t) := (← getEnv).find? `edited | return
    if t.value.hasSorry then
      IO.sleep 200
      seen.modify fun all => if all.contains id[0].getId then all else all.push id[0].getId
initialize addLinter notes
/-- (once these are done) -/
elab "shows_seen" : command => do
  IO.sleep 600
  logInfo m!"{(← seen.get).qsort (·.toString < ·.toString)}"
-- lsp-edits: first version
import Again
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by
  rfl
theorem one : 1 = 1 := rfl
each_time
shows_seen
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
each_time
#check edited
shows_seen
theorem four : 4 = 4 := rfl
whole_file
-- lsp-edits: next version
import Again
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by
  sorry
theorem one : 1 = 1 := rfl
each_time
shows_seen
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
each_time
#check edited
shows_seen
theorem four : 4 = 4 := rfl
whole_file
-- lsp-edits: next version
import Again
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by
  rfl
theorem one : 1 = 1 := rfl
each_time
shows_seen
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
each_time
#check edited
shows_seen
theorem four : 4 = 4 := rfl
whole_file
-- lsp-edits: next version
import Again
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by
  decide
theorem one : 1 = 1 := rfl
each_time
shows_seen
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
each_time
#check edited
shows_seen
theorem four : 4 = 4 := rfl
whole_file
-- lsp-edits: next version
import Again
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by
  sorry
theorem one : 1 = 1 := rfl
each_time
shows_seen
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
each_time
#check edited
shows_seen
theorem four : 4 = 4 := rfl
whole_file
-- lsp-edits: next version
import Again
-- lsp-edits: after the same edits
theorem edited : 1 = 1 := by
  rfl
theorem one : 1 = 1 := rfl
each_time
shows_seen
theorem two : 2 = 2 := rfl
theorem three : 3 = 3 := rfl
each_time
#check edited
shows_seen
theorem four : 4 = 4 := rfl
whole_file
