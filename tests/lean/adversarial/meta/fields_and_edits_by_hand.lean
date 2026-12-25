module
public meta import Lean
import all Lean.Elab.StructInst
import all Lean.Environment
import all Lean.Server.Test.Runner
/-!
spec 002 FR36: a field's name in several parts, a constant under whose key something else has been realized, and an edit of the server's test runner by a
method that it doesn't have.
-/
open Lean Meta Elab
meta section
def say (what : String) (x : MetaM String) : MetaM Unit := do
  let r ← try withoutModifyingEnv x catch e => pure s!"error: {repr (← e.toMessageData.toString)}"
  IO.println s!"{what}: {r}"
/-! A field's name in several parts, which `structure` instance notation splits before -/
structure A where
  x : Nat
structure B extends A where
  y : Nat
  a : A
open Term.StructInst in
run_meta do
  let show' (v : FieldView) : String := s!"{v.lhs.map fun | .fieldName i => s!"field {i}" | .parentFieldName r s n => s!"parent {r} {s} {n}" | .fieldIndex r i => s!"index {r} {i}" | .modifyOp r i => s!"modify {r} {i}"}"
  let id (n : Name) := Syntax.ident .none n.toString.toRawSubstring n []
  let heads : List (String × FieldLHS) := [("x", .fieldName (id `x)), ("a.x", .fieldName (id `a.x)), ("toA", .fieldName (id `toA)), ("toA.x", .fieldName (id `toA.x)), ("no name", .fieldName (id .anonymous)), ("a number", .fieldName (id (.num .anonymous 1))), ("no.such", .fieldName (id `no.such)), ("nothing", .fieldName .missing),
    ("0", .fieldIndex .missing 0), ("1", .fieldIndex .missing 1), ("4", .fieldIndex .missing 4), ("2^64", .fieldIndex .missing (2^64)), ("2^64+1", .fieldIndex .missing (2^64 + 1)), ("[i]", .modifyOp .missing (id `i)), ("parent", .parentFieldName .missing ``A `toA)]
  for (s, h) in heads do for (t, r) in ("", none) :: heads.map fun (s, h) => (s, some h) do for n in [``B, ``A, ``Nat, `no.such] do
    for o in [false, true] do say s!"normalizeField {n} {s}, {t} {o}" (return show' (← normalizeField n { ref := .missing, val := ⟨.missing⟩, lhs := h :: r.toList } o))
/-! Something else has been realized under the key of a constant -/
@[expose] public def forIt : Nat := 1
run_meta do
  enableRealizationsForConst ``forIt
  let env ← getEnv
  let try' (x : IO String) : MetaM Unit := do
    let r ← try x catch e => pure s!"error: {← e.toMessageData.toString}"
    IO.println r
  let other : Lean.Environment.RealizeConstKey := { constName := `made }
  try' do let r ← env.realizeValue ``forIt other fun _ _ => return .mk (α := Lean.Environment.RealizeConstKey) other; return s!"{r.typeName}"
  try' do let (_, _, r) ← env.realizeConst ``forIt `made fun e _ => return (e, .mk (α := Lean.Environment.RealizeConstKey) other); return s!"{r.typeName}"
  try' do let (_, _, r) ← env.realizeConst ``forIt `made2 fun e _ => return (e, .mk (α := Lean.Environment.RealizeConstKey) other); return s!"{r.typeName}"
  try' do let (_, _, r) ← env.realizeConst ``forIt `made2 fun e _ => return (e, .mk (α := Lean.Environment.RealizeConstKey) other); return s!"{r.typeName}"
/-! The test runner's edits by a method that it doesn't have -/
open Lean.Server.Test.Runner in
run_meta do
  let child : IO.Process.Child Lsp.Ipc.ipcStdioConfig ← IO.Process.spawn { Lsp.Ipc.ipcStdioConfig with cmd := "true" }
  discard <| child.wait
  for (m, p) in [("delete", "\"ab\""), ("delete", "ab"), ("insert", "\"ab\""), ("insert", "1"), ("change", "\"a\" \"b\""), ("change", "\"a\""), ("change", "\"a\" b"), ("other", "\"ab\""), ("", ""), ("other", "x")] do for synced in [true, false] do
    let s : RunnerState := { uri := "file:///x", synced, rpcSessionId := none, lineNo := 1, lastActualLineNo := 1, pos := ⟨0, 0⟩, method := m, params := p, versionNo := 2, requestNo := 3 }
    let r ← try let act : IO (Unit × RunnerState) := (processEdit s) child; let (_, s) ← act; pure s!"{s.versionNo} {s.synced}" catch e => pure s!"error: {← e.toMessageData.toString}"
    IO.println s!"{m} {p} {synced}: {r}"
end
