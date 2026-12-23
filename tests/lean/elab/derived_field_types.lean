import Lean
import Lake
import Lake.Load.Lean.Elab
import Lake.Load.Manifest
open Lean
/-! spec 002 FR17: derived instances over a field whose type is a definition with an instance of its own
(`SubExpr.Pos`, a `Nat` that JSON has as text): Lean's deriving handlers take that one, not the one of the
type it unfolds to. Every such field of the types of Lean, Std and Lake is here, but for `Inhabited`'s empty
maps and sets. And of an inductive of one constructor, which is no structure to them. -/
def js [ToJson α] [FromJson α] (j : Json) : String := match fromJson? (α := α) j with | .ok a => s!"ok {(toJson a).compress}" | .error e => s!"error {e}"
-- SubExpr.GoalLocation, GoalsLocation
#eval (toJson (SubExpr.GoalLocation.target (.ofArray #[1, 0, 1]))).compress
#eval (toJson (SubExpr.GoalLocation.hypType ⟨`h⟩ (.ofArray #[1]))).compress
#eval (toJson (SubExpr.GoalLocation.hypValue ⟨`h⟩ (.ofArray #[0, 1]))).compress
#eval (toJson (SubExpr.GoalLocation.hyp ⟨`h⟩)).compress
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"target": "/1/2"}})
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"target": "/"}})
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"target": "x"}})
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"target": "/7"}})
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"hypType": ["h", "/1"]}})
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"hypValue": ["h", "/0/1"]}})
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"hyp": "h"}})
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"target": 5}})
#eval js (α := SubExpr.GoalsLocation) (json% {"mvarId": "m", "loc": {"hypType": ["h", 5]}})
-- ModuleSetup.importArts, LeanOptions
def setup : Json := json% {"name": "A.b", "package": "p", "isModule": true, "imports": [{"module": "X", "importAll": true, "isExported": false, "isMeta": true}], "importArts": {"X.y": ["a.olean", "b.ir"], "B": []}, "dynlibs": ["d.so"], "plugins": [{"path": "p.so", "initFn": "f"}, {"path": "q.so"}], "options": {"a.b": true, "c": 3, "d": "s"}}
#eval js (α := ModuleSetup) setup
#eval match fromJson? (α := ModuleSetup) setup with | .ok s => reprStr s | .error e => e
#eval js (α := ModuleSetup) (json% {"name": "A", "isModule": false, "importArts": {"X": 5}, "dynlibs": [], "plugins": [], "options": {}})
#eval reprStr (({} : LeanOptions).values)
-- the language server's protocol
#eval js (α := Lsp.TextDocumentEdit) (json% {"textDocument": {"uri": "file:///a", "version": 1}, "edits": [{"range": {"start": {"line": 1, "character": 2}, "end": {"line": 1, "character": 3}}, "newText": "x"}]})
#eval js (α := Lsp.TextDocumentEdit) (json% {"textDocument": {"uri": "file:///a"}, "edits": 3})
#eval js (α := Lsp.TextDocumentRegistrationOptions) (json% {"documentSelector": [{"language": "lean", "scheme": "file"}, {"pattern": "*.lean"}]})
#eval js (α := Lsp.TextDocumentRegistrationOptions) (json% {"documentSelector": 1})
#eval js (α := Lsp.TextDocumentRegistrationOptions) (json% {})
#eval match fromJson? (α := Lsp.TextDocumentChangeRegistrationOptions) (json% {"documentSelector": [{"language": "lean"}], "syncKind": 2}) with | .ok o => (toJson o.documentSelector?).compress | .error e => e
#eval js (α := Lsp.WorkspaceEdit) (json% {"changes": {"file:///a": [{"range": {"start": {"line": 1, "character": 2}, "end": {"line": 1, "character": 3}}, "newText": "x"}]}})
#eval js (α := Lsp.WorkspaceEdit) (json% {"documentChanges": [{"kind": "create", "uri": "file:///b"}], "changeAnnotations": {"k": {"label": "l"}}})
#eval js (α := Lsp.LeanIleanInfoParams) (json% {"version": 1, "references": [[0, "M", "foo"], {"definition": [1, 2, 3, 4], "usages": [[1, 2, 3, 4], [5, 6, 7, 8, "f"]]}], "decls": {"foo": [1, 2, 3, 4, 5, 6, 7, 8]}})
#eval js (α := Lsp.LeanIleanInfoParams) (json% {"version": 1, "references": [[2, "M", "x"], {"definition": null, "usages": []}], "decls": {}})
#eval js (α := Server.Ilean) (json% {"version": 6, "module": "M", "directImports": [], "references": [], "decls": {"foo": [1, 2, 3, 4, 5, 6, 7, 8]}})
-- a widget's `props`, through its `RpcEncodable`
#eval show String from
  let encoded (w : Widget.WidgetInstance) : Json := ((Server.rpcEncode w).run {}).1
  let j := encoded { id := `w, javascriptHash := 5, props := return json% {"a": [1, "b"]} }
  match ((Server.rpcDecode j : ExceptT String (ReaderT Server.RpcObjectStore Id) Widget.WidgetInstance).run).run {} with
  | .ok w => s!"{j.compress} {(encoded w).compress}"
  | .error e => s!"{j.compress} {e}"
-- Std's times
open Std.Time in
def rs : List String := [
  -- (these three have a later instance too, which shows them as they are written)
  ([3000000005, -3000000005, -5] : List Nanosecond.Offset).map (@reprStr _ instReprDuration <| Duration.ofNanoseconds ·) |> toString,
  @reprStr _ instReprPlainDate (.ofYearMonthDayClip 2024 2 30), @reprStr _ instReprPlainDate (.ofYearMonthDayClip (-5) 12 31),
  @reprStr _ instReprPlainTime (.ofHourMinuteSecondsNano 23 59 58 123456789),
  reprStr (TimeZone.Offset.ofSeconds 3600), reprStr (TimeZone.Offset.ofSeconds (-90)),
  reprStr (TimeZone.TransitionSpec.mwd 3 2 7), reprStr (TimeZone.TransitionSpec.julian ⟨60, by decide⟩), reprStr (TimeZone.TransitionSpec.julian0 ⟨0, by decide⟩),
  reprStr ({ time := 5, spec := .mwd 11 1 1 } : TimeZone.TransitionRule),
  reprStr ({ time := -5, localTimeType := { gmtOffset := .ofSeconds 3600, isDst := true, abbreviation := "A", wall := .standard, utLocal := .ut, identifier := "B" } } : TimeZone.Transition)]
#eval rs
#eval reprStr (default : Std.IO.Process.ResourceUsageStats)
#eval reprStr (default : Std.Async.System.CPUTimes)
#eval reprStr ({ userTime := 5, niceTime := -3, systemTime := 0, idleTime := 7, interruptTime := 1 } : Std.Async.System.CPUTimes)
#eval ([({ userTime := 5, niceTime := 3, systemTime := 0, idleTime := 7, interruptTime := 1 } : Std.Async.System.CPUTimes)] : List _).map fun a => (decide (a = a), decide (a = { a with idleTime := 8 }), decide (a = { a with userTime := -5 }))
#eval [Std.Time.TimeZone.Offset.ofSeconds 1, .ofSeconds 2].map fun a => (decide (a = .ofSeconds 1), decide (a = .ofSeconds 2))
-- defaults
#eval (toJson (default : SubExpr).pos).compress
#eval (toJson (default : ModuleSetup)).compress
#eval match (default : Meta.Tactic.TryThis.Suggestion).style? with | none => "none" | some j => (show Json from j).compress
#eval reprStr (default : Std.Http.RequestTarget)
#eval reprStr (default : Std.Http.URI)
-- Lake's
open Lean Elab Term in
/-- The private constant `n` of module `m`. -/
elab "private% " m:ident n:ident : term => return mkConst (mkPrivateNameCore m.getId n.getId)
def lakes [ToJson α] [FromJson α] (_ : ToJson α) (_ : FromJson α) (j : Json) : String := js (α := α) j
#eval lakes (private% Lake.Load.Lean.Elab Lake.instToJsonConfigTrace) (private% Lake.Load.Lean.Elab Lake.instFromJsonConfigTrace)
  (json% {"idx": 1, "name": "n", "platform": "p", "leanHash": "h", "configHash": "00000000000000ff", "options": {"a.b": "c", "d": "e"}})
#eval lakes (private% Lake.Load.Manifest Lake.instToJsonPackageEntryV6) (private% Lake.Load.Manifest Lake.instFromJsonPackageEntryV6)
  (json% {"path": {"name": "n", "opts": {"a.b": "c"}, "inherited": true, "dir": "d"}})
#eval reprStr (Lake.BuildTrace.nil "c")
#eval reprStr (default : Lake.Artifact)
#eval reprStr ({ (default : Lake.Artifact) with mtime := ⟨5, 6⟩ } : Lake.Artifact)
-- an inductive of one constructor
open Meta.Tactic.BVDecide.Normalize in
#eval [reprStr (Op.mul (.bvar 3)), reprStr (some (Op.mul (.bvar 3))), reprStr (some Lsp.CompletionItemTag.deprecated)]
