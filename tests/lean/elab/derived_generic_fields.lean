import Lean
/-!
spec 002 FR17: lean-derive derives over a generic type's application (`TaggedText SubexprInfo`:
the generic impl with its parameter bounded by the class) and reaches a `Lean.Lsp.RpcRef` field's
JSON through its wrapper (the test runner's `{"__rpcref": p}`).
-/
open Lean
open Lean.Server.Test.Runner (Client.SubexprInfo Client.Hyp Client.InfoPopup)

def si : Client.SubexprInfo := { info := ⟨5⟩, subexprPos := "/0", diffStatus? := none }
#eval toJson si
#eval (fromJson? (toJson { si with diffStatus? := some "wasChanged" }) : Except String Client.SubexprInfo).map toJson
#eval (fromJson? (Json.mkObj [("info", Json.mkObj [("p", 1)]), ("subexprPos", "/1")]) : Except String Client.SubexprInfo).map toJson
def tt : Widget.TaggedText Client.SubexprInfo := .append #[.text "a ", .tag si (.text "b")]
#eval toJson tt
#eval (fromJson? (toJson tt) : Except String (Widget.TaggedText Client.SubexprInfo)).map toJson
def h : Client.Hyp := { type := tt, names := #["x", "y"], fvarIds := #[⟨`f⟩], val? := some (.text "v"), isInserted? := some true, isRemoved? := none }
#eval toJson h
#eval (fromJson? (toJson h) : Except String Client.Hyp).map toJson
#eval toJson ({ type := some tt, exprExplicit := none, doc := some "d" } : Client.InfoPopup)
-- `DiagnosticWith String` (`Diagnostic`): `DiagnosticCode`'s and `LeanDiagnosticTag`'s hand-written JSON.
def d : Lsp.Diagnostic := { range := ⟨⟨1, 2⟩, ⟨3, 4⟩⟩, message := "m", code? := some (.int 5), leanTags? := some #[.unsolvedGoals, .goalsAccomplished], severity? := some .warning }
#eval toJson d
#eval (fromJson? (toJson { d with code? := some (.string "E1") }) : Except String Lsp.Diagnostic).map toJson
#eval (fromJson? ((toJson d).setObjVal! "code" (Json.num ⟨15, 1⟩)) : Except String Lsp.Diagnostic).map toJson
#eval (fromJson? ((toJson d).setObjVal! "leanTags" (Json.arr #[3])) : Except String Lsp.Diagnostic).map toJson
#eval toJson ({ uri := "file:///a.lean", version? := some 2, diagnostics := #[d] } : Lsp.PublishDiagnosticsParams)
-- A structure over a generic parent (`SerialMessage extends BaseMessage String`): the JSON flattens
-- the parent's fields (Lake replays `lean --json` messages through it).
def sm : SerialMessage := { fileName := "f.lean", pos := ⟨1, 0⟩, endPos := some ⟨1, 5⟩, keepFullRange := true, severity := .error, caption := "", data := "unexpected", kind := .anonymous }
#eval toJson sm
#eval (fromJson? (toJson { sm with kind := `foo.bar, severity := .information, endPos := none }) : Except String SerialMessage).map toJson
-- One-field structures over a scalar as fields (their JSON through generated wrappers), options of them included.
#eval toJson ({ textDocument := ⟨"file:///a.lean"⟩, position := ⟨1, 2⟩, context := ⟨true⟩ } : Lsp.ReferenceParams)
#eval (fromJson? (Json.mkObj [("textDocument", Json.mkObj [("uri", "u")]), ("position", Json.mkObj [("line", 0), ("character", 1)]), ("context", Json.mkObj [("includeDeclaration", false)])]) : Except String Lsp.ReferenceParams).map toJson
#eval (fromJson? (Json.mkObj [("textDocument", Json.mkObj [("uri", "u")]), ("position", Json.mkObj [("line", 0), ("character", 1)]), ("context", Json.mkObj [("includeDeclaration", 1)])]) : Except String Lsp.ReferenceParams).map toJson
#eval toJson ({ showDocument? := some ⟨true⟩ } : Lsp.WindowClientCapabilities)
#eval (fromJson? (Json.mkObj [("showDocument", Json.mkObj [("support", false)])]) : Except String Lsp.WindowClientCapabilities).map toJson
#eval (fromJson? (Json.mkObj []) : Except String Lsp.WindowClientCapabilities).map toJson
#eval toJson ({ openClose := true, change := .incremental, willSave := false, willSaveWaitUntil := false, save? := some ⟨false⟩ } : Lsp.TextDocumentSyncOptions)
#eval toJson ({ colorProvider? := some {} } : Lsp.ServerCapabilities)
-- A `Lean.Lsp.RpcRef` as a generic type's argument (`StrictOrLazy … RpcRef`): read as its object type.
open Lean.Server.Test.Runner (Client.MsgEmbed Client.StrictOrLazy) in
def me : Client.MsgEmbed := .trace 0 `cls (.text "m") false (.lazy ⟨7⟩)
#eval toJson me
#eval (fromJson? (toJson me) : Except String Lean.Server.Test.Runner.Client.MsgEmbed).map toJson
#eval toJson (Lean.Server.Test.Runner.Client.MsgEmbed.trace 1 `c (.text "x") true (.strict #[.text "y"]))
