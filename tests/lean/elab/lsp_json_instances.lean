import Lean.Server.References
import Lean.Data.Lsp
open Lean Lsp JsonRpc

/-!
spec 001 FR3 (same files) and FR1 (same messages): the hand-written JSON instances of Lean's
LSP and JSON-RPC types (ported to Rust, together with the instance constants built from them)
encode and decode as the reference does. The ilean instances (`ModuleRefs`, `RefInfo`, `Decls`,
`DeclInfo`, `ImportInfo`) write the .ilean files, so an ilean is decoded and encoded again; the
other instances print the JSON of sample values and the results or errors of decoding malformed
JSON.
-/

def showDec {α} [FromJson α] [ToJson α] (s : String) : String :=
  match Json.parse s with
  | .error e => s!"parse error: {e}"
  | .ok j =>
    match (fromJson? j : Except String α) with
    | .ok v => s!"ok {(toJson v).compress}"
    | .error e => s!"error {e}"

def showNote {α} [FromJson α] [ToJson α] (s : String) : String :=
  match Json.parse s with
  | .error e => s!"parse error: {e}"
  | .ok j =>
    match (fromJson? j : Except String (Notification α)) with
    | .ok n => s!"ok {n.method} {(toJson n.param).compress}"
    | .error e => s!"error {e}"

def ilean : String :=
  "{\"version\":6,\"module\":\"Foo.Bar\",\"directImports\":[[\"Init\",false,false,false],[\"Lean.Elab\",true,false,true]]," ++
  "\"references\":[[0,\"Foo.Bar\",\"f\"],{\"definition\":[1,4,1,5,\"\"],\"usages\":[[3,2,3,3,\"g\"],[7,0,7,1]]}," ++
  "[1,\"Foo.Bar\",\"_uniq.12\"],{\"definition\":null,\"usages\":[[9,9,9,10,\"h\"]]}," ++
  "[0,\"Foo.Bar\",\"a\"],{\"definition\":[2,0,2,1],\"usages\":[]}]," ++
  "\"decls\":{\"f\":[0,0,1,10,0,4,0,5],\"a\":[2,0,2,8,2,0,2,1]}}"

#eval IO.println (showDec (α := Server.Ilean) ilean)
#eval IO.println (showDec (α := DeclInfo) "[1, 2]")
#eval IO.println (showDec (α := DeclInfo) "{}")
#eval IO.println (showDec (α := Lsp.RefInfo) "{\"definition\": [1,2,3], \"usages\": []}")
#eval IO.println (showDec (α := Lsp.RefInfo) "{\"usages\": 3}")
#eval IO.println (showDec (α := Lsp.RefInfo) "{\"definition\": [1,2,3,4,5,6], \"usages\": []}")
#eval IO.println (showDec (α := Lsp.ModuleRefs) "{\"x\": {}}")
#eval IO.println (showDec (α := Lsp.ModuleRefs) "[[0,\"M\",\"x\"]]")
#eval IO.println (showDec (α := Lsp.ModuleRefs) "[[0,\"M\",\"x\"], {}]")
#eval IO.println (showDec (α := Lsp.ModuleRefs) "[[2,\"M\",\"x\"], {}]")
#eval IO.println (showDec (α := Lsp.ModuleRefs) "[[0,\"M\"], {}]")
#eval IO.println (showDec (α := Lsp.ModuleRefs) "[[0,1,\"x\"], {}]")
#eval IO.println (showDec (α := Lsp.ModuleRefs) "[{\"q\":{}}, {}]")
#eval IO.println (showDec (α := Decls) "{\"f\": [1]}")
#eval IO.println (showDec (α := ImportInfo) "[\"A\", true, false]")
#eval IO.println (showDec (α := ImportInfo) "[\"A\", 1, false, true]")

-- JSON-RPC messages, ids and error codes.
#eval IO.println (showDec (α := JsonRpc.Message) "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"m\",\"params\":[1]}")
#eval IO.println (showDec (α := JsonRpc.Message) "{\"jsonrpc\":\"2.0\",\"id\":\"x\",\"method\":\"m\"}")
#eval IO.println (showDec (α := JsonRpc.Message) "{\"jsonrpc\":\"2.0\",\"method\":\"n\",\"params\":{\"a\":1}}")
#eval IO.println (showDec (α := JsonRpc.Message) "{\"jsonrpc\":\"2.0\",\"id\":null,\"result\":5}")
#eval IO.println (showDec (α := JsonRpc.Message) "{\"jsonrpc\":\"2.0\",\"id\":1,\"error\":{\"code\":-32601,\"message\":\"no\",\"data\":[2]}}")
#eval IO.println (showDec (α := JsonRpc.Message) "{\"jsonrpc\":\"2.0\",\"id\":1,\"error\":{\"code\":-1,\"message\":\"no\"}}")
#eval IO.println (showDec (α := JsonRpc.Message) "{\"jsonrpc\":\"1.0\",\"id\":1,\"result\":5}")
#eval IO.println (showDec (α := JsonRpc.Message) "{\"id\":1,\"result\":5}")
#eval IO.println (showNote (α := Nat) "{\"jsonrpc\":\"2.0\",\"method\":\"n\",\"params\":[1]}")
#eval IO.println (showNote (α := Array Nat) "{\"jsonrpc\":\"2.0\",\"method\":\"n\",\"params\":[1]}")
#eval IO.println (showNote (α := Nat) "{\"jsonrpc\":\"2.0\",\"id\":2,\"result\":5}")
#eval IO.println (toString (RequestID.str "a") ++ " " ++ toString (RequestID.num 3) ++ " " ++ toString RequestID.null)
#eval IO.println (decide (RequestID.str "b" < RequestID.num 1))
#eval IO.println (toJson ((⟨RequestID.num 7, "m", [1, 2]⟩ : Request (List Nat)) : JsonRpc.Message)).compress
#eval IO.println (toJson ((⟨RequestID.num 7, .internalError, "bad", some 3⟩ : ResponseError Nat) : JsonRpc.Message)).compress
#eval IO.println (toJson ((⟨RequestID.num 7, .workerCrashed, "bad", none⟩ : ResponseError Unit) : JsonRpc.Message)).compress

-- Diagnostics, sync kinds, change events, trace, code action kinds, progress, message types.
#eval IO.println (showDec (α := DiagnosticSeverity) "4")
#eval IO.println (showDec (α := DiagnosticSeverity) "5")
#eval IO.println (showDec (α := DiagnosticCode) "-3")
#eval IO.println (showDec (α := DiagnosticCode) "\"E1\"")
#eval IO.println (showDec (α := DiagnosticCode) "1.5")
#eval IO.println (showDec (α := DiagnosticTag) "2")
#eval IO.println (showDec (α := DiagnosticTag) "0")
#eval IO.println (showDec (α := LeanDiagnosticTag) "1")
#eval IO.println (showDec (α := TextDocumentSyncKind) "0")
#eval IO.println (showDec (α := TextDocumentSyncKind) "3")
#eval IO.println (showDec (α := TextDocumentContentChangeEvent) "{\"range\":{\"start\":{\"line\":1,\"character\":2},\"end\":{\"line\":1,\"character\":3}},\"text\":\"x\"}")
#eval IO.println (showDec (α := TextDocumentContentChangeEvent) "{\"text\":\"y\"}")
#eval IO.println (showDec (α := TextDocumentContentChangeEvent) "{}")
#eval IO.println (showDec (α := Trace) "\"verbose\"")
#eval IO.println (showDec (α := Trace) "\"loud\"")
#eval IO.println (showDec (α := CodeActionTriggerKind) "2")
#eval IO.println (showDec (α := CodeActionTriggerKind) "7")
#eval IO.println (showDec (α := LeanFileProgressKind) "2")
#eval IO.println (showDec (α := LeanFileProgressKind) "3")
#eval IO.println (showDec (α := MessageType) "4")
#eval IO.println (showDec (α := MessageType) "0")
#eval IO.println (showDec (α := FileChangeType) "3")
#eval IO.println (showDec (α := FileChangeType) "4")
#eval IO.println (showDec (α := MarkupKind) "\"markdown\"")
#eval IO.println (showDec (α := MarkupKind) "\"html\"")
#eval IO.println (showDec (α := WaitForDiagnostics) "17")
#eval IO.println (showDec (α := InitializedParams) "[]")
#eval IO.println (toString ({ line := 3, character := 4 } : Lsp.Position))
#eval IO.println (toString ({ textDocument := ⟨"file:///a.lean"⟩, position := ⟨1, 2⟩ } : TextDocumentPositionParams))

-- Document changes, workspace edits and initialization.
#eval IO.println (showDec (α := DocumentChange) "{\"kind\":\"create\",\"uri\":\"file:///n.lean\"}")
#eval IO.println (showDec (α := DocumentChange) "{\"kind\":\"rename\",\"oldUri\":\"file:///a\",\"newUri\":\"file:///b\"}")
#eval IO.println (showDec (α := DocumentChange) "{\"kind\":\"zap\"}")
#eval IO.println (showDec (α := DocumentChange) "{\"textDocument\":{\"uri\":\"file:///a\",\"version\":1},\"edits\":[]}")
#eval IO.println (toJson ((({ changes? := some (Std.TreeMap.empty.insert "file:///a" #[{ range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, newText := "x" }]) } : WorkspaceEdit) ++
    { changes? := some (Std.TreeMap.empty.insert "file:///a" #[{ range := ⟨⟨1, 0⟩, ⟨1, 1⟩⟩, newText := "y" }] |>.insert "file:///b" #[]),
      documentChanges? := some #[.delete { uri := "file:///c" }] }) : WorkspaceEdit)).compress
#eval IO.println (showDec (α := InitializeParams) "{\"processId\":12,\"rootUri\":5,\"capabilities\":{},\"trace\":\"messages\"}")
#eval IO.println (showDec (α := InitializeParams) "{\"processId\":12}")
