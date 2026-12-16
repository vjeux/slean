import Lean
/-!
spec 002 FR17: derived JSON of `WorkspaceEdit`, `ApplyWorkspaceEditParams` and `CodeAction` (lean-derive's):
`Std.TreeMap String α compare` fields read from objects in key order, and `DocumentChange`'s hand-written
instances (a file operation's `kind`, the fallback to an edit).
-/
open Lean Lsp

def doc : VersionedTextDocumentIdentifier := { uri := "file:///a.lean", version? := some 1 }
def te : TextEdit := { range := ⟨⟨0, 0⟩, ⟨0, 1⟩⟩, newText := "x" }
def we : WorkspaceEdit :=
  { changes? := some ((∅ : Std.TreeMap DocumentUri TextEditBatch).insert "file:///b.lean" #[te] |>.insert "file:///a.lean" #[te, te])
    documentChanges? := some #[.edit { textDocument := doc, edits := #[te] }, .create { uri := "file:///c.lean" }, .delete { uri := "file:///d.lean" }]
    changeAnnotations? := some ((∅ : Std.TreeMap String ChangeAnnotation).insert "k" { label := "L" }) }

#eval toJson we
#eval toJson ({ label? := some "fix", edit := we } : ApplyWorkspaceEditParams)
#eval (fromJson? (toJson we) : Except String WorkspaceEdit).map (fun w => toJson w == toJson we)
#eval (fromJson? (toJson ({ edit := we } : ApplyWorkspaceEditParams)) : Except String ApplyWorkspaceEditParams).map (·.label?)
#eval (fromJson? (Json.parse "{\"edit\": {\"changes\": {\"z\": [], \"a\": []}}}" |>.toOption.get!) : Except String ApplyWorkspaceEditParams).map (fun p => p.edit.changes?.map (·.toList.map (·.1)))
#eval (fromJson? (Json.parse "{\"edit\": {\"changes\": 3}}" |>.toOption.get!) : Except String ApplyWorkspaceEditParams).map (fun _ => ())
#eval (fromJson? (Json.parse "{\"kind\": \"rename\", \"oldUri\": \"a\", \"newUri\": \"b\"}" |>.toOption.get!) : Except String DocumentChange).map toJson
#eval (fromJson? (Json.parse "{\"kind\": \"other\"}" |>.toOption.get!) : Except String DocumentChange).map toJson
