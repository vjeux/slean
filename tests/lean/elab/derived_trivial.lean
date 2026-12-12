import Lean
open Lean

/-!
spec 002 FR17: derived instances of one-field structures (compiled code holds the field itself):
`BEq` and `Hashable` (phase 4b), `ToJson`, `FromJson`, `Repr` and `Inhabited` (phase 5b), and of
structures extending them, whose flattened fields are read through the parent's field.
-/

#eval hash (⟨`x⟩ : FVarId)
#eval hash (⟨`x.y⟩ : MVarId)
#eval hash (⟨`u⟩ : LMVarId)
#eval (⟨`x⟩ : FVarId) == ⟨`x⟩
#eval (⟨`x⟩ : FVarId) == ⟨`y⟩
#eval (⟨`a⟩ : MVarId) == ⟨`a⟩
#eval (⟨`a⟩ : MVarId) == ⟨`b⟩
#eval (⟨3⟩ : InternalExceptionId) == ⟨3⟩
#eval (⟨3⟩ : InternalExceptionId) == ⟨4⟩
#eval hash (JsonNumber.mk 5 1)
#eval hash (JsonNumber.mk (-5) 2)
#eval (default : Json)
#eval (Lean.Elab.ComputeKind.regular == .meta, Lean.Elab.ComputeKind.meta == .meta)
#eval (Lean.Parser.LeadingIdentBehavior.default == .symbol, Lean.Parser.LeadingIdentBehavior.both == .both)
#eval toJson ({ uri := "file:///a.lean" } : Lsp.TextDocumentIdentifier)
#eval (fromJson? (Json.mkObj [("uri", "file:///b.lean")]) : Except String Lsp.TextDocumentIdentifier).map (·.uri)
#eval (fromJson? (Json.mkObj [("url", "x")]) : Except String Lsp.TextDocumentIdentifier).map (·.uri)
#eval toJson ({ workDoneToken? := none } : Lsp.WorkDoneProgressParams)
#eval toJson ({ workDoneToken? := some "t" } : Lsp.WorkDoneProgressParams)
#eval toJson ({ textDocument := { uri := "u" } } : Lsp.DocumentColorParams)
#eval toJson ({ textDocument := { uri := "u" }, workDoneToken? := some "w3", partialResultToken? := some "p" } : Lsp.DocumentColorParams)
#eval (fromJson? (Json.mkObj [("textDocument", Json.mkObj [("uri", "v")]), ("workDoneToken", "w7")]) : Except String Lsp.DocumentColorParams).map toJson
#eval repr ({ idx := 3 } : IR.VarId)
#eval repr ({ idx := 4 } : IR.JoinPointId)
#eval (⟨3⟩ : IR.VarId) == ⟨3⟩
#eval (⟨3⟩ : IR.VarId) == ⟨5⟩
#eval hash (⟨3⟩ : IR.VarId)
#eval (default : IR.VarId).idx
#eval (default : OptionFlags) == default
#eval hash (default : OptionFlags)
#eval ({ p := 5 } : Lsp.RpcRef) == ⟨5⟩
#eval ({ p := 5 } : Lsp.RpcRef) == ⟨6⟩
#eval hash ({ p := 5 } : Lsp.RpcRef)
#eval toJson ({ includeDeclaration := true } : Lsp.ReferenceContext)
#eval (fromJson? (Json.mkObj [("includeDeclaration", false)]) : Except String Lsp.ReferenceContext).map toJson
#eval (fromJson? (Json.mkObj [("includeDeclaration", 1)]) : Except String Lsp.ReferenceContext).map toJson
#eval toJson ({ sessionId := 12345678901234567890 } : Lsp.RpcConnected)
#eval (fromJson? (toJson ({ sessionId := 7 } : Lsp.RpcConnected)) : Except String Lsp.RpcConnected).map (·.sessionId)
#eval toJson ({ prepareProvider := false } : Lsp.RenameOptions)
-- A structure extending a one-field structure with no field of its own: the parent's field's JSON.
#eval toJson ({} : Lsp.DocumentColorOptions)
#eval (fromJson? (Json.mkObj [("workDoneProgress", true)]) : Except String Lsp.DocumentColorOptions).map toJson
#eval (fromJson? (Json.mkObj [("workDoneProgress", 1)]) : Except String Lsp.DocumentColorOptions).map toJson
