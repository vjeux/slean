import Lean
open Lean Lsp

/-!
spec 002 FR17: derived instances over fields whose types have hand-written Lean instances
(lean-types' derive_hand.rs): Lsp enumerations' JSON (`MessageType`, `SymbolKind`, `MarkupKind`,
`FoldingRangeKind`, `TextDocumentSyncKind`, `DiagnosticSeverity`), `Expr`'s `BEq` and `Hashable`, and
instances a `deriving instance` command put in another module than their type's.
-/

#eval toJson ({ type := .warning, message := "m" } : ShowMessageParams)
#eval (fromJson? (Json.mkObj [("type", 3), ("message", "x")]) : Except String ShowMessageParams).map toJson
#eval (fromJson? (Json.mkObj [("type", 9), ("message", "x")]) : Except String ShowMessageParams).map toJson
#eval toJson ({ startLine := 1, endLine := 2, kind? := some .imports } : FoldingRange)
#eval toJson ({ startLine := 1, endLine := 2 } : FoldingRange)
#eval toJson ({ kind := .markdown, value := "*x*" } : MarkupContent)
#eval (fromJson? (Json.mkObj [("kind", "plaintext"), ("value", "v")]) : Except String MarkupContent).map toJson
#eval (fromJson? (Json.mkObj [("kind", "html"), ("value", "v")]) : Except String MarkupContent).map toJson
#eval toJson ({ name := "f", kind := .function, location := { uri := "u", range := ⟨⟨1, 2⟩, ⟨3, 4⟩⟩ } } : SymbolInformation)
#eval (fromJson? (toJson ({ name := "g", kind := .typeParameter, location := { uri := "u", range := ⟨⟨1, 2⟩, ⟨3, 4⟩⟩ } } : SymbolInformation)) : Except String SymbolInformation).map toJson
#eval (fromJson? (Json.mkObj [("name", "g"), ("kind", 27), ("location", toJson ({ uri := "u", range := ⟨⟨1, 2⟩, ⟨3, 4⟩⟩ } : Location))]) : Except String SymbolInformation).map toJson
#eval toJson ({ openClose := true, change := .incremental, willSave := false, willSaveWaitUntil := false, save? := none } : TextDocumentSyncOptions)
#eval ({ name := `a, levelParams := [], type := mkConst ``Nat } : ConstantVal) == { name := `a, levelParams := [], type := mkConst ``Nat }
#eval ({ name := `a, levelParams := [], type := mkConst ``Nat } : ConstantVal) == { name := `a, levelParams := [], type := mkConst ``Int }
#eval repr (Syntax.Preresolved.decl `a ["b"])
#eval Syntax.Preresolved.namespace `a == .namespace `a
#eval Syntax.Preresolved.namespace `a == .decl `a []
#eval repr (HeadIndex.mvar ⟨`m⟩)
#eval repr (HeadIndex.fvar ⟨`x.y⟩)
#eval repr (HeadIndex.proj `Prod 1)
#eval repr ({ path := "lib/x.so", initFn? := some "init" } : Plugin)
#eval repr ({ olean? := some "a/B.olean", c? := some "c/B.c" } : ModuleArtifacts)
#eval repr (ImportArtifacts.ofArrays #[#["a.olean"], #["b.ir"]])
#eval toJson ({ id := .num 5 } : Lsp.CancelParams)
#eval toJson ({ id := .str "r1" } : Lsp.CancelParams)
#eval (fromJson? (Json.mkObj [("id", "r2")]) : Except String Lsp.CancelParams).map (toJson ·)
#eval (fromJson? (Json.mkObj [("id", Json.null)]) : Except String Lsp.CancelParams).map (toJson ·)
-- `ParameterInformationLabel`'s, `InlayHintLabel`'s, `InlayHintTooltip`'s and `InlayHintKind`'s hand-written JSON as fields.
#eval toJson ({ label := .range 1 4 } : Lsp.ParameterInformation)
#eval toJson ({ label := .name "x" } : Lsp.ParameterInformation)
#eval (fromJson? (Json.mkObj [("label", Json.arr #[1, 2, 3])]) : Except String Lsp.ParameterInformation).map toJson
#eval (fromJson? (Json.mkObj [("label", Json.arr #[2, 5])]) : Except String Lsp.ParameterInformation).map toJson
def ih : Lsp.InlayHint := { position := ⟨0, 1⟩, label := .parts #[{ value := "v", tooltip? := some (.plaintext "t") }], kind? := some .parameter }
#eval toJson ih
#eval (fromJson? (toJson ih) : Except String Lsp.InlayHint).map toJson
#eval (fromJson? ((toJson ih).setObjVal! "label" 5) : Except String Lsp.InlayHint).map toJson
#eval (fromJson? ((toJson ih).setObjVal! "kind" 3) : Except String Lsp.InlayHint).map toJson
-- `Json`'s and `JsonNumber`'s hand-written `BEq`/`Hashable` as fields (CallHierarchyItem's `data?`, CancelParams' RequestID).
def r : Lsp.Range := ⟨⟨1, 2⟩, ⟨3, 4⟩⟩
def c (d : Option Json) : Lsp.CallHierarchyItem := { name := "f", kind := .function, uri := "u", range := r, selectionRange := r, data? := d }
#eval hash (c none)
#eval hash (c (some (Json.mkObj [("a", 1), ("b", "x"), ("c", Json.arr #[true, Json.null, Json.num ⟨25, 1⟩])])))
#eval c (some (Json.mkObj [("a", 1), ("b", "x")])) == c (some (Json.mkObj [("b", "x"), ("a", 1)]))
#eval c (some (Json.mkObj [("a", 1)])) == c (some (Json.mkObj [("a", 1), ("b", "x")]))
#eval c (some (Json.num ⟨10, 1⟩)) == c (some (Json.num ⟨1, 0⟩))
#eval ({ id := .num 5 } : Lsp.CancelParams) == { id := .num 5 }
#eval ({ id := .str "a" } : Lsp.CancelParams) == { id := .num 5 }
