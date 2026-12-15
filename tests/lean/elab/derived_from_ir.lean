import Lean
/-!
spec 002 FR17: derived instances translated from their IR: parametric ones over their parameters'
instances (JSON-RPC messages' `BEq`, `LOption`'s, `TaggedText`'s `BEq` and `Repr`, doc-string
`Inline`'s `BEq`, `Ord` and `Repr`), `RequestID`'s `Ord`, enumerations' `DecidableEq` and the
`ofNat` its handler writes, and structures' `DecidableEq` instances themselves.
-/
open Lean

#eval (JsonRpc.Notification.mk "m" (1 : Nat)) == ⟨"m", 1⟩
#eval (JsonRpc.Notification.mk "m" (1 : Nat)) == ⟨"m", 2⟩
#eval (JsonRpc.Request.mk (.num 1) "m" (5 : Nat)) == ⟨.num 1, "m", 5⟩
#eval (JsonRpc.Request.mk (.num 1) "m" (5 : Nat)) == ⟨.str "1", "m", 5⟩
#eval compare (JsonRpc.RequestID.str "a") (.num 3)
#eval compare (JsonRpc.RequestID.str "a") (.str "b")
#eval compare (JsonRpc.RequestID.str "b") (.str "a")
#eval compare (JsonRpc.RequestID.num 2) (.num 2)
#eval compare JsonRpc.RequestID.null (.num 2)
#eval (LOption.some 1 : LOption Nat) == .some 1
#eval (LOption.some 1 : LOption Nat) == .undef
#eval (Widget.TaggedText.text "a" : Widget.TaggedText Nat) == .append #[.text "a"]
#eval (Widget.TaggedText.tag 1 (.text "a") : Widget.TaggedText Nat) == .tag 1 (.text "a")
#eval repr (Widget.TaggedText.tag 3 (.append #[.text "x", .text "y"]) : Widget.TaggedText Nat)
#eval decide (Lsp.MarkupKind.markdown = .plaintext)
#eval decide (Lsp.MarkupKind.markdown = .markdown)
#eval toJson (Lsp.MarkupKind.ofNat 1)
#eval toJson (Lsp.MarkupKind.ofNat 7)
#eval decide (Lsp.CompletionItemKind.ofNat 2 = .method)
#eval decide (Lsp.CompletionItemKind.ofNat 300 = .typeParameter)
#eval decide ((⟨1, 2⟩ : Position) = ⟨1, 2⟩)
#eval decide ((⟨1, 2⟩ : Position) = ⟨1, 3⟩)
#eval repr (Doc.Inline.text "hi" : Doc.Inline Empty)
#eval repr (Doc.Inline.emph #[.text "a", .code "b"] : Doc.Inline Empty)
#eval (Doc.Inline.text "hi" : Doc.Inline Empty) == .text "hi"
#eval (Doc.Inline.text "hi" : Doc.Inline Empty) == .code "hi"
#eval compare (Doc.Inline.text "a" : Doc.Inline Nat) (.text "b")
#eval compare (Doc.Inline.code "a" : Doc.Inline Nat) (.text "b")
