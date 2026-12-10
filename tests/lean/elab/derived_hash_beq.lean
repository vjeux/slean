import Lean
open Lean

/-!
spec 002 FR17: derived `BEq` and `Hashable` instances from lean-derive's Rust derive macros: the hash
of a default value of each type with a derived `Hashable`, and `==` on default values for each
type with a derived `BEq`.
-/

deriving instance Inhabited for Lean.AsyncBranch
deriving instance Inhabited for Lean.AttributeApplicationTime
deriving instance Inhabited for Lean.AttributeKind
deriving instance Inhabited for Lean.BinderInfo
deriving instance Inhabited for Lean.Cadical.Internal.Status
deriving instance Inhabited for Lean.Cadical.Status
deriving instance Inhabited for Lean.Compiler.InlineAttributeKind
deriving instance Inhabited for Lean.Compiler.LCNF.CtorInfo
deriving instance Inhabited for Lean.Compiler.LCNF.FixedParams.AbsValue
deriving instance Inhabited for Lean.Compiler.LCNF.FloatLetIn.Decision
deriving instance Inhabited for Lean.Compiler.LCNF.LitValue
deriving instance Inhabited for Lean.Compiler.LCNF.Ownedness
deriving instance Inhabited for Lean.Compiler.LCNF.Purity
deriving instance Inhabited for Lean.Compiler.SpecializeAttributeKind
deriving instance Inhabited for Lean.ConstantKind
deriving instance Inhabited for Lean.DefinitionSafety
deriving instance Inhabited for Lean.Diff.Action
deriving instance Inhabited for Lean.Doc.DeferredCheckSite
deriving instance Inhabited for Lean.Doc.MathMode
deriving instance Inhabited for Lean.Doc.Parser.OrderedListType
deriving instance Inhabited for Lean.Doc.Parser.UnorderedListType
deriving instance Inhabited for Lean.Doc.SuggestionMode
deriving instance Inhabited for Lean.Elab.Command.AssertExists
deriving instance Inhabited for Lean.Elab.ConfigEval.EvalConfigItemHandlerKind
deriving instance Inhabited for Lean.Elab.DefKind
deriving instance Inhabited for Lean.Elab.Tactic.Do.Uses
deriving instance Inhabited for Lean.Elab.Tactic.SimpKind
deriving instance Inhabited for Lean.Elab.Term.PostponeBehavior
deriving instance Inhabited for Lean.Environment.Visibility
deriving instance Inhabited for Lean.ExternEntry
deriving instance Inhabited for Lean.ExtraModUse
deriving instance Inhabited for Lean.Html
deriving instance Inhabited for Lean.Import
deriving instance Inhabited for Lean.IndirectModUse
deriving instance Inhabited for Lean.IR.CtorInfo
deriving instance Inhabited for Lean.IR.IRType
deriving instance Inhabited for Lean.IR.LitVal
deriving instance Inhabited for Lean.IRPhases
deriving instance Inhabited for Lean.JsonNumber
deriving instance Inhabited for Lean.JsonRpc.ErrorCode
deriving instance Inhabited for Lean.JsonRpc.RequestID
deriving instance Inhabited for Lean.LBool
deriving instance Inhabited for Lean.Literal
deriving instance Inhabited for Lean.LocalDeclKind
deriving instance Inhabited for Lean.Lsp.CompletionItemKind
deriving instance Inhabited for Lean.Lsp.CompletionItemTag
deriving instance Inhabited for Lean.Lsp.DiagnosticCode
deriving instance Inhabited for Lean.Lsp.DiagnosticRelatedInformation
deriving instance Inhabited for Lean.Lsp.DiagnosticSeverity
deriving instance Inhabited for Lean.Lsp.DiagnosticTag
deriving instance Inhabited for Lean.Lsp.InsertReplaceEdit
deriving instance Inhabited for Lean.Lsp.LeanDiagnosticTag
deriving instance Inhabited for Lean.Lsp.LeanFileProgressKind
deriving instance Inhabited for Lean.Lsp.Location
deriving instance Inhabited for Lean.Lsp.MarkupKind
deriving instance Inhabited for Lean.Lsp.Position
deriving instance Inhabited for Lean.Lsp.Range
deriving instance Inhabited for Lean.Lsp.RefIdent
deriving instance Inhabited for Lean.Lsp.SemanticTokenType
deriving instance Inhabited for Lean.Lsp.SymbolKind
deriving instance Inhabited for Lean.Lsp.SymbolTag
deriving instance Inhabited for Lean.MessageSeverity
deriving instance Inhabited for Lean.Meta.CongrArgKind
deriving instance Inhabited for Lean.Meta.FunIndParamKind
deriving instance Inhabited for Lean.Meta.Grind.Arith.Cutsat.Search.Kind
deriving instance Inhabited for Lean.Meta.Grind.CheckResult
deriving instance Inhabited for Lean.Meta.Grind.EMatchTheoremKind
deriving instance Inhabited for Lean.Meta.Grind.HomoPredTheorem
deriving instance Inhabited for Lean.Meta.Grind.SplitStatus
deriving instance Inhabited for Lean.Meta.LibrarySearch.DeclMod
deriving instance Inhabited for Lean.Meta.Match.AltParamInfo
deriving instance Inhabited for Lean.Meta.Sym.Arith.RelKind
deriving instance Inhabited for Lean.Meta.Tactic.Cbv.CbvSimprocPhase
deriving instance Inhabited for Lean.NamePart
deriving instance Inhabited for Lean.OpenDecl
deriving instance Inhabited for Lean.Parser.LeadingIdentBehavior
deriving instance Inhabited for Lean.Parser.OrElseOnAntiquotBehavior
deriving instance Inhabited for Lean.QuotKind
deriving instance Inhabited for Lean.ReducibilityHints
deriving instance Inhabited for Lean.ReducibilityStatus
deriving instance Inhabited for Lean.Server.FileWorker.AbsoluteLspSemanticToken
deriving instance Inhabited for Lean.Server.GoToKind
deriving instance Inhabited for Lean.TraceResult

#eval (default : Lean.AsyncBranch) == default
#eval (default : Lean.AttributeApplicationTime) == default
#eval (default : Lean.AttributeKind) == default
#eval (default : Lean.BinderInfo) == default
#eval (default : Lean.Compiler.InlineAttributeKind) == default
#eval (default : Lean.Compiler.LCNF.CtorInfo) == default
#eval (default : Lean.Compiler.LCNF.FixedParams.AbsValue) == default
#eval (default : Lean.Compiler.LCNF.FloatLetIn.Decision) == default
#eval (default : Lean.Compiler.LCNF.LitValue) == default
#eval (default : Lean.Compiler.LCNF.Ownedness) == default
#eval (default : Lean.Compiler.SpecializeAttributeKind) == default
#eval (default : Lean.ConstantKind) == default
#eval (default : Lean.DefinitionSafety) == default
#eval (default : Lean.Diff.Action) == default
#eval (default : Lean.Doc.DeferredCheckSite) == default
#eval (default : Lean.Doc.MathMode) == default
#eval (default : Lean.Doc.Parser.OrderedListType) == default
#eval (default : Lean.Doc.Parser.UnorderedListType) == default
#eval (default : Lean.Doc.SuggestionMode) == default
#eval (default : Lean.Elab.Command.AssertExists) == default
#eval (default : Lean.Elab.ConfigEval.EvalConfigItemHandlerKind) == default
#eval (default : Lean.Elab.DefKind) == default
#eval (default : Lean.Elab.Tactic.Do.Uses) == default
#eval (default : Lean.Elab.Tactic.SimpKind) == default
#eval (default : Lean.Elab.Term.PostponeBehavior) == default
#eval (default : Lean.Environment.Visibility) == default
#eval (default : Lean.ExternEntry) == default
#eval (default : Lean.ExtraModUse) == default
#eval (default : Lean.Html) == default
#eval (default : Lean.Import) == default
#eval (default : Lean.IndirectModUse) == default
#eval (default : Lean.IR.CtorInfo) == default
#eval (default : Lean.IR.IRType) == default
#eval (default : Lean.IR.LitVal) == default
#eval (default : Lean.IRPhases) == default
#eval (default : Lean.JsonRpc.ErrorCode) == default
#eval (default : Lean.LBool) == default
#eval (default : Lean.Literal) == default
#eval (default : Lean.Lsp.DiagnosticCode) == default
#eval (default : Lean.Lsp.DiagnosticRelatedInformation) == default
#eval (default : Lean.Lsp.DiagnosticSeverity) == default
#eval (default : Lean.Lsp.DiagnosticTag) == default
#eval (default : Lean.Lsp.InsertReplaceEdit) == default
#eval (default : Lean.Lsp.LeanDiagnosticTag) == default
#eval (default : Lean.Lsp.LeanFileProgressKind) == default
#eval (default : Lean.Lsp.Location) == default
#eval (default : Lean.Lsp.Position) == default
#eval (default : Lean.Lsp.Range) == default
#eval (default : Lean.Lsp.RefIdent) == default
#eval (default : Lean.Lsp.SemanticTokenType) == default
#eval (default : Lean.Lsp.SymbolKind) == default
#eval (default : Lean.Lsp.SymbolTag) == default
#eval (default : Lean.MessageSeverity) == default
#eval (default : Lean.Meta.CongrArgKind) == default
#eval (default : Lean.Meta.FunIndParamKind) == default
#eval (default : Lean.Meta.Grind.Arith.Cutsat.Search.Kind) == default
#eval (default : Lean.Meta.Grind.CheckResult) == default
#eval (default : Lean.Meta.Grind.EMatchTheoremKind) == default
#eval (default : Lean.Meta.Grind.HomoPredTheorem) == default
#eval (default : Lean.Meta.Grind.SplitStatus) == default
#eval (default : Lean.Meta.Match.AltParamInfo) == default
#eval (default : Lean.Meta.Sym.Arith.RelKind) == default
#eval (default : Lean.Meta.Tactic.Cbv.CbvSimprocPhase) == default
#eval (default : Lean.NamePart) == default
#eval (default : Lean.OpenDecl) == default
#eval (default : Lean.Parser.LeadingIdentBehavior) == default
#eval (default : Lean.Parser.OrElseOnAntiquotBehavior) == default
#eval (default : Lean.QuotKind) == default
#eval (default : Lean.ReducibilityHints) == default
#eval (default : Lean.ReducibilityStatus) == default
#eval (default : Lean.Server.FileWorker.AbsoluteLspSemanticToken) == default
#eval (default : Lean.Server.GoToKind) == default
#eval (default : Lean.TraceResult) == default
#eval hash (default : Lean.Cadical.Internal.Status)
#eval hash (default : Lean.Cadical.Status)
#eval hash (default : Lean.Compiler.InlineAttributeKind)
#eval hash (default : Lean.Compiler.LCNF.CtorInfo)
#eval hash (default : Lean.Compiler.LCNF.FixedParams.AbsValue)
#eval hash (default : Lean.Compiler.LCNF.FloatLetIn.Decision)
#eval hash (default : Lean.Compiler.LCNF.LitValue)
#eval hash (default : Lean.Compiler.LCNF.Purity)
#eval hash (default : Lean.Diff.Action)
#eval hash (default : Lean.Doc.MathMode)
#eval hash (default : Lean.Elab.Command.AssertExists)
#eval hash (default : Lean.ExternEntry)
#eval hash (default : Lean.ExtraModUse)
#eval hash (default : Lean.Html)
#eval hash (default : Lean.Import)
#eval hash (default : Lean.JsonNumber)
#eval hash (default : Lean.JsonRpc.RequestID)
#eval hash (default : Lean.LocalDeclKind)
#eval hash (default : Lean.Lsp.CompletionItemKind)
#eval hash (default : Lean.Lsp.CompletionItemTag)
#eval hash (default : Lean.Lsp.InsertReplaceEdit)
#eval hash (default : Lean.Lsp.MarkupKind)
#eval hash (default : Lean.Lsp.Position)
#eval hash (default : Lean.Lsp.Range)
#eval hash (default : Lean.Lsp.RefIdent)
#eval hash (default : Lean.Lsp.SemanticTokenType)
#eval hash (default : Lean.Lsp.SymbolKind)
#eval hash (default : Lean.Lsp.SymbolTag)
#eval hash (default : Lean.Meta.Grind.EMatchTheoremKind)
#eval hash (default : Lean.Meta.LibrarySearch.DeclMod)
#eval hash (default : Lean.Meta.Tactic.Cbv.CbvSimprocPhase)
#eval hash (default : Lean.Server.FileWorker.AbsoluteLspSemanticToken)
