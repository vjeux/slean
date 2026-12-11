import Lean
open Lean

/-!
spec 002 FR17: derived `Repr` instances from lean-derive's Rust derive macros: each type's default
value printed at precedence 0 and as an argument (`reprArg`).
-/

deriving instance Inhabited for Lean.Cadical.Internal.Status
deriving instance Inhabited for Lean.Compiler.LCNF.TrivialStructureInfo
deriving instance Inhabited for Lean.Compiler.LCNF.Simp.FunDeclInfo
deriving instance Inhabited for Lean.Diff.Action
deriving instance Inhabited for Lean.Doc.DeferredCheckSite
deriving instance Inhabited for Lean.Doc.MathMode
deriving instance Inhabited for Lean.Elab.Command.Structure.StructFieldKind
deriving instance Inhabited for Lean.Elab.DocElabKind
deriving instance Inhabited for Lean.BinderInfo
deriving instance Inhabited for Lean.ConstantKind
deriving instance Inhabited for Lean.DeclarationLocation
deriving instance Inhabited for Lean.DeclarationRange
deriving instance Inhabited for Lean.DeclarationRanges
deriving instance Inhabited for Lean.DefinitionSafety
deriving instance Inhabited for Lean.ExtraModUse
deriving instance Inhabited for Lean.Html
deriving instance Inhabited for Lean.Import
deriving instance Inhabited for Lean.IRPhases
deriving instance Inhabited for Lean.LeanOption
deriving instance Inhabited for Lean.LeanOptionValue
deriving instance Inhabited for Lean.Literal
deriving instance Inhabited for Lean.LocalDeclKind
deriving instance Inhabited for Lean.MetavarKind
deriving instance Inhabited for Lean.ModuleHeader
deriving instance Inhabited for Lean.OLeanLevel
deriving instance Inhabited for Lean.Position
deriving instance Inhabited for Lean.ReducibilityStatus
deriving instance Inhabited for Lean.TraceResult
deriving instance Inhabited for Lean.Lsp.CompletionItemKind
deriving instance Inhabited for Lean.Lsp.CompletionItemTag
deriving instance Inhabited for Lean.Lsp.LineRange
deriving instance Inhabited for Lean.Lsp.Position
deriving instance Inhabited for Lean.Lsp.Range
deriving instance Inhabited for Lean.Meta.Grind.EMatchTheoremKind
deriving instance Inhabited for Lean.Util.ParamMinimizer.Status

#eval IO.println (repr (default : Lean.Cadical.Internal.Status))
#eval IO.println (reprArg (default : Lean.Cadical.Internal.Status))
#eval IO.println (repr (default : Lean.Compiler.LCNF.TrivialStructureInfo))
#eval IO.println (reprArg (default : Lean.Compiler.LCNF.TrivialStructureInfo))
#eval IO.println (repr (default : Lean.Compiler.LCNF.Simp.FunDeclInfo))
#eval IO.println (reprArg (default : Lean.Compiler.LCNF.Simp.FunDeclInfo))
#eval IO.println (repr (default : Lean.Diff.Action))
#eval IO.println (reprArg (default : Lean.Diff.Action))
#eval IO.println (repr (default : Lean.Doc.DeferredCheckSite))
#eval IO.println (reprArg (default : Lean.Doc.DeferredCheckSite))
#eval IO.println (repr (default : Lean.Doc.MathMode))
#eval IO.println (reprArg (default : Lean.Doc.MathMode))
#eval IO.println (repr (default : Lean.Elab.Command.Structure.StructFieldKind))
#eval IO.println (reprArg (default : Lean.Elab.Command.Structure.StructFieldKind))
#eval IO.println (repr (default : Lean.Elab.DocElabKind))
#eval IO.println (reprArg (default : Lean.Elab.DocElabKind))
#eval IO.println (repr (default : Lean.BinderInfo))
#eval IO.println (reprArg (default : Lean.BinderInfo))
#eval IO.println (repr (default : Lean.ConstantKind))
#eval IO.println (reprArg (default : Lean.ConstantKind))
#eval IO.println (repr (default : Lean.DeclarationLocation))
#eval IO.println (reprArg (default : Lean.DeclarationLocation))
#eval IO.println (repr (default : Lean.DeclarationRange))
#eval IO.println (reprArg (default : Lean.DeclarationRange))
#eval IO.println (repr (default : Lean.DeclarationRanges))
#eval IO.println (reprArg (default : Lean.DeclarationRanges))
#eval IO.println (repr (default : Lean.DefinitionSafety))
#eval IO.println (reprArg (default : Lean.DefinitionSafety))
#eval IO.println (repr (default : Lean.ExtraModUse))
#eval IO.println (reprArg (default : Lean.ExtraModUse))
#eval IO.println (repr (default : Lean.Html))
#eval IO.println (reprArg (default : Lean.Html))
#eval IO.println (repr (default : Lean.Import))
#eval IO.println (reprArg (default : Lean.Import))
#eval IO.println (repr (default : Lean.IRPhases))
#eval IO.println (reprArg (default : Lean.IRPhases))
#eval IO.println (repr (default : Lean.LeanOption))
#eval IO.println (reprArg (default : Lean.LeanOption))
#eval IO.println (repr (default : Lean.LeanOptionValue))
#eval IO.println (reprArg (default : Lean.LeanOptionValue))
#eval IO.println (repr (default : Lean.Literal))
#eval IO.println (reprArg (default : Lean.Literal))
#eval IO.println (repr (default : Lean.LocalDeclKind))
#eval IO.println (reprArg (default : Lean.LocalDeclKind))
#eval IO.println (repr (default : Lean.MetavarKind))
#eval IO.println (reprArg (default : Lean.MetavarKind))
#eval IO.println (repr (default : Lean.ModuleHeader))
#eval IO.println (reprArg (default : Lean.ModuleHeader))
#eval IO.println (repr (default : Lean.OLeanLevel))
#eval IO.println (reprArg (default : Lean.OLeanLevel))
#eval IO.println (repr (default : Lean.Position))
#eval IO.println (reprArg (default : Lean.Position))
#eval IO.println (repr (default : Lean.ReducibilityStatus))
#eval IO.println (reprArg (default : Lean.ReducibilityStatus))
#eval IO.println (repr (default : Lean.TraceResult))
#eval IO.println (reprArg (default : Lean.TraceResult))
#eval IO.println (repr (default : Lean.Lsp.CompletionItemKind))
#eval IO.println (reprArg (default : Lean.Lsp.CompletionItemKind))
#eval IO.println (repr (default : Lean.Lsp.CompletionItemTag))
#eval IO.println (reprArg (default : Lean.Lsp.CompletionItemTag))
#eval IO.println (repr (default : Lean.Lsp.LineRange))
#eval IO.println (reprArg (default : Lean.Lsp.LineRange))
#eval IO.println (repr (default : Lean.Lsp.Position))
#eval IO.println (reprArg (default : Lean.Lsp.Position))
#eval IO.println (repr (default : Lean.Lsp.Range))
#eval IO.println (reprArg (default : Lean.Lsp.Range))
#eval IO.println (repr (default : Lean.Meta.Grind.EMatchTheoremKind))
#eval IO.println (reprArg (default : Lean.Meta.Grind.EMatchTheoremKind))
#eval IO.println (repr (default : Lean.Util.ParamMinimizer.Status))
#eval IO.println (reprArg (default : Lean.Util.ParamMinimizer.Status))
