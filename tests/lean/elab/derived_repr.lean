import Lean
open Lean

/-!
spec 002 FR17: derived `Repr` instances from lean-derive's Rust derive macros: each type's default
value printed at precedence 0 and as an argument (`reprArg`).
-/

deriving instance Inhabited for Lean.Cadical.Status
deriving instance Inhabited for Lean.Cadical.Internal.Status
deriving instance Inhabited for Lean.Compiler.LCNF.FloatLetIn.Decision
deriving instance Inhabited for Lean.Compiler.LCNF.CtorInfo
deriving instance Inhabited for Lean.Compiler.LCNF.SpecParamInfo
deriving instance Inhabited for Lean.Compiler.LCNF.TrivialStructureInfo
deriving instance Inhabited for Lean.Compiler.LCNF.Simp.FunDeclInfo
deriving instance Inhabited for Lean.Diff.Action
deriving instance Inhabited for Lean.Doc.Data.Option
deriving instance Inhabited for Lean.Doc.DeferredCheckSite
deriving instance Inhabited for Lean.Doc.MathMode
deriving instance Inhabited for Lean.Doc.SuggestionMode
deriving instance Inhabited for Lean.Doc.Parser.BlockCtxt
deriving instance Inhabited for Lean.Doc.Parser.OrderedListType
deriving instance Inhabited for Lean.Doc.Parser.UnorderedListType
deriving instance Inhabited for Lean.Elab.Command.Structure.StructFieldKind
deriving instance Inhabited for Lean.Elab.ComputeKind
deriving instance Inhabited for Lean.Elab.DocElabKind
deriving instance Inhabited for Lean.Elab.FixedParamPerms
deriving instance Inhabited for Lean.Elab.Structural.IndGroupInfo
deriving instance Inhabited for Lean.Elab.Term.PostponeBehavior
deriving instance Inhabited for Lean.Elab.WF.GuessLex.GuessLexRel
deriving instance Inhabited for Lean.AuxParentProjectionInfo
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
deriving instance Inhabited for Lean.ProjectionFunctionInfo
deriving instance Inhabited for Lean.ReducibilityStatus
deriving instance Inhabited for Lean.TraceResult
deriving instance Inhabited for Lean.IR.CtorInfo
deriving instance Inhabited for Lean.IR.IRType
deriving instance Inhabited for Lean.Lsp.CompletionItemKind
deriving instance Inhabited for Lean.Lsp.CompletionItemTag
deriving instance Inhabited for Lean.Lsp.LineRange
deriving instance Inhabited for Lean.Lsp.Position
deriving instance Inhabited for Lean.Lsp.Range
deriving instance Inhabited for Lean.Meta.Grind.CheckResult
deriving instance Inhabited for Lean.Meta.Grind.EMatchTheoremKind
deriving instance Inhabited for Lean.Meta.Grind.GenPatternInfo
deriving instance Inhabited for Lean.Meta.Grind.SplitStatus
deriving instance Inhabited for Lean.Meta.Grind.NormalizePattern.PatternArgKind
deriving instance Inhabited for Lean.Meta.CoeFnInfo
deriving instance Inhabited for Lean.Meta.CoeFnType
deriving instance Inhabited for Lean.Meta.CongrArgKind
deriving instance Inhabited for Lean.Meta.CustomEliminator
deriving instance Inhabited for Lean.Meta.ElimAltInfo
deriving instance Inhabited for Lean.Meta.FunIndInfo
deriving instance Inhabited for Lean.Meta.FunIndParamKind
deriving instance Inhabited for Lean.Meta.ProjReductionKind
deriving instance Inhabited for Lean.Meta.SimpCongrTheorem
deriving instance Inhabited for Lean.Meta.Match.AltParamInfo
deriving instance Inhabited for Lean.Meta.NormCast.Label
deriving instance Inhabited for Lean.Meta.Tactic.Cbv.CbvSimprocPhase
deriving instance Inhabited for Lean.Parser.LeadingIdentBehavior
deriving instance Inhabited for Lean.Util.ParamMinimizer.Status

#eval IO.println (repr (default : Lean.Cadical.Status))
#eval IO.println (reprArg (default : Lean.Cadical.Status))
#eval IO.println (repr (default : Lean.Cadical.Internal.Status))
#eval IO.println (reprArg (default : Lean.Cadical.Internal.Status))
#eval IO.println (repr (default : Lean.Compiler.LCNF.FloatLetIn.Decision))
#eval IO.println (reprArg (default : Lean.Compiler.LCNF.FloatLetIn.Decision))
#eval IO.println (repr (default : Lean.Compiler.LCNF.CtorInfo))
#eval IO.println (reprArg (default : Lean.Compiler.LCNF.CtorInfo))
#eval IO.println (repr (default : Lean.Compiler.LCNF.SpecParamInfo))
#eval IO.println (reprArg (default : Lean.Compiler.LCNF.SpecParamInfo))
#eval IO.println (repr (default : Lean.Compiler.LCNF.TrivialStructureInfo))
#eval IO.println (reprArg (default : Lean.Compiler.LCNF.TrivialStructureInfo))
#eval IO.println (repr (default : Lean.Compiler.LCNF.Simp.FunDeclInfo))
#eval IO.println (reprArg (default : Lean.Compiler.LCNF.Simp.FunDeclInfo))
#eval IO.println (repr (default : Lean.Diff.Action))
#eval IO.println (reprArg (default : Lean.Diff.Action))
#eval IO.println (repr (default : Lean.Doc.Data.Option))
#eval IO.println (reprArg (default : Lean.Doc.Data.Option))
#eval IO.println (repr (default : Lean.Doc.DeferredCheckSite))
#eval IO.println (reprArg (default : Lean.Doc.DeferredCheckSite))
#eval IO.println (repr (default : Lean.Doc.MathMode))
#eval IO.println (reprArg (default : Lean.Doc.MathMode))
#eval IO.println (repr (default : Lean.Doc.SuggestionMode))
#eval IO.println (reprArg (default : Lean.Doc.SuggestionMode))
#eval IO.println (repr (default : Lean.Doc.Parser.BlockCtxt))
#eval IO.println (reprArg (default : Lean.Doc.Parser.BlockCtxt))
#eval IO.println (repr (default : Lean.Doc.Parser.OrderedListType))
#eval IO.println (reprArg (default : Lean.Doc.Parser.OrderedListType))
#eval IO.println (repr (default : Lean.Doc.Parser.UnorderedListType))
#eval IO.println (reprArg (default : Lean.Doc.Parser.UnorderedListType))
#eval IO.println (repr (default : Lean.Elab.Command.Structure.StructFieldKind))
#eval IO.println (reprArg (default : Lean.Elab.Command.Structure.StructFieldKind))
#eval IO.println (repr (default : Lean.Elab.ComputeKind))
#eval IO.println (reprArg (default : Lean.Elab.ComputeKind))
#eval IO.println (repr (default : Lean.Elab.DocElabKind))
#eval IO.println (reprArg (default : Lean.Elab.DocElabKind))
#eval IO.println (repr (default : Lean.Elab.FixedParamPerms))
#eval IO.println (reprArg (default : Lean.Elab.FixedParamPerms))
#eval IO.println (repr (default : Lean.Elab.Structural.IndGroupInfo))
#eval IO.println (reprArg (default : Lean.Elab.Structural.IndGroupInfo))
#eval IO.println (repr (default : Lean.Elab.Term.PostponeBehavior))
#eval IO.println (reprArg (default : Lean.Elab.Term.PostponeBehavior))
#eval IO.println (repr (default : Lean.Elab.WF.GuessLex.GuessLexRel))
#eval IO.println (reprArg (default : Lean.Elab.WF.GuessLex.GuessLexRel))
#eval IO.println (repr (default : Lean.AuxParentProjectionInfo))
#eval IO.println (reprArg (default : Lean.AuxParentProjectionInfo))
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
#eval IO.println (repr (default : Lean.ProjectionFunctionInfo))
#eval IO.println (reprArg (default : Lean.ProjectionFunctionInfo))
#eval IO.println (repr (default : Lean.ReducibilityStatus))
#eval IO.println (reprArg (default : Lean.ReducibilityStatus))
#eval IO.println (repr (default : Lean.TraceResult))
#eval IO.println (reprArg (default : Lean.TraceResult))
#eval IO.println (repr (default : Lean.IR.CtorInfo))
#eval IO.println (reprArg (default : Lean.IR.CtorInfo))
#eval IO.println (repr (default : Lean.IR.IRType))
#eval IO.println (reprArg (default : Lean.IR.IRType))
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
#eval IO.println (repr (default : Lean.Meta.Grind.CheckResult))
#eval IO.println (reprArg (default : Lean.Meta.Grind.CheckResult))
#eval IO.println (repr (default : Lean.Meta.Grind.EMatchTheoremKind))
#eval IO.println (reprArg (default : Lean.Meta.Grind.EMatchTheoremKind))
#eval IO.println (repr (default : Lean.Meta.Grind.GenPatternInfo))
#eval IO.println (reprArg (default : Lean.Meta.Grind.GenPatternInfo))
#eval IO.println (repr (default : Lean.Meta.Grind.SplitStatus))
#eval IO.println (reprArg (default : Lean.Meta.Grind.SplitStatus))
#eval IO.println (repr (default : Lean.Meta.Grind.NormalizePattern.PatternArgKind))
#eval IO.println (reprArg (default : Lean.Meta.Grind.NormalizePattern.PatternArgKind))
#eval IO.println (repr (default : Lean.Meta.CoeFnInfo))
#eval IO.println (reprArg (default : Lean.Meta.CoeFnInfo))
#eval IO.println (repr (default : Lean.Meta.CoeFnType))
#eval IO.println (reprArg (default : Lean.Meta.CoeFnType))
#eval IO.println (repr (default : Lean.Meta.CongrArgKind))
#eval IO.println (reprArg (default : Lean.Meta.CongrArgKind))
#eval IO.println (repr (default : Lean.Meta.CustomEliminator))
#eval IO.println (reprArg (default : Lean.Meta.CustomEliminator))
#eval IO.println (repr (default : Lean.Meta.ElimAltInfo))
#eval IO.println (reprArg (default : Lean.Meta.ElimAltInfo))
#eval IO.println (repr (default : Lean.Meta.FunIndInfo))
#eval IO.println (reprArg (default : Lean.Meta.FunIndInfo))
#eval IO.println (repr (default : Lean.Meta.FunIndParamKind))
#eval IO.println (reprArg (default : Lean.Meta.FunIndParamKind))
#eval IO.println (repr (default : Lean.Meta.ProjReductionKind))
#eval IO.println (reprArg (default : Lean.Meta.ProjReductionKind))
#eval IO.println (repr (default : Lean.Meta.SimpCongrTheorem))
#eval IO.println (reprArg (default : Lean.Meta.SimpCongrTheorem))
#eval IO.println (repr (default : Lean.Meta.Match.AltParamInfo))
#eval IO.println (reprArg (default : Lean.Meta.Match.AltParamInfo))
#eval IO.println (repr (default : Lean.Meta.NormCast.Label))
#eval IO.println (reprArg (default : Lean.Meta.NormCast.Label))
#eval IO.println (repr (default : Lean.Meta.Tactic.Cbv.CbvSimprocPhase))
#eval IO.println (reprArg (default : Lean.Meta.Tactic.Cbv.CbvSimprocPhase))
#eval IO.println (repr (default : Lean.Parser.LeadingIdentBehavior))
#eval IO.println (reprArg (default : Lean.Parser.LeadingIdentBehavior))
#eval IO.println (repr (default : Lean.Util.ParamMinimizer.Status))
#eval IO.println (reprArg (default : Lean.Util.ParamMinimizer.Status))
