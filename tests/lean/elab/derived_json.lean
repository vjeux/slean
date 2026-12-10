import Lean
open Lean

/-!
spec 002 FR17: the instances Lean's deriving handlers generate come from lean-derive's Rust derive
macros. Each type with a derived `ToJson` shows the JSON of a default value, and each with derived
`ToJson` and `FromJson` decodes that JSON and four malformed values (`null`, `{}`, a string, an
unknown property), printing the value's JSON again or the error text.
-/

deriving instance Inhabited for Lean.ErrorExplanation.Metadata
deriving instance Inhabited for Lean.Firefox.Category
deriving instance Inhabited for Lean.Firefox.FrameTable
deriving instance Inhabited for Lean.Firefox.FuncTable
deriving instance Inhabited for Lean.Firefox.RawMarkerTable
deriving instance Inhabited for Lean.Firefox.ResourceTable
deriving instance Inhabited for Lean.Firefox.SampleUnits
deriving instance Inhabited for Lean.Firefox.StackTable
deriving instance Inhabited for Lean.Import
deriving instance Inhabited for Lean.JsonRpc.MessageDirection
deriving instance Inhabited for Lean.JsonRpc.MessageKind
deriving instance Inhabited for Lean.Linter.CodeQuality.Source
deriving instance Inhabited for Lean.Lsp.ChangeAnnotation
deriving instance Inhabited for Lean.Lsp.ClientInfo
deriving instance Inhabited for Lean.Lsp.CodeActionOptions
deriving instance Inhabited for Lean.Lsp.Command
deriving instance Inhabited for Lean.Lsp.CompletionOptions
deriving instance Inhabited for Lean.Lsp.CreateFile
deriving instance Inhabited for Lean.Lsp.CreateFile.Options
deriving instance Inhabited for Lean.Lsp.DeleteFile
deriving instance Inhabited for Lean.Lsp.DeleteFile.Options
deriving instance Inhabited for Lean.Lsp.DependencyBuildMode
deriving instance Inhabited for Lean.Lsp.DiagnosticRelatedInformation
deriving instance Inhabited for Lean.Lsp.DocumentFilter
deriving instance Inhabited for Lean.Lsp.FileSystemWatcher
deriving instance Inhabited for Lean.Lsp.HighlightMatchesOptions
deriving instance Inhabited for Lean.Lsp.InlayHintOptions
deriving instance Inhabited for Lean.Lsp.InsertReplaceEdit
deriving instance Inhabited for Lean.Lsp.LeanClientCapabilities
deriving instance Inhabited for Lean.Lsp.LeanDeclIdent
deriving instance Inhabited for Lean.Lsp.LeanIdentifier
deriving instance Inhabited for Lean.Lsp.LeanImportKind
deriving instance Inhabited for Lean.Lsp.LeanImportMetaKind
deriving instance Inhabited for Lean.Lsp.LeanLocationLink
deriving instance Inhabited for Lean.Lsp.LeanModule
deriving instance Inhabited for Lean.Lsp.LeanModuleQuery
deriving instance Inhabited for Lean.Lsp.LeanServerCapabilities
deriving instance Inhabited for Lean.Lsp.LineRange
deriving instance Inhabited for Lean.Lsp.Location
deriving instance Inhabited for Lean.Lsp.LocationLink
deriving instance Inhabited for Lean.Lsp.ModuleHierarchyOptions
deriving instance Inhabited for Lean.Lsp.OpenNamespace
deriving instance Inhabited for Lean.Lsp.PlainGoal
deriving instance Inhabited for Lean.Lsp.PlainTermGoal
deriving instance Inhabited for Lean.Lsp.Position
deriving instance Inhabited for Lean.Lsp.Range
deriving instance Inhabited for Lean.Lsp.RefIdent.RefIdentJsonRepr
deriving instance Inhabited for Lean.Lsp.Registration
deriving instance Inhabited for Lean.Lsp.RenameFile
deriving instance Inhabited for Lean.Lsp.RpcKeepAliveParams
deriving instance Inhabited for Lean.Lsp.RpcOptions
deriving instance Inhabited for Lean.Lsp.RpcReleaseParams
deriving instance Inhabited for Lean.Lsp.RpcWireFormat
deriving instance Inhabited for Lean.Lsp.SemanticTokenModifier
deriving instance Inhabited for Lean.Lsp.SemanticTokens
deriving instance Inhabited for Lean.Lsp.SemanticTokensLegend
deriving instance Inhabited for Lean.Lsp.SemanticTokensOptions
deriving instance Inhabited for Lean.Lsp.SemanticTokenType
deriving instance Inhabited for Lean.Lsp.ServerInfo
deriving instance Inhabited for Lean.Lsp.SignatureHelpOptions
deriving instance Inhabited for Lean.Lsp.TextDocumentItem
deriving instance Inhabited for Lean.Lsp.VersionedTextDocumentIdentifier
deriving instance Inhabited for Lean.Lsp.WaitForDiagnosticsParams
deriving instance Inhabited for Lean.Lsp.WaitForILeans
deriving instance Inhabited for Lean.Lsp.WaitForILeansParams
deriving instance Inhabited for Lean.Lsp.WorkDoneProgressBegin
deriving instance Inhabited for Lean.Lsp.WorkDoneProgressEnd
deriving instance Inhabited for Lean.Lsp.WorkDoneProgressReport
deriving instance Inhabited for Lean.Lsp.WorkspaceFolder
deriving instance Inhabited for Lean.MessageSeverity
deriving instance Inhabited for Lean.ModuleArtifacts
deriving instance Inhabited for Lean.ModuleHeader
deriving instance Inhabited for Lean.Plugin
deriving instance Inhabited for Lean.Position
deriving instance Inhabited for Lean.Server.FileWorker.AbsoluteLspSemanticToken
deriving instance Inhabited for Lean.Server.GoToKind
deriving instance Inhabited for Lean.Server.Test.Runner.Client.GetGoToLocationParams
deriving instance Inhabited for Lean.Server.Test.Runner.Client.HighlightedSubexprInfo
deriving instance Inhabited for Lean.Server.Test.Runner.Client.SubexprInfo
deriving instance Inhabited for Lean.Server.Test.Runner.Client.WidgetInstance
deriving instance Inhabited for Lean.Server.Watchdog.CallHierarchyItemData
deriving instance Inhabited for Lean.SubExpr.GoalLocation
deriving instance Inhabited for Lean.SubExpr.GoalsLocation
deriving instance Inhabited for Lean.Widget.DiffTag
deriving instance Inhabited for Lean.Widget.GetWidgetSourceParams
deriving instance Inhabited for Lean.Widget.UserWidgetDefinition

#eval toJson (default : Lean.ErrorExplanation.Metadata)
#eval toJson (default : Lean.Firefox.Category)
#eval toJson (default : Lean.Firefox.FrameTable)
#eval toJson (default : Lean.Firefox.FuncTable)
#eval toJson (default : Lean.Firefox.RawMarkerTable)
#eval toJson (default : Lean.Firefox.ResourceTable)
#eval toJson (default : Lean.Firefox.SampleUnits)
#eval toJson (default : Lean.Firefox.StackTable)
#eval toJson (default : Lean.Import)
#eval toJson (default : Lean.JsonRpc.MessageDirection)
#eval toJson (default : Lean.JsonRpc.MessageKind)
#eval toJson (default : Lean.Linter.CodeQuality.Source)
#eval toJson (default : Lean.Lsp.ChangeAnnotation)
#eval toJson (default : Lean.Lsp.ClientInfo)
#eval toJson (default : Lean.Lsp.CodeActionOptions)
#eval toJson (default : Lean.Lsp.Command)
#eval toJson (default : Lean.Lsp.CompletionOptions)
#eval toJson (default : Lean.Lsp.CreateFile)
#eval toJson (default : Lean.Lsp.CreateFile.Options)
#eval toJson (default : Lean.Lsp.DeleteFile)
#eval toJson (default : Lean.Lsp.DeleteFile.Options)
#eval toJson (default : Lean.Lsp.DependencyBuildMode)
#eval toJson (default : Lean.Lsp.DiagnosticRelatedInformation)
#eval toJson (default : Lean.Lsp.DocumentFilter)
#eval toJson (default : Lean.Lsp.FileSystemWatcher)
#eval toJson (default : Lean.Lsp.HighlightMatchesOptions)
#eval toJson (default : Lean.Lsp.InlayHintOptions)
#eval toJson (default : Lean.Lsp.InsertReplaceEdit)
#eval toJson (default : Lean.Lsp.LeanClientCapabilities)
#eval toJson (default : Lean.Lsp.LeanDeclIdent)
#eval toJson (default : Lean.Lsp.LeanIdentifier)
#eval toJson (default : Lean.Lsp.LeanImportKind)
#eval toJson (default : Lean.Lsp.LeanImportMetaKind)
#eval toJson (default : Lean.Lsp.LeanLocationLink)
#eval toJson (default : Lean.Lsp.LeanModule)
#eval toJson (default : Lean.Lsp.LeanModuleQuery)
#eval toJson (default : Lean.Lsp.LeanServerCapabilities)
#eval toJson (default : Lean.Lsp.LineRange)
#eval toJson (default : Lean.Lsp.Location)
#eval toJson (default : Lean.Lsp.LocationLink)
#eval toJson (default : Lean.Lsp.ModuleHierarchyOptions)
#eval toJson (default : Lean.Lsp.OpenNamespace)
#eval toJson (default : Lean.Lsp.PlainGoal)
#eval toJson (default : Lean.Lsp.PlainTermGoal)
#eval toJson (default : Lean.Lsp.Position)
#eval toJson (default : Lean.Lsp.Range)
#eval toJson (default : Lean.Lsp.RefIdent.RefIdentJsonRepr)
#eval toJson (default : Lean.Lsp.Registration)
#eval toJson (default : Lean.Lsp.RenameFile)
#eval toJson (default : Lean.Lsp.RpcKeepAliveParams)
#eval toJson (default : Lean.Lsp.RpcOptions)
#eval toJson (default : Lean.Lsp.RpcReleaseParams)
#eval toJson (default : Lean.Lsp.RpcWireFormat)
#eval toJson (default : Lean.Lsp.SemanticTokenModifier)
#eval toJson (default : Lean.Lsp.SemanticTokens)
#eval toJson (default : Lean.Lsp.SemanticTokensLegend)
#eval toJson (default : Lean.Lsp.SemanticTokensOptions)
#eval toJson (default : Lean.Lsp.SemanticTokenType)
#eval toJson (default : Lean.Lsp.ServerInfo)
#eval toJson (default : Lean.Lsp.SignatureHelpOptions)
#eval toJson (default : Lean.Lsp.TextDocumentItem)
#eval toJson (default : Lean.Lsp.VersionedTextDocumentIdentifier)
#eval toJson (default : Lean.Lsp.WaitForDiagnosticsParams)
#eval toJson (default : Lean.Lsp.WaitForILeans)
#eval toJson (default : Lean.Lsp.WaitForILeansParams)
#eval toJson (default : Lean.Lsp.WorkDoneProgressBegin)
#eval toJson (default : Lean.Lsp.WorkDoneProgressEnd)
#eval toJson (default : Lean.Lsp.WorkDoneProgressReport)
#eval toJson (default : Lean.Lsp.WorkspaceFolder)
#eval toJson (default : Lean.MessageSeverity)
#eval toJson (default : Lean.ModuleArtifacts)
#eval toJson (default : Lean.ModuleHeader)
#eval toJson (default : Lean.Plugin)
#eval toJson (default : Lean.Position)
#eval toJson (default : Lean.Server.FileWorker.AbsoluteLspSemanticToken)
#eval toJson (default : Lean.Server.GoToKind)
#eval toJson (default : Lean.Server.Test.Runner.Client.GetGoToLocationParams)
#eval toJson (default : Lean.Server.Test.Runner.Client.HighlightedSubexprInfo)
#eval toJson (default : Lean.Server.Test.Runner.Client.SubexprInfo)
#eval toJson (default : Lean.Server.Test.Runner.Client.WidgetInstance)
#eval toJson (default : Lean.Server.Watchdog.CallHierarchyItemData)
#eval toJson (default : Lean.SubExpr.GoalLocation)
#eval toJson (default : Lean.SubExpr.GoalsLocation)
#eval toJson (default : Lean.Widget.DiffTag)
#eval toJson (default : Lean.Widget.GetWidgetSourceParams)
#eval toJson (default : Lean.Widget.UserWidgetDefinition)
#eval match (fromJson? (toJson (default : Lean.ErrorExplanation.Metadata)) : Except String Lean.ErrorExplanation.Metadata) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.ErrorExplanation.Metadata) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.ErrorExplanation.Metadata) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.ErrorExplanation.Metadata) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.ErrorExplanation.Metadata) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Firefox.Category)) : Except String Lean.Firefox.Category) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Firefox.Category) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Firefox.Category) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Firefox.Category) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Firefox.Category) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Firefox.FrameTable)) : Except String Lean.Firefox.FrameTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Firefox.FrameTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Firefox.FrameTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Firefox.FrameTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Firefox.FrameTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Firefox.FuncTable)) : Except String Lean.Firefox.FuncTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Firefox.FuncTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Firefox.FuncTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Firefox.FuncTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Firefox.FuncTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Firefox.RawMarkerTable)) : Except String Lean.Firefox.RawMarkerTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Firefox.RawMarkerTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Firefox.RawMarkerTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Firefox.RawMarkerTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Firefox.RawMarkerTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Firefox.ResourceTable)) : Except String Lean.Firefox.ResourceTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Firefox.ResourceTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Firefox.ResourceTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Firefox.ResourceTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Firefox.ResourceTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Firefox.SampleUnits)) : Except String Lean.Firefox.SampleUnits) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Firefox.SampleUnits) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Firefox.SampleUnits) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Firefox.SampleUnits) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Firefox.SampleUnits) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Firefox.StackTable)) : Except String Lean.Firefox.StackTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Firefox.StackTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Firefox.StackTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Firefox.StackTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Firefox.StackTable) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Import)) : Except String Lean.Import) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Import) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Import) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Import) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Import) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.JsonRpc.MessageDirection)) : Except String Lean.JsonRpc.MessageDirection) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.JsonRpc.MessageDirection) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.JsonRpc.MessageDirection) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.JsonRpc.MessageDirection) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.JsonRpc.MessageDirection) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.JsonRpc.MessageKind)) : Except String Lean.JsonRpc.MessageKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.JsonRpc.MessageKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.JsonRpc.MessageKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.JsonRpc.MessageKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.JsonRpc.MessageKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.ChangeAnnotation)) : Except String Lean.Lsp.ChangeAnnotation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.ChangeAnnotation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.ChangeAnnotation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.ChangeAnnotation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.ChangeAnnotation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.ClientInfo)) : Except String Lean.Lsp.ClientInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.ClientInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.ClientInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.ClientInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.ClientInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.CodeActionOptions)) : Except String Lean.Lsp.CodeActionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.CodeActionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.CodeActionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.CodeActionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.CodeActionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.Command)) : Except String Lean.Lsp.Command) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.Command) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.Command) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.Command) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.Command) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.CompletionOptions)) : Except String Lean.Lsp.CompletionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.CompletionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.CompletionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.CompletionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.CompletionOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.CreateFile)) : Except String Lean.Lsp.CreateFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.CreateFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.CreateFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.CreateFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.CreateFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.CreateFile.Options)) : Except String Lean.Lsp.CreateFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.CreateFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.CreateFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.CreateFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.CreateFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.DeleteFile)) : Except String Lean.Lsp.DeleteFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.DeleteFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.DeleteFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.DeleteFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.DeleteFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.DeleteFile.Options)) : Except String Lean.Lsp.DeleteFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.DeleteFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.DeleteFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.DeleteFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.DeleteFile.Options) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.DependencyBuildMode)) : Except String Lean.Lsp.DependencyBuildMode) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.DependencyBuildMode) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.DependencyBuildMode) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.DependencyBuildMode) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.DependencyBuildMode) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.DiagnosticRelatedInformation)) : Except String Lean.Lsp.DiagnosticRelatedInformation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.DiagnosticRelatedInformation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.DiagnosticRelatedInformation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.DiagnosticRelatedInformation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.DiagnosticRelatedInformation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.DocumentFilter)) : Except String Lean.Lsp.DocumentFilter) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.DocumentFilter) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.DocumentFilter) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.DocumentFilter) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.DocumentFilter) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.FileSystemWatcher)) : Except String Lean.Lsp.FileSystemWatcher) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.FileSystemWatcher) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.FileSystemWatcher) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.FileSystemWatcher) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.FileSystemWatcher) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.HighlightMatchesOptions)) : Except String Lean.Lsp.HighlightMatchesOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.HighlightMatchesOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.HighlightMatchesOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.HighlightMatchesOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.HighlightMatchesOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.InlayHintOptions)) : Except String Lean.Lsp.InlayHintOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.InlayHintOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.InlayHintOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.InlayHintOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.InlayHintOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.InsertReplaceEdit)) : Except String Lean.Lsp.InsertReplaceEdit) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.InsertReplaceEdit) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.InsertReplaceEdit) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.InsertReplaceEdit) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.InsertReplaceEdit) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.Ipc.ModuleHierarchy) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.Ipc.ModuleHierarchy) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.Ipc.ModuleHierarchy) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.Ipc.ModuleHierarchy) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanClientCapabilities)) : Except String Lean.Lsp.LeanClientCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanClientCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanClientCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanClientCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanClientCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanDeclIdent)) : Except String Lean.Lsp.LeanDeclIdent) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanDeclIdent) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanDeclIdent) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanDeclIdent) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanDeclIdent) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanIdentifier)) : Except String Lean.Lsp.LeanIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanImport) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanImport) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanImport) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanImport) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanImportKind)) : Except String Lean.Lsp.LeanImportKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanImportKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanImportKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanImportKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanImportKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanImportMetaKind)) : Except String Lean.Lsp.LeanImportMetaKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanImportMetaKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanImportMetaKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanImportMetaKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanImportMetaKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanLocationLink)) : Except String Lean.Lsp.LeanLocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanLocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanLocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanLocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanLocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanModule)) : Except String Lean.Lsp.LeanModule) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanModule) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanModule) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanModule) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanModule) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanModuleQuery)) : Except String Lean.Lsp.LeanModuleQuery) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanModuleQuery) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanModuleQuery) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanModuleQuery) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanModuleQuery) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LeanServerCapabilities)) : Except String Lean.Lsp.LeanServerCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LeanServerCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LeanServerCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LeanServerCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LeanServerCapabilities) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LineRange)) : Except String Lean.Lsp.LineRange) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LineRange) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LineRange) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LineRange) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LineRange) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.Location)) : Except String Lean.Lsp.Location) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.Location) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.Location) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.Location) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.Location) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.LocationLink)) : Except String Lean.Lsp.LocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.LocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.LocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.LocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.LocationLink) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.ModuleHierarchyOptions)) : Except String Lean.Lsp.ModuleHierarchyOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.ModuleHierarchyOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.ModuleHierarchyOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.ModuleHierarchyOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.ModuleHierarchyOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.OpenNamespace)) : Except String Lean.Lsp.OpenNamespace) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.OpenNamespace) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.OpenNamespace) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.OpenNamespace) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.OpenNamespace) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.PlainGoal)) : Except String Lean.Lsp.PlainGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.PlainGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.PlainGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.PlainGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.PlainGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.PlainTermGoal)) : Except String Lean.Lsp.PlainTermGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.PlainTermGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.PlainTermGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.PlainTermGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.PlainTermGoal) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.Position)) : Except String Lean.Lsp.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.Range)) : Except String Lean.Lsp.Range) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.Range) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.Range) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.Range) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.Range) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.RefIdent.RefIdentJsonRepr)) : Except String Lean.Lsp.RefIdent.RefIdentJsonRepr) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.RefIdent.RefIdentJsonRepr) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.RefIdent.RefIdentJsonRepr) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.RefIdent.RefIdentJsonRepr) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.RefIdent.RefIdentJsonRepr) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.Registration)) : Except String Lean.Lsp.Registration) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.Registration) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.Registration) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.Registration) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.Registration) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.RenameFile)) : Except String Lean.Lsp.RenameFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.RenameFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.RenameFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.RenameFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.RenameFile) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.RpcKeepAliveParams)) : Except String Lean.Lsp.RpcKeepAliveParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.RpcKeepAliveParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.RpcKeepAliveParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.RpcKeepAliveParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.RpcKeepAliveParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.RpcOptions)) : Except String Lean.Lsp.RpcOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.RpcOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.RpcOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.RpcOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.RpcOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.RpcReleaseParams)) : Except String Lean.Lsp.RpcReleaseParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.RpcReleaseParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.RpcReleaseParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.RpcReleaseParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.RpcReleaseParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.RpcWireFormat)) : Except String Lean.Lsp.RpcWireFormat) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.RpcWireFormat) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.RpcWireFormat) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.RpcWireFormat) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.RpcWireFormat) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.SemanticTokenModifier)) : Except String Lean.Lsp.SemanticTokenModifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.SemanticTokenModifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.SemanticTokenModifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.SemanticTokenModifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.SemanticTokenModifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.SemanticTokens)) : Except String Lean.Lsp.SemanticTokens) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.SemanticTokens) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.SemanticTokens) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.SemanticTokens) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.SemanticTokens) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.SemanticTokensLegend)) : Except String Lean.Lsp.SemanticTokensLegend) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.SemanticTokensLegend) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.SemanticTokensLegend) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.SemanticTokensLegend) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.SemanticTokensLegend) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.SemanticTokensOptions)) : Except String Lean.Lsp.SemanticTokensOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.SemanticTokensOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.SemanticTokensOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.SemanticTokensOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.SemanticTokensOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.SemanticTokenType)) : Except String Lean.Lsp.SemanticTokenType) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.SemanticTokenType) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.SemanticTokenType) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.SemanticTokenType) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.SemanticTokenType) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.ServerInfo)) : Except String Lean.Lsp.ServerInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.ServerInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.ServerInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.ServerInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.ServerInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.SignatureHelpOptions)) : Except String Lean.Lsp.SignatureHelpOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.SignatureHelpOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.SignatureHelpOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.SignatureHelpOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.SignatureHelpOptions) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.TextDocumentItem)) : Except String Lean.Lsp.TextDocumentItem) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.TextDocumentItem) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.TextDocumentItem) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.TextDocumentItem) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.TextDocumentItem) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.VersionedTextDocumentIdentifier)) : Except String Lean.Lsp.VersionedTextDocumentIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.VersionedTextDocumentIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.VersionedTextDocumentIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.VersionedTextDocumentIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.VersionedTextDocumentIdentifier) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.WaitForDiagnosticsParams)) : Except String Lean.Lsp.WaitForDiagnosticsParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.WaitForDiagnosticsParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.WaitForDiagnosticsParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.WaitForDiagnosticsParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.WaitForDiagnosticsParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.WaitForILeans)) : Except String Lean.Lsp.WaitForILeans) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.WaitForILeans) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.WaitForILeans) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.WaitForILeans) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.WaitForILeans) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.WaitForILeansParams)) : Except String Lean.Lsp.WaitForILeansParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.WaitForILeansParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.WaitForILeansParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.WaitForILeansParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.WaitForILeansParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Lsp.WorkspaceFolder)) : Except String Lean.Lsp.WorkspaceFolder) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Lsp.WorkspaceFolder) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Lsp.WorkspaceFolder) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Lsp.WorkspaceFolder) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Lsp.WorkspaceFolder) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.MessageSeverity)) : Except String Lean.MessageSeverity) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.MessageSeverity) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.MessageSeverity) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.MessageSeverity) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.MessageSeverity) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.ModuleArtifacts)) : Except String Lean.ModuleArtifacts) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.ModuleArtifacts) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.ModuleArtifacts) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.ModuleArtifacts) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.ModuleArtifacts) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.ModuleHeader)) : Except String Lean.ModuleHeader) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.ModuleHeader) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.ModuleHeader) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.ModuleHeader) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.ModuleHeader) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Position)) : Except String Lean.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Position) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Server.FileWorker.AbsoluteLspSemanticToken)) : Except String Lean.Server.FileWorker.AbsoluteLspSemanticToken) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Server.FileWorker.AbsoluteLspSemanticToken) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Server.FileWorker.AbsoluteLspSemanticToken) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Server.FileWorker.AbsoluteLspSemanticToken) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Server.FileWorker.AbsoluteLspSemanticToken) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Server.GoToKind)) : Except String Lean.Server.GoToKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Server.GoToKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Server.GoToKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Server.GoToKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Server.GoToKind) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Server.Test.Runner.Client.GetGoToLocationParams)) : Except String Lean.Server.Test.Runner.Client.GetGoToLocationParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Server.Test.Runner.Client.GetGoToLocationParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Server.Test.Runner.Client.GetGoToLocationParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Server.Test.Runner.Client.GetGoToLocationParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Server.Test.Runner.Client.GetGoToLocationParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Server.Test.Runner.Client.HighlightedSubexprInfo)) : Except String Lean.Server.Test.Runner.Client.HighlightedSubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Server.Test.Runner.Client.HighlightedSubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Server.Test.Runner.Client.HighlightedSubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Server.Test.Runner.Client.HighlightedSubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Server.Test.Runner.Client.HighlightedSubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Server.Test.Runner.Client.SubexprInfo)) : Except String Lean.Server.Test.Runner.Client.SubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Server.Test.Runner.Client.SubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Server.Test.Runner.Client.SubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Server.Test.Runner.Client.SubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Server.Test.Runner.Client.SubexprInfo) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Server.Test.Runner.Client.WidgetInstance)) : Except String Lean.Server.Test.Runner.Client.WidgetInstance) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Server.Test.Runner.Client.WidgetInstance) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Server.Test.Runner.Client.WidgetInstance) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Server.Test.Runner.Client.WidgetInstance) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Server.Test.Runner.Client.WidgetInstance) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Server.Watchdog.CallHierarchyItemData)) : Except String Lean.Server.Watchdog.CallHierarchyItemData) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Server.Watchdog.CallHierarchyItemData) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Server.Watchdog.CallHierarchyItemData) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Server.Watchdog.CallHierarchyItemData) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Server.Watchdog.CallHierarchyItemData) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.SubExpr.GoalLocation)) : Except String Lean.SubExpr.GoalLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.SubExpr.GoalLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.SubExpr.GoalLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.SubExpr.GoalLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.SubExpr.GoalLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.SubExpr.GoalsLocation)) : Except String Lean.SubExpr.GoalsLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.SubExpr.GoalsLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.SubExpr.GoalsLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.SubExpr.GoalsLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.SubExpr.GoalsLocation) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Widget.DiffTag)) : Except String Lean.Widget.DiffTag) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Widget.DiffTag) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Widget.DiffTag) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Widget.DiffTag) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Widget.DiffTag) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Widget.GetWidgetSourceParams)) : Except String Lean.Widget.GetWidgetSourceParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Widget.GetWidgetSourceParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Widget.GetWidgetSourceParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Widget.GetWidgetSourceParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Widget.GetWidgetSourceParams) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (toJson (default : Lean.Widget.UserWidgetDefinition)) : Except String Lean.Widget.UserWidgetDefinition) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? Json.null : Except String Lean.Widget.UserWidgetDefinition) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj []) : Except String Lean.Widget.UserWidgetDefinition) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.str "nope") : Except String Lean.Widget.UserWidgetDefinition) with | .ok v => toString (toJson v) | .error e => e
#eval match (fromJson? (Json.mkObj [("nope", Json.null)]) : Except String Lean.Widget.UserWidgetDefinition) with | .ok v => toString (toJson v) | .error e => e
