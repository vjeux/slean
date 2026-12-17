//! Who ports which Lean modules (PLAN.md, "The Rust port"): the owner of a module, for the oracle's
//! and perf's porting rates and tactic-prof's report.

/// Who ports what (PLAN.md, "The Rust port"): the first matching module-name prefix wins.
/// `Init` and `Std` by slean-init's lanes (spec 002 FR29), core_data's (frontend) by default.
const OWNERS: &[(&str, &str)] = &[
    ("Init.System", "runtime"),
    ("Init.Dynamic", "runtime"),
    ("Std.Internal", "runtime"),
    ("Std.Sync", "runtime"),
    ("Std.Time", "runtime"),
    ("Init.Data.Nat", "perf-kernel"),
    ("Init.Data.Int", "perf-kernel"),
    ("Init.Data.Fin", "perf-kernel"),
    ("Init.Data.UInt", "perf-kernel"),
    ("Init.Data.SInt", "perf-kernel"),
    ("Init.Data.BitVec", "perf-kernel"),
    ("Init.Data.Rat", "perf-kernel"),
    ("Init.Data.Float", "perf-kernel"),
    ("Init.Tactics", "tactics"),
    ("Init.Omega", "tactics"),
    ("Init.Grind", "tactics"),
    ("Init.Simproc", "tactics"),
    ("Std.Tactic.Do", "tactics"),
    ("Std.Sat", "perf-sat"),
    ("Std.Tactic.BVDecide", "perf-sat"),
    ("Init", "frontend"),
    ("Std", "frontend"),
    // Moved from frontend on Dec 10 (frontend's word): to docstring, elab-decl, elab-do and runtime.
    ("Lean.Elab.StructInst", "runtime"),
    // Dec 10 rebalancing (the coordinator): slean-env's hand-written modules are elab-do's
    // (since 05:04, olean/db being on lean-derive only); the Expr/Level/Declaration/LocalContext
    // leftovers, Lean.Data and Lean.Util runtime's (since 01:14); and whole modules handed to
    // the owners nearly done.
    // Dec 12 03:33 (the coordinator): elab-do is done (box released); frontend owns its modules.
    ("Lean.Environment", "frontend"),
    ("Lean.CoreM", "frontend"),
    ("Lean.EnvExtension", "frontend"),
    ("Lean.Attributes", "runtime"),
    ("Lean.KeyedDeclsAttribute", "runtime"),
    ("Lean.ScopedEnvExtension", "runtime"),
    ("Lean.Structure", "elaborator core"),
    ("Lean.MonadEnv", "runtime"),
    ("Lean.Log", "runtime"),
    ("Lean.Message", "elaborator core"),
    ("Lean.ResolveName", "elaborator core"),
    ("Lean.Syntax", "runtime"),
    ("Lean.MetavarContext", "elaborator core"),
    ("Lean.Data.Options", "elaborator core"),
    ("Lean.Data.Position", "elaborator core"),
    ("Lean.Data.RArray", "elaborator core"),
    ("Lean.ToExpr", "elaborator core"),
    ("Lean.Data.Lsp", "runtime"),
    ("Lean.Data.JsonRpc", "runtime"),
    // 12:07 (runtime): Lean.Data.Json and its submodules to elab-decl (JsonRpc stays server's).
    ("Lean.Data.Json", "elaborator core"),
    ("Lean.Expr", "runtime"),
    ("Lean.Level", "elaborator core"),
    ("Lean.Declaration", "elaborator core"),
    ("Lean.LocalContext", "runtime"),
    ("Lean.Shell", "elaborator core"),
    ("Lean.Elab.Coinductive", "elaborator core"),
    ("Lean.Elab.Idbg", "elaborator core"),
    ("Lean.Elab.SyntheticMVars", "tactics"),
    ("Lean.Elab.BuiltinNotation", "tactics"),
    ("Lean.Elab.Calc", "tactics"),
    ("Lean.Meta.Tactic.Simp.BuiltinSimprocs", "tactics"),
    ("Lean.Meta.Tactic.Simp.Simproc", "tactics"),
    ("Lean.Meta.Tactic.Simp.Arith.Int.Basic", "tactics"),
    ("Lean.Compiler.LCNF.Simp.Main", "IR"),
    ("Lean.Compiler.LCNF.Probing", "IR"),
    ("Lean.Compiler.LCNF.Passes", "IR"),
    ("LeanIR", "IR"),
    // 08:00 (the coordinator): tactics hands Split, SplitIf and SolveByElim to tactic-meta;
    // elab-do hands ToExpr, Html.Syntax/Elab, Message, Position, RArray, NameMap.Basic and
    // Options to meta-match (above); kernel perf hands PreDefinition to elab-decl.
    ("Lean.Meta.Tactic.Split", "tactics"),
    ("Lean.Meta.Tactic.SplitIf", "tactics"),
    ("Lean.Elab.Tactic.Split", "tactics"),
    ("Lean.Meta.Tactic.SolveByElim", "tactics"),
    ("Lean.Elab.Tactic.SolveByElim", "tactics"),
    ("Lean.Data.Html.Syntax", "elaborator core"),
    ("Lean.Data.Html.Elab", "elaborator core"),
    ("Lean.Data.NameMap.Basic", "elaborator core"),
    // 09:06 (tactics): Induction, Injection and Unfold to tactic-do.
    ("Lean.Elab.Tactic.Induction", "tactics"),
    ("Lean.Meta.Tactic.Injection", "tactics"),
    ("Lean.Meta.Tactic.Unfold", "tactics"),
    ("Lean.Elab.Tactic.Unfold", "tactics"),
    // 09:07 (elab-do): the forwards of these go to meta-match; elab-do keeps Environment,
    // EnvExtension, CoreM, AddDecl, Attributes, KeyedDeclsAttribute, ScopedEnvExtension,
    // Exception, DeprecatedModule and Util.Path.
    ("Lean.ReducibilityAttrs", "elaborator core"),
    ("Lean.Util.CollectAxioms", "elaborator core"),
    ("Lean.InternalExceptionId", "elaborator core"),
    ("Lean.AddDecl", "frontend"),
    ("Lean.Exception", "frontend"),
    ("Lean.DeprecatedModule", "frontend"),
    ("Lean.Util.Path", "runtime"),
    // 09:08 (runtime): the environment and code-quality linters and DocString.Links to tactic-meta.
    ("Lean.Linter.EnvLinter", "tactics"),
    ("Lean.Linter.CodeQuality", "tactics"),
    ("Lean.Linter.TacticTypeCheck", "tactics"),
    ("Lean.Linter.AmbiguousOpen", "tactics"),
    ("Lean.Linter.Sets", "tactics"),
    ("Lean.Linter.CoreInternal", "tactics"),
    ("Lean.Linter.PersistentLintLog", "tactics"),
    ("Lean.Linter.UnusedVariables", "kernel perf"),
    ("Lean.Linter.List", "kernel perf"),
    ("Lean.Linter.Deprecated", "kernel perf"),
    ("Lean.Linter.Util", "kernel perf"),
    ("Lean.Linter.Builtin", "kernel perf"),
    ("Lean.Linter.Omit", "kernel perf"),
    ("Lean.DocString.Links", "tactics"),
    // 10:06 (runtime): the config-eval derive handlers to docstring.
    ("Lean.Elab.ConfigEval.DeriveEvalConfigItem", "runtime"),
    ("Lean.Elab.ConfigEval.DeriveEvalTerm", "runtime"),
    // 10:06 (tactics, frontend): Deriving.Basic, Deriving.TypeName, Contradiction and Rfl to
    // tactic-meta; frontend's unported Parallel, BuiltinEvalCommand, MatchExpr,
    // ErrorExplanation, ElabRules and StructInstHint to lake-config (the 10:00 rebalance).
    ("Lean.Elab.Deriving.Basic", "tactics"),
    ("Lean.Elab.Deriving.TypeName", "tactics"),
    ("Lean.Meta.Tactic.Contradiction", "tactics"),
    ("Lean.Meta.Tactic.Rfl", "tactics"),
    ("Lean.Elab.Parallel", "IR"),
    ("Lean.Elab.BuiltinEvalCommand", "IR"),
    ("Lean.Elab.MatchExpr", "IR"),
    ("Lean.Elab.ErrorExplanation", "IR"),
    ("Lean.Elab.ElabRules", "IR"),
    ("Lean.Elab.StructInstHint", "IR"),
    // 10:53 (IR, the coordinator's load balancing): 13 LCNF modules to tactic-do.
    ("Lean.Compiler.LCNF.FVarUtil", "IR"),
    ("Lean.Compiler.LCNF.Closure", "IR"),
    ("Lean.Compiler.LCNF.DependsOn", "IR"),
    ("Lean.Compiler.LCNF.Bind", "IR"),
    ("Lean.Compiler.LCNF.Simp.SimpM", "IR"),
    ("Lean.Compiler.LCNF.Simp.DiscrM", "IR"),
    ("Lean.Compiler.LCNF.Simp.InlineCandidate", "IR"),
    ("Lean.Compiler.LCNF.Simp.InlineProj", "IR"),
    ("Lean.Compiler.LCNF.Simp.SimpValue", "IR"),
    ("Lean.Compiler.LCNF.Simp.Used", "IR"),
    ("Lean.Compiler.LCNF.Simp.DefaultAlt", "IR"),
    ("Lean.Compiler.LCNF.Simp.Basic", "IR"),
    ("Lean.Compiler.LCNF.Simp.Config", "IR"),
    // 11:29 (compiler-ir, the coordinator): LLVMBindings to kernel (ExplicitRC below too; its
    // builtin_initialize stays compiler-ir's startup work); 12:06: EmitLLVM to server.
    ("Lean.Compiler.IR.LLVMBindings", "kernel perf"),
    ("Lean.Compiler.IR.EmitLLVM", "runtime"),
    // 12:15 (IR): PassManager, ToDecl and Irrelevant are runtime's modules now.
    ("Lean.Compiler.LCNF.PassManager", "runtime"),
    ("Lean.Compiler.LCNF.ToDecl", "runtime"),
    ("Lean.Compiler.LCNF.Irrelevant", "runtime"),
    // 14:12 (IR, the coordinator): five LCNF passes to tactic-do; runtime's LCNF modules (its
    // batches port them) off IR's rows; 14:13 (elaborator core): LazyDiscrTree to olean/db.
    ("Lean.Compiler.LCNF.ElimDeadBranches", "IR"),
    ("Lean.Compiler.LCNF.JoinPoints", "IR"),
    ("Lean.Compiler.LCNF.FloatLetIn", "IR"),
    ("Lean.Compiler.LCNF.SpecInfo", "IR"),
    ("Lean.Compiler.LCNF.ReduceJpArity", "IR"),
    ("Lean.Compiler.LCNF.DeclHash", "runtime"),
    ("Lean.Compiler.LCNF.ToExpr", "elaborator core"),
    ("Lean.Compiler.LCNF.LiveVars", "runtime"),
    ("Lean.Compiler.LCNF.SplitSCC", "runtime"),
    ("Lean.Compiler.LCNF.PullLetDecls", "IR"),
    ("Lean.Compiler.LCNF.SimpCase", "runtime"),
    ("Lean.Compiler.LCNF.Toposort", "runtime"),
    ("Lean.Compiler.LCNF.InferType", "IR"),
    ("Lean.Compiler.LCNF.CompatibleTypes", "IR"),
    ("Lean.Compiler.LCNF.PrettyPrinter", "elaborator core"),
    ("Lean.Compiler.LCNF.Check", "IR"),
    ("Lean.Compiler.LCNF.Main", "runtime"),
    ("Lean.Meta.LazyDiscrTree", "olean/db"),
    ("Lean.Elab.BuiltinCommand", "runtime"),
    ("Lean.Elab.Declaration", "runtime"),
    ("Lean.Elab.DefView", "runtime"),
    ("Lean.Elab.MutualDef", "elaborator core"),
    ("Lean.Elab.LetRec", "elaborator core"),
    ("Lean.Elab.DeclNameGen", "elaborator core"),
    ("Lean.Elab.GuardMsgs", "elaborator core"),
    ("Lean.Elab.Extra", "elaborator core"),
    ("Lean.Elab.InfoTree.Types", "runtime"),
    ("Lean.Elab.InfoTrees", "frontend"),
    // 19:16 (elab-do, the coordinator's 19:00 rebalance): Lean.Language.Lean (Util, Types),
    // Frontend, Open and SetOption to grind-elab; Quotation (Precheck), Print and Eval to kernel perf.
    ("Lean.Language.Lean", "tactics"),
    ("Lean.Elab.Frontend", "tactics"),
    ("Lean.Elab.Quotation", "kernel perf"),
    ("Lean.Elab.Print", "kernel perf"),
    ("Lean.Elab.Eval", "kernel perf"),
    ("Lean.Elab.Open", "tactics"),
    ("Lean.Elab.SetOption", "tactics"),
    ("Lean.Elab.Syntax", "tactics"),
    ("Lean.Elab.Macro", "tactics"),
    ("Lean.Elab.MacroArgUtil", "tactics"),
    ("Lean.Elab.MacroRules", "tactics"),
    ("Lean.Elab.Mixfix", "tactics"),
    ("Lean.Elab.Notation", "tactics"),
    // 14:12 (runtime): ConfigEval to tactic-meta but Basic (DeriveEval* are docstring's above).
    ("Lean.Elab.ConfigEval.Basic", "elaborator core"),
    ("Lean.Elab.ConfigEval", "tactics"),
    // The coordinator's 11:07 split (Dec 10): PreDefinition is kernel perf's.
    ("Lean.Elab.PreDefinition", "elaborator core"),
    // Moved Dec 9 20:15 (the coordinator, Dec 10): completion, code actions and widgets to
    // elaborator core; the server test harness to meta-match.
    ("Lean.Server.Completion", "elaborator core"),
    ("Lean.Server.CodeActions", "elaborator core"),
    // 16:47 (the coordinator): Lean.Widget (all 9 modules) back to server (the later row).
    ("Lean.Server.Test", "elaborator core"),
    // Dec 9, twenty agents (spec 006 DEC-4): the rest of Lake.Config, Toml and Util is
    // lake-config's; the server and widgets are server's.
    // 04:19 (the coordinator): Lake.Config.Meta and Lake.CLI.Translate move from IR to frontend.
    ("Lake.Config.Meta", "frontend"),
    ("Lake.CLI.Translate", "frontend"),
    ("Lake.Config", "IR"),
    ("Lake.Toml", "IR"),
    ("Lake.Util", "IR"),
    // 22:21 (build, the coordinator's rebalance): six Lake modules to server (before the generic Lake row).
    ("Lake.CLI.Serve", "runtime"),
    ("Lake.Reservoir", "runtime"),
    ("Lake.Load.Toml", "runtime"),
    ("Lake.Load.Manifest", "runtime"),
    ("Lake.Load.Lean.Eval", "runtime"),
    ("Lake.Version", "runtime"),
    ("Lake", "IR"),
    ("LakeMain", "runtime"),
    ("Lean.Server", "runtime"),
    ("Lean.Widget", "runtime"),
    ("Lean.CompactedRegion", "olean/db"),
    ("Lean.ImportingFlag", "olean/db"),
    ("Lean.ExtraModUses", "olean/db"),
    ("Lean.Replay", "olean/db"),
    ("Lean.Util.InstantiateLevelParams", "elaborator core"),
    ("Lean.Elab.Deriving", "tactics"),
    // The impure-phase backend passes are compiler-ir's (IR and compiler-ir, Dec 9).
    ("Lean.Compiler.LCNF.EmitC", "compiler-ir"),
    ("Lean.Compiler.LCNF.ExplicitRC", "kernel perf"),
    ("Lean.Compiler.LCNF.ExplicitBoxing", "compiler-ir"),
    ("Lean.Compiler.LCNF.ExpandResetReuse", "compiler-ir"),
    ("Lean.Compiler.LCNF.ResetReuse", "compiler-ir"),
    ("Lean.Compiler.LCNF.CoalesceRC", "compiler-ir"),
    ("Lean.Compiler.LCNF.ToImpure", "compiler-ir"),
    ("Lean.Compiler.LCNF.ToImpureType", "compiler-ir"),
    // Moved to runtime and compiler-ir on Dec 10 (IR's word).
    ("Lean.Compiler.LCNF.Types", "runtime"),
    ("Lean.Compiler.LCNF.Simp.ConstantFold", "elaborator core"),
    // 17:55 (IR, the coordinator's load balance): four LCNF passes to kernel; 20:08 (kernel):
    // ToMono and Specialize on to tactic-meta.
    ("Lean.Compiler.LCNF.Specialize", "tactics"),
    ("Lean.Compiler.LCNF.ToMono", "tactics"),
    ("Lean.Compiler.LCNF.Internalize", "kernel perf"),
    ("Lean.Compiler.LCNF.PushProj", "kernel perf"),
    // 18:40 (runtime): FuzzyMatching, the profiler and HTML (but CharRef; Syntax and Elab are
    // meta-match's above) to server.
    ("Lean.Data.FuzzyMatching", "runtime"),
    ("Lean.Util.ProfilerServer", "runtime"),
    ("Lean.Util.Profiler", "runtime"),
    ("Lean.Data.Html.CharRef", "runtime"),
    ("Lean.Data.Html", "runtime"),
    // 18:46 (elaborator core, the coordinator's rebalance): five Meta modules to build.
    ("Lean.Meta.Transform", "IR"),
    ("Lean.Meta.Hint", "IR"),
    ("Lean.Meta.CollectMVars", "IR"),
    ("Lean.Meta.Sorry", "IR"),
    ("Lean.Meta.Structure", "IR"),
    // 19:14 (runtime): ReplaceLevel to tactic-do; TopDownAnalyze and Parser.Tactic.Doc to
    // tactic-meta.
    ("Lean.Util.ReplaceLevel", "tactics"),
    ("Lean.PrettyPrinter.Delaborator.TopDownAnalyze", "tactics"),
    ("Lean.Parser.Tactic.Doc", "tactics"),
    // 20:08 (runtime): four modules to server.
    ("Lean.Util.Trace", "runtime"),
    ("Lean.Data.RBMap", "runtime"),
    ("Lean.Data.Iterators.Producers.PersistentHashMap", "runtime"),
    ("Lean.Util.ForEachExprWhere", "runtime"),
    // 21:00 (runtime's handoff, the coordinator's rebalance): to elaborator core.
    ("Lean.Parser!", "elaborator core"),
    ("Lean.PrettyPrinter.Delaborator.Builtins", "elaborator core"),
    ("Lean.PrettyPrinter.Delaborator.SubExpr", "elaborator core"),
    ("Lean.PrettyPrinter.Formatter", "elaborator core"),
    ("Lean.PrettyPrinter.Parenthesizer", "elaborator core"),
    ("Lean.PrettyPrinter.Basic", "elaborator core"),
    ("Lean.Linter.Extra.UnusedDecidableInType", "elaborator core"),
    ("Lean.Linter.Extra.UnnecessarySeqFocus", "elaborator core"),
    ("Lean.Linter.Extra.DupNamespace", "elaborator core"),
    ("Lean.Linter.GlobalAttributeIn", "elaborator core"),
    ("Lean.Linter.Init", "elaborator core"),
    ("Lean.Util.Reprove", "elaborator core"),
    ("Lean.Util.TestExtern", "elaborator core"),
    ("Lean.Util.Profile", "elaborator core"),
    ("Lean.Util.LeanOptions", "elaborator core"),
    ("Lean.Util.ReplaceExpr", "elaborator core"),
    ("Lean.Util.ForEachExpr", "elaborator core"),
    ("Lean.Util.CollectLooseBVars", "elaborator core"),
    ("Lean.Util.SCC", "elaborator core"),
    ("Lean.Util.ParamMinimizer", "elaborator core"),
    ("Lean.Util.NumApps", "elaborator core"),
    ("Lean.Util.NumObjs", "elaborator core"),
    ("Lean.Data.Format", "elaborator core"),
    ("Lean.Data.Array", "elaborator core"),
    ("Lean.Data.Trie", "elaborator core"),
    ("Lean.Data.NameTrie", "elaborator core"),
    ("Lean.Data.AssocList", "elaborator core"),
    ("Lean.Data.RBTree", "elaborator core"),
    ("Lean.Data.PersistentHashSet", "elaborator core"),
    ("Lean.Data.PersistentHashMap", "elaborator core"),
    ("Lean.Data.KVMap", "elaborator core"),
    ("Lean.Parser.Basic", "elaborator core"),
    ("Lean.Parser.Types", "elaborator core"),
    // 21:26-21:27 (frontend and kernel, the coordinator's rebalance): to tactics.
    ("Lean.Elab.InfoTree.Util", "tactics"),
    ("Lean.Elab.ErrorUtils", "tactics"),
    ("Lean.Elab.WhereFinally", "tactics"),
    ("Lean.Meta.Tactic.Grind.PropagatorAttr", "tactics"),
    ("Lean.Meta.Tactic.Grind.Parser", "tactics"),
    ("Lean.Meta.Tactic.Grind.AC.DenoteExpr", "tactics"),
    ("Lean.Meta.Tactic.Grind.Normalizer", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.Cutsat.Types", "tactics"),
    ("Lean.Meta.Tactic.Grind.BVDecide.Types", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.Linear.Types", "tactics"),
    // 21:33 (docstring, the coordinator's load balance): to build, the DocString ones on to server at 22:21 (AC's Op entries land with
    // docstring's bv batch 10; porting/owner-splits.md).
    ("Lean.Meta.Tactic.BVDecide.Normalize.Enums", "tactics"),
    ("Lean.Meta.Tactic.BVDecide.Normalize.Basic", "tactics"),
    ("Lean.Meta.Tactic.BVDecide.Normalize.AC", "tactics"),
    ("Lean.Elab.DocString.Builtin.Parsing", "runtime"),
    ("Lean.DocString.Add", "runtime"),
    ("Lean.DocString.Extension", "runtime"),
    ("Lean.DocString.View", "runtime"),
    ("Lean.Elab.DocString!", "runtime"),
    ("Lean.Elab.DocString.Builtin!", "runtime"),
    ("Lean.Elab.DocString.Builtin.Keywords", "runtime"),
    ("Lean.DocString!", "runtime"),
    // 22:21 (build, the coordinator's rebalance): the DocString modules above and these to server.
    // 22:33 (IR, the coordinator's load balance): six LCNF modules to meta-match.
    ("Lean.Compiler.LCNF.WithPtrEq", "elaborator core"),
    ("Lean.Compiler.LCNF.LambdaLifting", "elaborator core"),
    ("Lean.Compiler.LCNF.LCtx", "elaborator core"),
    ("Lean.Compiler.LCNF.ConfigOptions", "elaborator core"),
    ("Lean.Compiler.LCNF.Renaming", "elaborator core"),
    ("Lean.Compiler.LCNF.AuxDeclCache", "elaborator core"),
    // 23:09 (frontend, the coordinator's load balance): to docstring.
    ("Lean.Language.Basic", "runtime"),
    ("Lean.Elab.AssertExists", "runtime"),
    // 23:58 (elab-do, the coordinator's load balance): to runtime.
    ("Lean.Elab.Do.Legacy", "runtime"),
    ("Lean.Elab.Do.Basic", "runtime"),
    ("Lean.Elab.Do.InferControlInfo", "runtime"),
    // 00:00 (IR, the coordinator's rebalance): to lake-config.
    ("Lean.Compiler.LCNF.CompilerM", "IR"),
    ("Lean.Compiler.LCNF.BaseTypes", "IR"),
    // 01:38 (frontend): to tactics.
    ("Lean.Elab.DeprecatedSyntax", "tactics"),
    // 02:20 (frontend, the coordinator's load balance): to server.
    ("Lean.Elab.Binders", "runtime"),
    ("Lean.Elab.DeclModifiers", "runtime"),
    ("Lean.Elab.Exception", "runtime"),
    ("Lean.Elab.BuiltinTerm", "runtime"),
    // 02:46 (frontend, the coordinator's load balance): to meta-match.
    ("Lean.Elab.Command!", "elaborator core"),
    ("Lean.Elab.Task", "elaborator core"),
    ("Lean.Elab.Attributes", "elaborator core"),
    ("Lean.Elab.AuxDef", "elaborator core"),
    ("Lean.Language.Util", "elaborator core"),
    ("Lean.Elab.MatchAltView", "elaborator core"),
    ("Lean.Elab.Command.Scope", "elaborator core"),
    // The generic runtime rows after the specific moves above (first match wins: they shadowed
    // FuzzyMatching, the profiler, HTML, ReplaceLevel, TopDownAnalyze and the 20:08 moves).
    ("Lean.Data", "runtime"),
    ("Lean.Util", "runtime"),
    ("Lean.PrettyPrinter", "runtime"),
    ("Lean.Compiler.LCNF.FixedParams", "IR"),
    ("Lean.Compiler.LCNF.Visibility", "runtime"),
    ("Lean.Compiler.LCNF.SimpleGroundExpr", "compiler-ir"),
    ("Lean.Compiler.LCNF.PropagateBorrow", "compiler-ir"),
    ("Lean.Compiler.LCNF.InferBorrow", "compiler-ir"),
    ("Lean.Compiler.LCNF", "IR"),
    ("Lean.Compiler", "compiler-ir"),
    ("Leanc", "IR"),
    ("Lean.Parser", "runtime"),
    ("Lean.ParserCompiler", "runtime"),
    ("Lean.Linter", "runtime"),
    ("Lean.DocString.Parser", "runtime"),
    ("Lean.DocString.Formatter", "runtime"),
    ("Lean.DocString.Markdown", "tactics"),
    ("Lean.DocString.Syntax", "runtime"),
    ("Lean.DocString", "runtime"),
    ("Lean.Elab.DocString", "runtime"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.EqCnstr", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Proof", "tactics"),
    (
        "Lean.Meta.Tactic.Grind.Arith.CommRing.Internalize",
        "tactics",
    ),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Types", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.PP", "tactics"),
    (
        "Lean.Meta.Tactic.Grind.Arith.CommRing.DenoteExpr",
        "tactics",
    ),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Inv", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Reify", "tactics"),
    ("Lean.Meta.Tactic.Grind.Arith.CommRing.Action", "tactics"),
    ("Lean.Meta.Tactic.Grind", "kernel perf"),
    ("Lean.Elab.Tactic.Grind", "tactics"),
    ("LeanChecker", "kernel perf"),
    // 11:00 (kernel perf): the arithmetic and ground-evaluation parts of Sym to grind-elab.
    ("Lean.Meta.Sym.Arith", "tactics"),
    ("Lean.Meta.Sym.Simp.EvalGround", "tactics"),
    ("Lean.Meta.Sym.DSimp.EvalGround", "tactics"),
    ("Lean.Meta.Sym.Grind", "tactics"),
    ("Lean.Meta.Sym.Simp.Arith", "tactics"),
    ("Lean.Meta.Sym", "kernel perf"),
    // bv_decide: the SAT side is kernel perf's, the frontend (normalization, reflection, the
    // tactic itself) is tactics' (coordinator, Dec 8).
    ("Lean.Meta.Tactic.BVDecide.LRAT", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide.External", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide.Counterexample", "kernel perf"),
    // 11:08 (kernel perf): Prover.Cegar to docstring but Cegar.Basic; Prover.Basic and Bitblast stay.
    (
        "Lean.Meta.Tactic.BVDecide.Prover.Cegar.Basic",
        "kernel perf",
    ),
    ("Lean.Meta.Tactic.BVDecide.Prover.Cegar", "runtime"),
    ("Lean.Meta.Tactic.BVDecide.Prover", "kernel perf"),
    ("Lean.Meta.Tactic.BVDecide", "runtime"),
    ("Lean.Elab.Tactic.BVDecide", "runtime"),
    ("Lean.Cadical", "kernel perf"),
    // LeanExport is ported like the rest of Lean (vjeux, Dec 7: the whole implementation in Rust); kernel perf owns slean's exporter.
    ("LeanExport", "kernel perf"),
    ("Lean.Meta.Tactic.Simp", "elaborator core"),
    ("Lean.Meta.Tactic.FunInd", "tactics"),
    ("Lean.Meta.Tactic.TryThis", "tactics"),
    ("Lean.Meta.Tactic.Try", "tactics"),
    ("Lean.Elab.Tactic.Try", "tactics"),
    ("Lean.Meta.Tactic.Cbv", "tactics"),
    ("Lean.Elab.Tactic.CbvSimproc", "tactics"),
    ("Lean.Meta.Tactic.IndependentOf", "tactics"),
    ("Lean.Elab.Tactic.Do", "tactics"),
    ("Lean.Elab.Tactic.VCGen", "tactics"),
    ("Lean.Meta.Tactic", "tactics"),
    ("Lean.Elab.Tactic", "tactics"),
    ("Lean.LibrarySuggestions", "runtime"),
    ("Lean.Meta.Match", "elaborator core"),
    ("Lean.Meta.Constructions", "elaborator core"),
    ("Lean.Meta.IndPredBelow", "elaborator core"),
    ("Lean.Meta.SizeOf", "elaborator core"),
    ("Lean.Meta", "elaborator core"),
    // PORT-DESIGN.md section 6: the elaborator, info trees, snapshots and the command driver are
    // the frontend's; the rest of Lean's core files (the vocabulary: Expr, Syntax, CoreM, ...)
    // olean/db's.
    ("Lean.Elab.Do", "frontend"),
    ("Lean.Elab.BuiltinDo", "frontend"),
    ("Lean.Elab.Structure", "elaborator core"),
    ("Lean.Elab.Inductive", "elaborator core"),
    ("Lean.Elab.MutualInductive", "elaborator core"),
    ("Lean.Elab.ComputedFields", "elaborator core"),
    ("Lean.Elab.Match", "elaborator core"),
    ("Lean.Elab.PatternVar", "elaborator core"),
    // Handed from frontend to tactic-do (coordinator, Dec 10).
    ("Lean.Elab", "frontend"),
    ("Lean.Language", "frontend"),
    ("Lean", "olean/db"),
];

/// The owner of a module: the first prefix of `OWNERS` that is the module or one of its
/// ancestors.
pub(crate) fn owner(module: &str) -> &'static str {
    OWNERS
        .iter()
        .find(|(p, _)| row_matches(p, module))
        .map(|(_, o)| *o)
        .unwrap_or("frontend")
}

#[cfg(test)]
mod owners_tests {
    use super::OWNERS;

    /// Every OWNERS row can match: no earlier row is the same module or a prefix of it (first
    /// match wins; Dec 10, generic Lean.Data/Lean.Util rows silently shadowed later moves).
    #[test]
    fn no_owners_row_is_shadowed() {
        let mut shadowed = vec![];
        for (i, (m, o)) in OWNERS.iter().enumerate() {
            // A prefix row is shadowed only by an earlier prefix row covering it; an exact row by any
            // earlier row matching its module.
            let base = m.trim_end_matches('!');
            if let Some((p, po)) = OWNERS[..i].iter().find(|(p, _)| {
                super::row_matches(p, base) && (m.ends_with('!') || !p.ends_with('!'))
            }) {
                shadowed.push(format!("{m} -> {o} (shadowed by {p} -> {po})"));
            }
        }
        assert!(
            shadowed.is_empty(),
            "shadowed OWNERS rows:\n{}",
            shadowed.join("\n")
        );
    }
}

/// Whether an OWNERS row matches `module`: the module and its submodules, or only the module
/// itself when the row ends in `!` (an aggregate such as `Lean.Parser!`, whose submodules stay
/// with their own rows).
fn row_matches(row: &str, module: &str) -> bool {
    match row.strip_suffix('!') {
        Some(exact) => module == exact,
        None => module == row || module.starts_with(&format!("{row}.")),
    }
}
