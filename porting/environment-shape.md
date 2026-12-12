# The Environment's shape, from the IR scan

From `cargo xtask layout-fields` over porting/layouts (the fixed-layout inventory: which modules' compiled code builds, matches on and reads each field, PORT-DESIGN.md 2), Lean v4.36.0 plus Mathlib and its dependencies. *core* = Lean's own modules (Init, Std, Lean, Lake) other than the defining one; *downstream* = Mathlib, Batteries, Aesop, ImportGraph, Plausible, ProofWidgets, Qq, LeanSearchClient.

## What this fixes (olean/db's reading)

- **`Lean.Environment`** (13 object fields, 2 bytes): downstream compiled code reads only `checked` (Mathlib.Util.PrintSorries) and `isExporting` (79 modules, through inlined accessors), and destructures the structure in 80 modules. The layout (13 object slots, then `isExporting`, `isRecordingDeps`) stays. The other 11 slots are read outside `Lean.Environment` only by `Lean.Meta.Basic`, `Lean.Meta.FunInfo`, `Lean.Elab.PreDefinition.Eqns` and `Lean.Meta.SynthInstance` (structure updates). Once those four are ported, the slots can hold one Rust-owned handle for the internals (async constants, realizations, recording state), with the others left constant.
- **`Lean.Kernel.Environment`**: outside its module only `constants` is read (`Lean.Util.CollectAxioms`, Mathlib.Util.PrintSorries). `constants` stays a Lean `SMap Name ConstantInfo`. The extension arrays, generations, diagnostics, `const2ModIdx`, `quotInit` and the header slot are private to `Lean.Environment` and can become Rust data when it is ported, kept persistent and thread-safe (environments are shared across branches and tasks).
- **`Lean.EnvExtension`**: `asyncMode` (214 core, 102 downstream modules) and `logWrites` (127, 41) are read by inlined `modifyState`/`getState` paths, and `idx`, `name`, `genIdx?` by `Lean.CoreM`. The layout stays.
- **`Lean.PersistentEnvExtension`**: built by Batteries directly; `toEnvExtension`, `addEntryFn`, `name` and `exportEntriesFn` are read downstream. Fixed.
- **`Lean.PersistentEnvExtensionState`**: built and taken apart in 118 core and 39 downstream modules (`importedEntries`, `state`). Fixed: extension states stay Lean objects.
- **`Lean.EnvironmentHeader`**: `mainModule`, `isModule`, `imports`, `modules`, `moduleNames` and `moduleData` are read downstream. Fixed.

## The inventory

```
Lean.Environment (defined in Lean.Environment)
  _private.Lean.Environment.0.Lean.Environment.mk:
    built by: core 0 []; downstream 0 []
    matched by: self + core 252 [Lean.AddDecl, Lean.Attributes, Lean.Class, Lean.Compiler.CSimpAttr, … (252 modules)]; downstream 80 [Aesop.Builder.Constructors, Aesop.Builder.NormSimp, Aesop.Builder.Tactic, Aesop.Builder.Unfold, … (80 modules)]
    .base: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .serverBaseExts: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .checked: self + core 8 [Lean.AddDecl, Lean.CoreM, Lean.Elab.MutualDef, Lean.Elab.PreDefinition.Eqns, … (8 modules)]; downstream 1 [Mathlib.Util.PrintSorries]
    .asyncConstsMap: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .asyncCtx?: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .importRealizationCtx?: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .localRealizationCtxMap: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .allRealizations: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .isExporting: self + core 250 [Lean.AddDecl, Lean.Attributes, Lean.Class, Lean.Compiler.CSimpAttr, … (250 modules)]; downstream 79 [Aesop.Builder.Constructors, Aesop.Builder.NormSimp, Aesop.Builder.Tactic, Aesop.Builder.Unfold, … (79 modules)]
    .isRecordingDeps: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .synthCacheRaw?: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .declChangeLog: self + core 4 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo, Lean.Meta.SynthInstance]; downstream 0 []
    .recordingConstGen: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .constAddedGens: self + core 3 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo]; downstream 0 []
    .constGen: self + core 4 [Lean.Elab.PreDefinition.Eqns, Lean.Meta.Basic, Lean.Meta.FunInfo, Lean.Meta.SynthInstance]; downstream 0 []
Lean.Kernel.Environment (defined in Lean.Environment)
  _private.Lean.Environment.0.Lean.Kernel.Environment.mk:
    built by: core 0 []; downstream 0 []
    matched by: self + core 1 [Lean.Util.CollectAxioms]; downstream 1 [Mathlib.Util.PrintSorries]
    .constants: self + core 1 [Lean.Util.CollectAxioms]; downstream 1 [Mathlib.Util.PrintSorries]
    .quotInit: self + core 0 []; downstream 0 []
    .diagnostics: self + core 0 []; downstream 0 []
    .const2ModIdx: self + core 0 []; downstream 0 []
    .extensions: self + core 0 []; downstream 0 []
    .irBaseExts: self + core 0 []; downstream 0 []
    .extGens: self + core 0 []; downstream 0 []
    .trackedGen: self + core 0 []; downstream 0 []
    .header: self + core 0 []; downstream 0 []
Lean.EnvExtension (defined in Lean.Environment)
  _private.Lean.Environment.0.Lean.EnvExtension.mk:
    built by: core 0 []; downstream 0 []
    matched by: self + core 215 [Lake.DSL.Config, Lake.DSL.Package, Lake.Util.OrderedTagAttribute, Lean.AddDecl, … (215 modules)]; downstream 103 [Aesop.Frontend.Attribute, Aesop.Frontend.Command, Aesop.Frontend.Extension, Aesop.Main, … (103 modules)]
    .idx: self + core 1 [Lean.CoreM]; downstream 0 []
    .mkInitial: self + core 0 []; downstream 0 []
    .asyncMode: self + core 214 [Lake.DSL.Config, Lake.DSL.Package, Lake.Util.OrderedTagAttribute, Lean.AddDecl, … (214 modules)]; downstream 102 [Aesop.Frontend.Attribute, Aesop.Frontend.Command, Aesop.Frontend.Extension, Aesop.Main, … (102 modules)]
    .replay?: self + core 0 []; downstream 0 []
    .name: self + core 1 [Lean.CoreM]; downstream 0 []
    .genIdx?: self + core 1 [Lean.CoreM]; downstream 0 []
    .logWrites: self + core 127 [Lake.Util.OrderedTagAttribute, Lean.Attributes, Lean.Class, Lean.Compiler.CSimpAttr, … (127 modules)]; downstream 41 [Aesop.Frontend.Command, Aesop.Main, Aesop.Stats.Extension, Batteries.CodeAction.Attr, … (41 modules)]
Lean.PersistentEnvExtension (defined in Lean.Environment)
  Lean.PersistentEnvExtension.mk:
    built by: self + core 7 [Lake.Util.OrderedTagAttribute, Lean.Attributes, Lean.Compiler.LCNF.PhaseExt, Lean.Compiler.ModPkgExt, … (7 modules)]; downstream 2 [Batteries.Lean.AttributeExtra, Batteries.Lean.NameMapAttribute]
    matched by: self + core 199 [Lake.Util.OrderedTagAttribute, Lean.AddDecl, Lean.Attributes, Lean.AuxRecursor, … (199 modules)]; downstream 101 [Aesop.Frontend.Attribute, Aesop.Frontend.Command, Aesop.Frontend.Extension, Aesop.Main, … (101 modules)]
    .toEnvExtension: self + core 199 [Lake.Util.OrderedTagAttribute, Lean.AddDecl, Lean.Attributes, Lean.AuxRecursor, … (199 modules)]; downstream 101 [Aesop.Frontend.Attribute, Aesop.Frontend.Command, Aesop.Frontend.Extension, Aesop.Main, … (101 modules)]
    .name: self + core 6 [Lean.Attributes, Lean.Compiler.IR.CompilerM, Lean.EnvExtension, Lean.Meta.Sym.Simp.Theorems, … (6 modules)]; downstream 7 [Batteries.Lean.NameMapAttribute, Mathlib.Tactic.Simps.Basic, Mathlib.Tactic.Simps.NotationClass, Mathlib.Tactic.Translate.Core, … (7 modules)]
    .addImportedFn: self + core 0 []; downstream 0 []
    .addEntryFn: self + core 112 [Lake.Util.OrderedTagAttribute, Lean.Attributes, Lean.Class, Lean.Compiler.CSimpAttr, … (112 modules)]; downstream 38 [Aesop.Frontend.Command, Aesop.Main, Aesop.Stats.Extension, Batteries.CodeAction.Attr, … (38 modules)]
    .exportEntriesFn: self + core 3 [Lean.Compiler.IR.CompilerM, Lean.Elab.RecommendedSpelling, Lean.Elab.Tactic.Doc]; downstream 1 [Mathlib.Util.WhatsNew]
    .statsFn: self + core 0 []; downstream 0 []
Lean.PersistentEnvExtensionState (defined in Lean.Environment)
  Lean.PersistentEnvExtensionState.mk:
    built by: self + core 118 [Lake.Util.OrderedTagAttribute, Lean.Attributes, Lean.Class, Lean.Compiler.CSimpAttr, … (118 modules)]; downstream 39 [Aesop.Frontend.Command, Aesop.Main, Aesop.Stats.Extension, Batteries.CodeAction.Attr, … (39 modules)]
    matched by: self + core 119 [Lake.Util.OrderedTagAttribute, Lean.Attributes, Lean.Class, Lean.Compiler.CSimpAttr, … (119 modules)]; downstream 42 [Aesop.Frontend.Command, Aesop.Main, Aesop.Stats.Extension, Batteries.CodeAction.Attr, … (42 modules)]
    .importedEntries: self + core 119 [Lake.Util.OrderedTagAttribute, Lean.Attributes, Lean.Class, Lean.Compiler.CSimpAttr, … (119 modules)]; downstream 41 [Aesop.Frontend.Command, Aesop.Main, Aesop.Stats.Extension, Batteries.CodeAction.Attr, … (41 modules)]
    .state: self + core 116 [Lake.Util.OrderedTagAttribute, Lean.Attributes, Lean.Class, Lean.Compiler.CSimpAttr, … (116 modules)]; downstream 41 [Aesop.Frontend.Command, Aesop.Main, Aesop.Stats.Extension, Batteries.CodeAction.Attr, … (41 modules)]
Lean.EnvironmentHeader (defined in Lean.Environment)
  _private.Lean.Environment.0.Lean.EnvironmentHeader.mk:
    built by: core 0 []; downstream 0 []
    matched by: self + core 270 [Lake.DSL.DeclUtil, Lake.DSL.Package, Lake.DSL.Targets, Lean.AddDecl, … (270 modules)]; downstream 112 [Aesop.Builder.Constructors, Aesop.Builder.NormSimp, Aesop.Builder.Tactic, Aesop.Builder.Unfold, … (112 modules)]
    .trustLevel: self + core 0 []; downstream 0 []
    .mainModule: self + core 33 [Lake.DSL.DeclUtil, Lake.DSL.Package, Lake.DSL.Targets, Lean.Elab.AssertExists, … (33 modules)]; downstream 38 [Aesop.Frontend.Command, Batteries.Tactic.Lemma, Batteries.Util.LibraryNote, Batteries.Util.ProofWanted, … (38 modules)]
    .isModule: self + core 83 [Lean.AddDecl, Lean.Attributes, Lean.Compiler.CSimpAttr, Lean.Compiler.IR.CompilerM, … (83 modules)]; downstream 19 [Batteries.Tactic.Alias, Batteries.Tactic.Lint.Basic, ImportGraph.Shake.DeclNeeds, ImportGraph.Tools.FindHome, … (19 modules)]
    .imports: self + core 1 [Lean.Elab.Idbg]; downstream 4 [ImportGraph.Imports.ImportGraph, ImportGraph.Shake.Environment, ImportGraph.Tools.MinImports, ImportGraph.Tools.NormImports]
    .regions: self + core 1 [Lean.Elab.Frontend]; downstream 0 []
    .modules: self + core 75 [Lean.Compiler.CSimpAttr, Lean.Compiler.IR.EmitUtil, Lean.Compiler.InitAttr, Lean.Compiler.LCNF.EmitUtil, … (75 modules)]; downstream 20 [Batteries.Tactic.Alias, Batteries.Tactic.Lemma, Batteries.Tactic.Lint.Basic, ImportGraph.Shake.DeclNeeds, … (20 modules)]
    .moduleNames: self + core 194 [Lean.Class, Lean.Compiler.CSimpAttr, Lean.Compiler.IR.UnboxResult, Lean.Compiler.ImplementedByAttr, … (194 modules)]; downstream 71 [Aesop.Builder.Constructors, Aesop.Builder.NormSimp, Aesop.Builder.Tactic, Aesop.Builder.Unfold, … (71 modules)]
    .moduleName2Idx: self + core 0 []; downstream 0 []
    .importAllModules: self + core 1 [Lean.ResolveName]; downstream 0 []
    .moduleData: self + core 4 [Lean.DeprecatedModule, Lean.Elab.AssertExists, Lean.Elab.BuiltinCommand, Lean.Meta.LazyDiscrTree]; downstream 7 [ImportGraph.Imports.ImportGraph, ImportGraph.Imports.RequiredModules, ImportGraph.Shake.Environment, ImportGraph.Tools.MinImports, … (7 modules)]
Lean.ModuleData (defined in Lean.Environment)
  Lean.ModuleData.mk:
    built by: self + core 0 []; downstream 0 []
    matched by: self + core 4 [Lean.DeprecatedModule, Lean.Elab.AssertExists, Lean.Elab.BuiltinCommand, Lean.Meta.LazyDiscrTree]; downstream 7 [ImportGraph.Imports.ImportGraph, ImportGraph.Imports.RequiredModules, ImportGraph.Shake.Environment, ImportGraph.Tools.MinImports, … (7 modules)]
    .isModule: self + core 0 []; downstream 1 [ImportGraph.Tools.MinImports]
    .imports: self + core 3 [Lean.DeprecatedModule, Lean.Elab.AssertExists, Lean.Elab.BuiltinCommand]; downstream 2 [ImportGraph.Imports.ImportGraph, ImportGraph.Shake.Environment]
    .constNames: self + core 0 []; downstream 4 [ImportGraph.Imports.RequiredModules, Mathlib.Lean.FoldEnvironment, Mathlib.Lean.Meta.RefinedDiscrTree.Initialize, Mathlib.Tactic.ClickSuggestions.FindPremises]
    .constants: self + core 1 [Lean.Meta.LazyDiscrTree]; downstream 3 [Mathlib.Lean.FoldEnvironment, Mathlib.Lean.Meta.RefinedDiscrTree.Initialize, Mathlib.Tactic.ClickSuggestions.FindPremises]
    .extraConstNames: self + core 0 []; downstream 0 []
    .entries: self + core 0 []; downstream 0 []
Lean.Kernel.Diagnostics (defined in Lean.Environment)
  Lean.Kernel.Diagnostics.mk:
    built by: self + core 1 [Lean.Meta.Diagnostics]; downstream 0 []
    matched by: self + core 1 [Lean.Meta.Diagnostics]; downstream 0 []
    .unfoldCounter: self + core 1 [Lean.Meta.Diagnostics]; downstream 0 []
    .enabled: self + core 0 []; downstream 0 []
Lean.AsyncConstantInfo (defined in Lean.Environment)
  Lean.AsyncConstantInfo.mk:
    built by: self + core 0 []; downstream 0 []
    matched by: self + core 54 [Lean.Compiler.LCNF.Simp.DiscrM, Lean.Compiler.LCNF.Simp.InlineCandidate, Lean.Compiler.LCNF.ToLCNF, Lean.Compiler.LCNF.Visibility, … (54 modules)]; downstream 12 [Aesop.Script.CtorNames, Mathlib.Lean.Environment, Mathlib.Tactic.DeriveCountable, Mathlib.Tactic.DeriveEncodable, … (12 modules)]
    .name: self + core 2 [Lean.Elab.Tactic.Grind.Main, Lean.Meta.LazyDiscrTree]; downstream 0 []
    .kind: self + core 51 [Lean.Compiler.LCNF.Simp.DiscrM, Lean.Compiler.LCNF.Simp.InlineCandidate, Lean.Compiler.LCNF.ToLCNF, Lean.Compiler.LCNF.Visibility, … (51 modules)]; downstream 12 [Aesop.Script.CtorNames, Mathlib.Lean.Environment, Mathlib.Tactic.DeriveCountable, Mathlib.Tactic.DeriveEncodable, … (12 modules)]
    .sig: self + core 4 [Lean.Meta.Eqns, Lean.Meta.Sym.DSimp.Rewrite, Lean.Meta.Sym.Simp.Theorems, Lean.Meta.Tactic.Simp.Attr]; downstream 0 []
    .constInfo: self + core 1 [Lean.Meta.Tactic.Simp.SimpTheorems]; downstream 0 []
```
