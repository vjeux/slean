//! The initializers of this crate's swapped modules (spec 016): per module, its imports, the
//! imports each phase initializes when they differ from every import at run time, the globals its
//! init entries set, its init steps in its compiled initializer's order and its `@[extern]`
//! declarations' boxed forms. Hand-maintained; `cargo xtask abi-verify` checks it against the IR
//! (`cargo xtask abi-gen --module-init --crate <crate>` rewrites it from the IR).

lean_obj::lean_module_init! {
    "Lake" {
        imports [
            "Lake.Build",
            "Lake.CLI.Actions",
            "Lake.Config",
            "Lake.DSL",
            "Lake.Toml",
            "Lake.Util",
            "Lake.Version",
        ];
    }
    "Lake.All" {
        imports ["Lake", "Lake.CLI", "Lake.Load"];
    }
    "Lake.Build" {
        imports [
            "Lake.Build.Actions",
            "Lake.Build.Common",
            "Lake.Build.Executable",
            "Lake.Build.ExternLib",
            "Lake.Build.Index",
            "Lake.Build.InitFacets",
            "Lake.Build.Run",
        ];
    }
    "Lake.Build.Actions" {
        imports [
            "Lake.Util.Log",
            "Lake.Util.Proc",
            "Lake.Util.FilePath",
            "Lake.Util.IO",
            "Lake.Util.Url",
            "Lean.CoreM",
            "Lean.Compiler.Options",
        ];
    }
    "Lake.Build.Common" {
        imports ["Lake.Build.Job.Monad", "Lake.Config.Monad"];
        steps [
            exported l_Lake_instMonadWorkspaceJobM,
            exported l_Lake_platformTrace,
            exported l_Lake_buildO___lam__2___boxed__const__1,
        ];
    }
    "Lake.Build.Context" {
        imports ["Lake.Config.Cache", "Lake.Config.Context", "Lake.Build.Job.Basic"];
    }
    "Lake.Build.Data" {
        imports ["Lake.Build.Key", "Lake.Util.Family", "Lake.Config.Dynlib", "Lake.Config.Kinds"];
        meta ["Lake.Config.Kinds", "Lake.Util.Name"];
    }
    "Lake.Build.Executable" {
        imports [
            "Lake.Config.FacetConfig",
            "Lake.Build.Job.Register",
            "Lake.Build.Target.Fetch",
            "Lake.Build.Common",
        ];
        steps [
            exported l_Lake_LeanExe_exeFacetConfig,
            exported l_Lake_LeanExe_defaultFacetConfig,
            exported l_Lake_LeanExe_initFacetConfigs,
        ];
    }
    "Lake.Build.ExternLib" {
        imports [
            "Lake.Config.FacetConfig",
            "Lake.Build.Job.Monad",
            "Lake.Build.Job.Register",
            "Lake.Build.Common",
        ];
        steps [
            exported l_Lake_ExternLib_staticFacetConfig,
            exported l_Lake_ExternLib_sharedFacetConfig,
            exported l_Lake_ExternLib_dynlibFacetConfig,
            exported l_Lake_ExternLib_defaultFacetConfig,
            exported l_Lake_ExternLib_initFacetConfigs,
        ];
    }
    "Lake.Build.Facets" {
        imports ["Lake.Build.Job.Basic", "Lake.Build.ModuleArtifacts"];
        meta ["Lake.Build.Data"];
        steps [
            exported l_Lake_instInhabitedModuleImportInfo_default,
            exported l_Lake_instInhabitedModuleImportInfo,
            exported l_Lake_instInhabitedModuleExportInfo_default,
            exported l_Lake_instInhabitedModuleExportInfo,
            exported l_Lake_instInhabitedModuleMetaExportInfo_default,
            exported l_Lake_instInhabitedModuleMetaExportInfo,
        ];
    }
    "Lake.Build.Fetch" {
        imports [
            "Lake.Build.Info",
            "Lake.Build.Store",
            "Lake.Build.Context",
            "Lake.Config.Module",
            "Lake.Util.EquipT",
            "Lake.Util.Cycle",
            "Lake.Build.Infos",
        ];
    }
    "Lake.Build.Index" {
        imports [
            "Lake.Build.Fetch",
            "Lake.Config.Monad",
            "Lake.Build.Topological",
            "Lake.Util.StoreInsts",
        ];
    }
    "Lake.Build.Info" {
        imports ["Lake.Config.Package"];
        meta ["Lake.Build.Data"];
    }
    "Lake.Build.Infos" {
        imports [
            "Lake.Build.Info",
            "Lake.Config.LeanExe",
            "Lake.Config.ExternLib",
            "Lake.Config.InputFile",
        ];
        meta ["Lake.Build.Data"];
    }
    "Lake.Build.InitFacets" {
        imports [
            "Lake.Config.FacetConfig",
            "Lake.Build.Module",
            "Lake.Build.Package",
            "Lake.Build.Library",
            "Lake.Build.Executable",
            "Lake.Build.ExternLib",
            "Lake.Build.InputFile",
        ];
        steps [exported l_Lake_initFacetConfigs];
    }
    "Lake.Build.InputFile" {
        imports ["Lake.Config.FacetConfig", "Lake.Build.Job", "Lake.Build.Common"];
        steps [
            exported l_Lake_InputFile_defaultFacetConfig,
            exported l_Lake_InputFile_initFacetConfigs,
            exported l_Lake_InputDir_defaultFacetConfig,
            exported l_Lake_InputDir_initFacetConfigs,
        ];
    }
    "Lake.Build.Job" {
        imports ["Lake.Build.Job.Basic", "Lake.Build.Job.Monad", "Lake.Build.Job.Register"];
    }
    "Lake.Build.Job.Basic" {
        imports [
            "Lake.Util.Log",
            "Lake.Util.Task",
            "Lake.Util.Opaque",
            "Lake.Build.Trace",
            "Lake.Build.Data",
        ];
        steps [
            exported l_Lake_instInhabitedJobAction_default,
            exported l_Lake_instInhabitedJobAction,
            exported l_Lake_JobAction_instLT,
            exported l_Lake_JobAction_instLE,
            exported l_Lake_instInhabitedJobState_default,
            exported l_Lake_instInhabitedJobState,
        ];
    }
    "Lake.Build.Job.Monad" {
        imports ["Lake.Build.Fetch"];
        steps [exported l_Lake_instMonadStateOfJobStateJobM, exported l_Lake_instAlternativeJobM];
    }
    "Lake.Build.Job.Register" {
        imports ["Lake.Build.Fetch"];
    }
    "Lake.Build.Key" {
        imports [
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.TacticsExtra",
            "Init.Data.Nat.Log2",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Array.Lemmas",
            "Init.Data.Ord.Array",
            "Init.Data.Order.PackageFactories",
            "Lake.Util.Name",
        ];
    }
    "Lake.Build.Library" {
        imports [
            "Lake.Config.FacetConfig",
            "Lake.Build.Common",
            "Lake.Build.Targets",
            "Lake.Build.Job.Register",
            "Lake.Build.Target.Fetch",
        ];
        steps [
            exported l_Lake_LeanLib_elabArtsFacetConfig,
            exported l_Lake_LeanLib_irArtsFacetConfig,
            exported l_Lake_LeanLib_leanArtsFacetConfig,
            exported l_Lake_LeanLib_staticFacetConfig,
            exported l_Lake_LeanLib_staticExportFacetConfig,
            exported l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Library_0__Lake_LeanLib_recBuildShared_spec__5,
            exported l_Lake_LeanLib_sharedFacetConfig,
            exported l_Lake_LeanLib_extraDepFacetConfig,
            exported l_Lake_LeanLib_defaultFacetConfig,
            exported l_Lake_LeanLib_initFacetConfigs,
            exported l_Lake_initLibraryFacetConfigs,
        ];
    }
    "Lake.Build.Module" {
        imports [
            "Lake.Config.FacetConfig",
            "Lake.Build.Job.Monad",
            "Lean.Elab.ParseImportsFast",
            "Lake.Build.Job.Register",
            "Lake.Build.Common",
            "Lake.Build.Target",
        ];
        steps [
            exported l_Lake_Module_inputFacetConfig,
            exported l_Lake_Module_leanFacetConfig,
            exported l_Lake_Module_headerFacetConfig,
            exported l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Module_0__Lake_Module_recParseImports_spec__1,
            exported l_Lake_Module_importsFacetConfig,
            exported l_Lake_Module_transImportsFacetConfig,
            exported l_Lake_Module_precompileImportsFacetConfig,
            exported l_Lake_Module_importInfoFacetConfig,
            exported l_Lake_Module_exportInfoFacetConfig,
            exported l_Lake_Module_metaExportInfoFacetConfig,
            exported l_Lake_Module_importArtsFacetConfig,
            exported l_Lake_Module_importAllArtsFacetConfig,
            exported l_Lake_Module_presetupFacetConfig,
            exported l_Lake_Module_depTraceFacetConfig,
            exported l_Lake_Module_depHashFacetConfig,
            exported l_Lake_Module_depsFacetConfig,
            exported l_Lake_Module_setupFacetConfig,
            exported l_Lake_Module_ltarFacetConfig,
            exported l_Lake_Module_elabArtsFacetConfig,
            exported l_Lake_Module_oleanFacetConfig,
            exported l_Lake_Module_oleanServerFacetConfig,
            exported l_Lake_Module_oleanPrivateFacetConfig,
            exported l_Lake_Module_ileanFacetConfig,
            exported l_Lake_Module_irArtsFacetConfig,
            exported l_Lake_Module_leanArtsFacetConfig,
            exported l_Lake_Module_irSigFacetConfig,
            exported l_Lake_Module_irFacetConfig,
            exported l_Lake_Module_cFacetConfig,
            exported l_Lake_Module_bcFacetConfig,
            exported l_Lake_Module_coExportFacetConfig,
            exported l_Lake_Module_coNoExportFacetConfig,
            exported l_Lake_Module_coFacetConfig,
            exported l_Lake_Module_bcoFacetConfig,
            exported l_Lake_Module_oExportFacetConfig,
            exported l_Lake_Module_oNoExportFacetConfig,
            exported l_Lake_Module_oFacetConfig,
            exported l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Module_0__Lake_recComputeModuleLinkInfo_spec__11,
            exported l_Lake_Module_linkInfoExportFacetConfig,
            exported l_Lake_Module_linkInfoNoExportFacetConfig,
            exported l_Lake_Module_dynlibFacetConfig,
            exported l_Lake_Module_initFacetConfigs,
            exported l_Lake_initModuleFacetConfigs,
        ];
    }
    "Lake.Build.ModuleArtifacts" {
        imports ["Lake.Config.Artifact", "Lake.Util.JsonObject"];
    }
    "Lake.Build.Package" {
        imports [
            "Lake.Config.FacetConfig",
            "Lake.Build.Job.Monad",
            "Lake.Build.Common",
            "Lake.Build.Targets",
            "Lake.Build.Job.Register",
            "Lake.Reservoir",
        ];
        steps [
            exported l_Lake_Package_depsFacetConfig,
            exported l_Lake_Package_defaultModulesFacetConfig,
            exported l_Lake_OrdHashSet_empty___at___00__private_Lake_Build_Package_0__Lake_Package_recComputeTransDeps_spec__2,
            exported l_Lake_Package_transDepsFacetConfig,
            exported l_Lake_Package_optBuildCacheFacetConfig,
            exported l_Lake_Package_extraDepFacetConfig,
            exported l_Lake_Package_optArtifactCacheFacetConfig,
            exported l_Lake_Package_buildCacheFacetConfig,
            exported l_Lake_Package_artifactCacheFacetConfig,
            exported l_Lake_Package_optBarrelFacetConfig,
            exported l_Lake_Package_barrelFacetConfig,
            exported l_Lake_Package_optGitHubReleaseFacetConfig,
            exported l_Lake_Package_gitHubReleaseFacetConfig,
            exported l_Lake_Package_initFacetConfigs,
            exported l_Lake_initPackageFacetConfigs,
        ];
    }
    "Lake.Build.Run" {
        imports [
            "Lake.Config.Workspace",
            "Lake.Config.Monad",
            "Lake.Build.Job.Monad",
            "Lake.Build.Index",
        ];
        steps [
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__1,
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__2,
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__3,
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__4,
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__5,
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__6,
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__7,
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames___closed__0___boxed__const__8,
            exported l___private_Lake_Build_Run_0__Lake_Monitor_spinnerFrames,
            exported l_Lake_noBuildCode,
        ];
    }
    "Lake.Build.Store" {
        imports ["Lake.Util.Store", "Lake.Build.Job.Basic", "Std.Sync.Mutex"];
        steps [exported l_Lake_BuildStore_empty];
    }
    "Lake.Build.Target" {
        imports ["Lake.Build.Target.Basic", "Lake.Build.Target.Fetch"];
    }
    "Lake.Build.Target.Basic" {
        imports ["Lake.Build.Key"];
    }
    "Lake.Build.Target.Fetch" {
        imports ["Lake.Build.Infos", "Lake.Build.Job.Monad", "Lake.Config.Monad"];
    }
    "Lake.Build.Targets" {
        imports ["Lake.Config.Monad"];
    }
    "Lake.Build.Topological" {
        imports ["Lake.Util.Cycle", "Lake.Util.Store", "Lake.Util.EquipT"];
    }
    "Lake.Build.Trace" {
        imports [
            "Lean.Data.Json",
            "Init.Data.Nat.Fold",
            "Lake.Util.String",
            "Init.Data.String.Extra",
        ];
        meta ["Init.Data.Nat.Fold"];
        steps [
            exported l_Lake_Hash_nil,
            exported l_Lake_Hash_instNilTrace,
            exported l_Lake_MTime_instOfNat,
            exported l_Lake_MTime_instLT,
            exported l_Lake_MTime_instLE,
            exported l_Lake_MTime_instNilTrace,
            exported l_Lake_BuildTrace_instNilTrace,
        ];
    }
    "Lake.CLI" {
        imports [
            "Lake.CLI.Actions",
            "Lake.CLI.Build",
            "Lake.CLI.Help",
            "Lake.CLI.Init",
            "Lake.CLI.Main",
        ];
    }
    "Lake.CLI.Actions" {
        imports [
            "Lake.Config.Workspace",
            "Lake.Build.Run",
            "Lake.Build.Targets",
            "Lake.Build.Module",
        ];
        steps [exported l_Lake_Package_test___boxed__const__1];
    }
    "Lake.CLI.Build" {
        imports [
            "Lake.CLI.Error",
            "Lake.Config.Workspace",
            "Lake.Build.Job.Monad",
            "Lake.Build.Job.Register",
        ];
    }
    "Lake.CLI.BuiltinLint" {
        imports [
            "Lean.Linter.EnvLinter",
            "Lean.Elab.DocString.Builtin.Postponed",
            "Lean.Linter.CodeQuality",
        ];
        steps [
            exported l_Lake_BuiltinLint_instInhabitedExceptionRecord_default,
            exported l___private_Lake_CLI_BuiltinLint_0__Lake_BuiltinLint_instInhabitedExceptionRecord,
            exported l_Lake_BuiltinLint_run___boxed__const__1,
            exported l_Lake_BuiltinLint_run___boxed__const__2,
        ];
    }
    "Lake.CLI.Check" {
        imports [
            "Lake.Check.Axioms",
            "Lake.Check.Compare",
            "Lake.Config.InstallPath",
            "Lake.Util.Exit",
            "Lake.Util.Version",
            "Lean.Environment",
            "Lean.Replay",
            "Std.Internal.UV.System",
        ];
        steps [
            exported l___private_Lake_CLI_Check_0__Lake_Check_runReporting___redArg___boxed__const__1,
            exported l___private_Lake_CLI_Check_0__Lake_Check_runReporting___redArg___boxed__const__2,
            exported l___private_Lake_CLI_Check_0__Lake_Check_cannotRun___boxed__const__1,
        ];
    }
    "Lake.CLI.Error" {
        imports [
            "Init.Data.ToString.Basic",
            "Init.Meta",
            "Init.Data.ToString.Name",
            "Init.System.FilePath",
        ];
        runtime ["Init.Data.ToString.Basic", "Init.Data.ToString.Name", "Init.System.FilePath"];
        steps [
            exported l_Lake_instInhabitedCliError_default,
            exported l_Lake_instInhabitedCliError,
        ];
    }
    "Lake.CLI.Help" {
        imports [
            "Init.Data.ToString.Basic",
            "Init.Meta",
            "Init.Data.ToString.Name",
            "Lake.Version",
        ];
        runtime ["Init.Data.ToString.Basic", "Init.Data.ToString.Name", "Lake.Version"];
        steps [exported l_Lake_usage];
    }
    "Lake.CLI.Init" {
        imports ["Lake.Config.Env", "Lake.Config.Lang", "Lake.Load.Workspace"];
        steps [
            exported l___private_Lake_CLI_Init_0__Lake_gitignoreContents,
            exported l___private_Lake_CLI_Init_0__Lake_mainFileName,
            exported l_Lake_instInhabitedInitTemplate,
            exported l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__0___boxed__const__1,
            exported l_WellFounded_opaqueFix_u2083___at___00String_Slice_contains___at___00__private_Lake_CLI_Init_0__Lake_validatePkgName_spec__2_spec__2___redArg___closed__1___boxed__const__1,
        ];
    }
    "Lake.CLI.Main" {
        imports [
            "Lake.Util.Exit",
            "Lake.Load.Config",
            "Lake.CLI.Error",
            "Lake.CLI.Shake",
            "Lake.CLI.Check",
            "Lake.Version",
            "Lake.Build.Run",
            "Lake.Build.Targets",
            "Lake.Build.Target.Fetch",
            "Lake.Load.Package",
            "Lake.Load.Workspace",
            "Lake.Util.MainM",
            "Lake.Util.Cli",
            "Lake.CLI.Init",
            "Lake.CLI.Help",
            "Lake.CLI.Build",
            "LeanExport.Basic",
            "Lake.CLI.Actions",
            "Lake.CLI.Translate",
            "Lake.CLI.Serve",
            "Lake.CLI.BuiltinLint",
            "Lake.CLI.Samply",
        ];
        steps [
            exported l___private_Lake_CLI_Main_0__Lake_CliStateM_runLogIO___redArg___boxed__const__1,
            exported l___private_Lake_CLI_Main_0__Lake_lake_script_run___boxed__const__1,
        ];
    }
    "Lake.CLI.Samply" {
        imports [
            "Init.System.IO",
            "Lean.Data.Json",
            "Lean.Compiler.NameDemangling",
            "Lake.Util.IO",
            "Lake.Util.Url",
            "Init.Data.String.Extra",
            "Init.System.Uri",
        ];
    }
    "Lake.CLI.Serve" {
        imports [
            "Lake.Load.Config",
            "Lake.Build.Context",
            "Lake.Util.Exit",
            "Lake.Build.Run",
            "Lake.Build.Module",
            "Lake.Load.Package",
            "Lake.Load.Workspace",
        ];
        steps [exported l_Lake_noConfigFileCode];
    }
    "Lake.CLI.Shake" {
        imports ["Lean.Setup", "Lean.Util.Path", "Lean.ExtraModUses", "Lean.Parser.Module"];
        meta ["Lean.Parser.Module"];
        steps [
            exported l___private_Lake_CLI_Shake_0__Lake_Shake_instInhabitedBitset,
            exported l___private_Lake_CLI_Shake_0__Lake_Shake_Bitset_instEmptyCollectionBitset,
            exported l___private_Lake_CLI_Shake_0__Lake_Shake_instOrdImport__lake,
            exported l_Lake_Shake_instInhabitedBitset_default,
        ];
    }
    "Lake.CLI.Translate" {
        imports [
            "Lake.Config.Lang",
            "Lake.Config.Package",
            "Lean.PrettyPrinter",
            "Lake.CLI.Translate.Toml",
            "Lake.CLI.Translate.Lean",
            "Lake.Load.Lean.Elab",
        ];
    }
    "Lake.CLI.Translate.Lean" {
        imports ["Lake.Config.Package", "Lake.DSL.Syntax"];
        meta [
            "Lean.Parser.Module",
            "Lake.Config.LeanLibConfig",
            "Lake.Config.LeanExeConfig",
            "Lake.Config.InputFileConfig",
            "Lake.Config.PackageConfig",
        ];
    }
    "Lake.CLI.Translate.Toml" {
        imports ["Lake.Toml.Encode", "Lake.Config.Package"];
        meta [
            "Lake.Config.LeanLibConfig",
            "Lake.Config.LeanExeConfig",
            "Lake.Config.InputFileConfig",
            "Lake.Config.PackageConfig",
            "Lake.Config.LakeConfig",
        ];
    }
    "Lake.Check.Axioms" {
        imports ["LeanExport.Parse", "Lake.Check.Util", "Std.Data.HashSet.Raw"];
    }
    "Lake.Check.Compare" {
        imports ["LeanExport.Parse", "Lake.Check.Util", "Std.Data.HashSet.Raw"];
    }
    "Lake.Check.Util" {
        imports ["Lean.Declaration", "Lean.Util.FoldConsts"];
    }
    "Lake.Config" {
        imports [
            "Lake.Config.Artifact",
            "Lake.Config.Cache",
            "Lake.Config.ConfigDecl",
            "Lake.Config.ConfigTarget",
            "Lake.Config.Env",
            "Lake.Config.ExternLib",
            "Lake.Config.FacetConfig",
            "Lake.Config.Lang",
            "Lake.Config.Monad",
        ];
    }
    "Lake.Config.Artifact" {
        imports ["Lake.Build.Trace"];
        steps [
            exported l_Lake_instInhabitedArtifactDescr_default,
            exported l_Lake_instInhabitedArtifactDescr,
            exported l_Lake_instInhabitedArtifact_default,
            exported l_Lake_instInhabitedArtifact,
        ];
    }
    "Lake.Config.Cache" {
        imports [
            "Init.Control.Except",
            "Init.Control.Option",
            "Lake.Util.Git",
            "Lake.Util.Version",
            "Lake.Config.Artifact",
            "Lake.Config.InstallPath",
            "Lake.Build.Actions",
            "Lake.Util.Reservoir",
            "Init.Grind",
            "Init.Data.String.Lemmas.SliceOrder",
        ];
        steps [
            exported l_Lake_CacheServiceScope_none,
            exported l_Lake_CachePlatform_system,
            exported l_Lake_instInhabitedCacheServiceKind_default,
            exported l_Lake_instInhabitedCacheServiceKind,
            exported l___private_Lake_Config_Cache_0__Lake_CacheService_TransferDict_empty,
            exported l___private_Lake_Config_Cache_0__Lake_CacheService_transferAttempts,
        ];
    }
    "Lake.Config.ConfigDecl" {
        imports [
            "Lake.Config.Opaque",
            "Lake.Config.LeanLibConfig",
            "Lake.Config.LeanExeConfig",
            "Lake.Config.ExternLibConfig",
            "Lake.Config.InputFileConfig",
        ];
        meta_steps [
            exported l_Lake_PConfigDecl_pkg__eq___autoParam,
            exported l_Lake_NConfigDecl_name__eq___autoParam,
            exported l_Lake_KConfigDecl_kind__eq___autoParam,
        ];
    }
    "Lake.Config.ConfigTarget" {
        imports ["Lake.Config.Package"];
    }
    "Lake.Config.Context" {
        imports ["Init.Control.Id", "Lake.Config.Opaque"];
    }
    "Lake.Config.Defaults" {
        imports ["Init.System.FilePath"];
        steps [
            exported l_Lake_defaultPackagesDir,
            exported l_Lake_defaultLeanConfigFile,
            exported l_Lake_defaultTomlConfigFile,
            exported l_Lake_defaultBuildDir,
            exported l_Lake_defaultLeanLibDir,
        ];
    }
    "Lake.Config.Dependency" {
        imports [
            "Init.Dynamic",
            "Init.System.FilePath",
            "Init.Data.ToString.Name",
            "Lean.Data.NameMap.Basic",
            "Lake.Util.Git",
            "Lake.Util.Version",
        ];
        steps [
            exported l_Lake_instInhabitedInputVer_default,
            exported l_Lake_instInhabitedInputVer,
        ];
    }
    "Lake.Config.Dynlib" {
        imports ["Lake.Config.OutFormat"];
    }
    "Lake.Config.Env" {
        imports ["Lake.Config.Cache"];
        steps [exported l_Lake_instInhabitedEnv_default, exported l_Lake_instInhabitedEnv];
    }
    "Lake.Config.ExternLib" {
        imports ["Lake.Config.ConfigTarget"];
    }
    "Lake.Config.ExternLibConfig" {
        imports ["Lake.Build.Job.Basic"];
    }
    "Lake.Config.FacetConfig" {
        imports ["Lake.Build.Fetch"];
        meta_steps [exported l_Lake_KFacetConfig_kind__eq___autoParam];
    }
    "Lake.Config.Glob" {
        imports ["Lean.Util.Path", "Lean.Data.Name"];
    }
    "Lake.Config.InputFile" {
        imports ["Lake.Config.ConfigTarget"];
    }
    "Lake.Config.InputFileConfig" {
        imports ["Lake.Config.Pattern", "Lake.Config.MetaClasses", "Lake.Config.Meta"];
        meta ["Lake.Config.Meta"];
        steps [
            exported l_Lake_InputFileConfig___fields,
            exported l_Lake_InputFileConfig_instConfigInfo,
            exported l_Lake_InputDirConfig___fields,
            exported l_Lake_InputDirConfig_instConfigInfo,
        ];
    }
    "Lake.Config.InstallPath" {
        imports [
            "Lean.Compiler.FFI",
            "Lake.Config.Dynlib",
            "Lake.Config.Defaults",
            "Lake.Util.NativeLib",
        ];
        steps [
            exported l_Lake_instInhabitedElanInstall_default,
            exported l_Lake_instInhabitedElanInstall,
            exported l_Lake_leanSharedLib,
            exported l_Lake_initSharedLib,
            exported l_Lake_instInhabitedLeanInstall_default,
            exported l_Lake_instInhabitedLeanInstall,
            exported l_Lake_lakeExe,
            exported l_Lake_instInhabitedLakeInstall_default,
            exported l_Lake_instInhabitedLakeInstall,
        ];
    }
    "Lake.Config.Kinds" {
        imports ["Init.Prelude"];
    }
    "Lake.Config.LakeConfig" {
        imports ["Lake.Config.Cache", "Lake.Config.MetaClasses", "Lake.Config.Meta"];
        runtime ["Lake.Config.Cache", "Lake.Config.MetaClasses"];
        meta ["Lake.Config.Meta"];
        steps [
            exported l_Lake_CacheServiceS3Config___fields,
            exported l_Lake_CacheServiceS3Config_instConfigInfo,
            exported l_Lake_CacheServiceReservoirConfig___fields,
            exported l_Lake_CacheServiceReservoirConfig_instConfigInfo,
            exported l_Lake_CacheConfig___fields,
            exported l_Lake_CacheConfig_instConfigFields,
            exported l_Lake_CacheConfig_instConfigInfo,
            exported l_Lake_LakeConfig___fields,
            exported l_Lake_LakeConfig_instConfigFields,
            exported l_Lake_LakeConfig_instConfigInfo,
        ];
    }
    "Lake.Config.LakefileConfig" {
        imports [
            "Lake.Config.Script",
            "Lake.Config.Dependency",
            "Lake.Config.PackageConfig",
            "Lake.Config.FacetConfig",
            "Lake.Config.TargetConfig",
        ];
    }
    "Lake.Config.Lang" {
        imports ["Init.Data.ToString.Basic"];
        steps [exported l_Lake_ConfigLang_default, exported l_Lake_instInhabitedConfigLang];
    }
    "Lake.Config.LeanConfig" {
        imports [
            "Lake.Build.Target.Basic",
            "Lake.Config.Dynlib",
            "Lake.Config.MetaClasses",
            "Lake.Config.Meta",
        ];
        meta ["Lake.Config.Meta"];
        steps [
            exported l_Lake_Backend_instInhabited,
            exported l_Lake_instInhabitedBuildType_default,
            exported l_Lake_instInhabitedBuildType,
            exported l_Lake_BuildType_instLT,
            exported l_Lake_BuildType_instLE,
            exported l_Lake_LeanConfig___fields,
            exported l_Lake_LeanConfig_instConfigFields,
            exported l_Lake_LeanConfig_instConfigInfo,
        ];
    }
    "Lake.Config.LeanExe" {
        imports ["Lake.Config.Module"];
    }
    "Lake.Config.LeanExeConfig" {
        imports ["Lake.Build.Facets", "Lake.Config.LeanConfig"];
        meta ["Lake.Config.Meta"];
        steps [
            exported l_Lake_LeanExeConfig___fields,
            exported l_Lake_LeanExeConfig_instConfigInfo,
        ];
    }
    "Lake.Config.LeanLib" {
        imports ["Lake.Config.ConfigTarget"];
    }
    "Lake.Config.LeanLibConfig" {
        imports [
            "Lean.Compiler.NameMangling",
            "Lake.Util.Casing",
            "Lake.Build.Facets",
            "Lake.Config.LeanConfig",
            "Lake.Config.Glob",
        ];
        meta ["Lake.Config.Meta"];
        steps [
            exported l_Lake_LeanLibConfig___fields,
            exported l_Lake_LeanLibConfig_instConfigInfo,
        ];
    }
    "Lake.Config.Meta" {
        imports [
            "Lake.Util.Binder",
            "Lake.Config.MetaClasses",
            "Lean.Parser.Command",
            "Lake.Util.Name",
        ];
        runtime ["Lake.Util.Binder", "Lake.Config.MetaClasses", "Lean.Parser.Command"];
        meta ["Lake.Util.Binder", "Lean.Parser.Command", "Lake.Util.Name"];
    }
    "Lake.Config.MetaClasses" {
        imports ["Lean.Data.NameMap.Basic"];
    }
    "Lake.Config.Module" {
        imports ["Lake.Config.LeanLib"];
        steps [exported l_Lake_ModuleSet_empty, exported l_Lake_OrdModuleSet_empty];
    }
    "Lake.Config.Monad" {
        imports ["Lake.Config.Workspace"];
    }
    "Lake.Config.Opaque" {
        imports ["Init.Prelude", "Lake.Util.OpaqueType"];
        meta ["Lake.Util.OpaqueType"];
        steps [exported l___private_Lake_Config_Opaque_0__Lake_OpaqueWorkspace_nonemptyType];
    }
    "Lake.Config.OutFormat" {
        imports ["Lean.Setup"];
    }
    "Lake.Config.Package" {
        imports [
            "Lake.Config.Cache",
            "Lake.Config.Script",
            "Lake.Config.ConfigDecl",
            "Lake.Config.Dependency",
            "Lake.Config.PackageConfig",
            "Lake.Config.LakeConfig",
            "Lake.Util.OrdHashSet",
        ];
        meta ["Lake.Util.OpaqueType"];
        steps [
            exported l_Lake_instInhabitedPackage_default,
            exported l_Lake_instInhabitedPackage,
            exported l_Lake_PackageSet_empty,
            exported l_Lake_OrdPackageSet_empty,
        ];
    }
    "Lake.Config.PackageConfig" {
        imports [
            "Init.Dynamic",
            "Lake.Util.Version",
            "Lake.Config.Pattern",
            "Lake.Config.LeanConfig",
            "Lake.Config.WorkspaceConfig",
        ];
        meta ["Lake.Config.Meta"];
        steps [
            exported l_Lake_PackageConfig___fields,
            exported l_Lake_PackageConfig_instConfigInfo,
        ];
    }
    "Lake.Config.Pattern" {
        imports [
            "Init.System.FilePath",
            "Std.Data.TreeMap.Basic",
            "Lean.Data.Name",
            "Lake.Util.Name",
        ];
        steps [
            exported l_Lake_instInhabitedPathPatDescr_default,
            exported l_Lake_instInhabitedPathPatDescr,
            exported l_Lake_versionTagPresets,
        ];
    }
    "Lake.Config.Script" {
        imports ["Init.Dynamic", "Init.System.IO", "Lake.Util.Exit", "Lake.Config.Context"];
    }
    "Lake.Config.TargetConfig" {
        imports ["Lake.Build.Fetch"];
        meta ["Lake.Util.OpaqueType"];
    }
    "Lake.Config.Workspace" {
        imports [
            "Lake.Config.Env",
            "Lake.Config.LeanExe",
            "Lake.Config.ExternLib",
            "Lake.Config.FacetConfig",
            "Lake.Config.TargetConfig",
        ];
        meta ["Lake.Util.OpaqueType"];
    }
    "Lake.Config.WorkspaceConfig" {
        imports ["Lake.Config.Defaults", "Lake.Config.MetaClasses", "Lake.Config.Meta"];
        meta ["Lake.Config.Meta"];
        steps [
            exported l_Lake_WorkspaceConfig___fields,
            exported l_Lake_WorkspaceConfig_instConfigFields,
            exported l_Lake_WorkspaceConfig_instConfigInfo,
            exported l_Lake_WorkspaceConfig_instEmptyCollection,
            exported l_Lake_instInhabitedWorkspaceConfig_default,
            exported l_Lake_instInhabitedWorkspaceConfig,
        ];
    }
    "Lake.DSL" {
        imports [
            "Lake.DSL.Attributes",
            "Lake.DSL.CacheService",
            "Lake.DSL.Config",
            "Lake.DSL.Key",
            "Lake.DSL.Meta",
            "Lake.DSL.Package",
            "Lake.DSL.Script",
            "Lake.DSL.Require",
            "Lake.DSL.Targets",
            "Lake.DSL.VerLit",
        ];
    }
    "Lake.DSL.Attributes" {
        imports ["Lake.DSL.AttributesCore"];
        steps [
            init l___private_Lake_DSL_Attributes_0__Lake_initFn_00___x40_Lake_DSL_Attributes_945171751____hygCtx___hyg_2_,
        ];
    }
    "Lake.DSL.AttributesCore" {
        imports ["Lake.Util.OrderedTagAttribute"];
        globals [
            l_Lake_packageAttr,
            l_Lake_packageDepAttr,
            l_Lake_postUpdateAttr,
            l_Lake_cacheServiceAttr,
            l_Lake_scriptAttr,
            l_Lake_defaultScriptAttr,
            l_Lake_leanLibAttr,
            l_Lake_leanExeAttr,
            l_Lake_externLibAttr,
            l_Lake_inputFileAttr,
            l_Lake_inputDirAttr,
            l_Lake_targetAttr,
            l_Lake_defaultTargetAttr,
            l_Lake_testDriverAttr,
            l_Lake_lintDriverAttr,
            l_Lake_moduleFacetAttr,
            l_Lake_packageFacetAttr,
            l_Lake_libraryFacetAttr,
        ];
        steps [
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_3272526623____hygCtx___hyg_2_ -> l_Lake_packageAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_2767938986____hygCtx___hyg_2_ -> l_Lake_packageDepAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_1620868245____hygCtx___hyg_2_ -> l_Lake_postUpdateAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_4165920059____hygCtx___hyg_2_ -> l_Lake_cacheServiceAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_3623187058____hygCtx___hyg_2_ -> l_Lake_scriptAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_2501670873____hygCtx___hyg_2_ -> l_Lake_defaultScriptAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_1207319905____hygCtx___hyg_2_ -> l_Lake_leanLibAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_3537518125____hygCtx___hyg_2_ -> l_Lake_leanExeAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_914944953____hygCtx___hyg_2_ -> l_Lake_externLibAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_2342384104____hygCtx___hyg_2_ -> l_Lake_inputFileAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_2316908844____hygCtx___hyg_2_ -> l_Lake_inputDirAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_2750287618____hygCtx___hyg_2_ -> l_Lake_targetAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_736500823____hygCtx___hyg_2_ -> l_Lake_defaultTargetAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_3062214538____hygCtx___hyg_2_ -> l_Lake_testDriverAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_587736814____hygCtx___hyg_2_ -> l_Lake_lintDriverAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_3793002438____hygCtx___hyg_2_ -> l_Lake_moduleFacetAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_1817870049____hygCtx___hyg_2_ -> l_Lake_packageFacetAttr,
            init l___private_Lake_DSL_AttributesCore_0__Lake_initFn_00___x40_Lake_DSL_AttributesCore_1787873690____hygCtx___hyg_2_ -> l_Lake_libraryFacetAttr,
        ];
    }
    "Lake.DSL.CacheService" {
        imports ["Lake.DSL.Syntax", "Lake.Config.Cache"];
        steps [
            builtin l___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand___regBuiltin___private_Lake_DSL_CacheService_0__Lake_DSL_elabCacheServiceCommand__1 "_private.Lake.DSL.CacheService.0.Lake.DSL.elabCacheServiceCommand" Declare,
        ];
    }
    "Lake.DSL.Config" {
        imports ["Lean.Elab.Term", "Lake.DSL.Extensions", "Lake.DSL.Syntax", "Lake.Util.Name"];
        steps [
            builtin l___private_Lake_DSL_Config_0__Lake_DSL_elabNameConst___regBuiltin___private_Lake_DSL_Config_0__Lake_DSL_elabNameConst__1 "_private.Lake.DSL.Config.0.Lake.DSL.elabNameConst" Declare,
            builtin l___private_Lake_DSL_Config_0__Lake_DSL_elabDirConst___regBuiltin___private_Lake_DSL_Config_0__Lake_DSL_elabDirConst__1 "_private.Lake.DSL.Config.0.Lake.DSL.elabDirConst" Declare,
            builtin l___private_Lake_DSL_Config_0__Lake_DSL_elabGetConfig___regBuiltin___private_Lake_DSL_Config_0__Lake_DSL_elabGetConfig__1 "_private.Lake.DSL.Config.0.Lake.DSL.elabGetConfig" Declare,
        ];
    }
    "Lake.DSL.DeclUtil" {
        imports ["Lake.Util.Binder", "Lake.Config.MetaClasses", "Lean.Elab.Command"];
    }
    "Lake.DSL.Extensions" {
        imports ["Lean.Environment"];
        globals [l_Lake_nameExt, l_Lake_dirExt, l_Lake_optsExt];
        steps [
            init l___private_Lake_DSL_Extensions_0__Lake_initFn_00___x40_Lake_DSL_Extensions_855666303____hygCtx___hyg_2_ -> l_Lake_nameExt,
            init l___private_Lake_DSL_Extensions_0__Lake_initFn_00___x40_Lake_DSL_Extensions_4018895451____hygCtx___hyg_2_ -> l_Lake_dirExt,
            init l___private_Lake_DSL_Extensions_0__Lake_initFn_00___x40_Lake_DSL_Extensions_3376486231____hygCtx___hyg_2_ -> l_Lake_optsExt,
        ];
    }
    "Lake.DSL.Key" {
        imports ["Lake.Build.Key", "Lake.DSL.Syntax"];
        steps [
            builtin l___private_Lake_DSL_Key_0__Lake_DSL_expandModuleTargetKeyLit___regBuiltin___private_Lake_DSL_Key_0__Lake_DSL_expandModuleTargetKeyLit__1 "_private.Lake.DSL.Key.0.Lake.DSL.expandModuleTargetKeyLit" Declare,
            builtin l___private_Lake_DSL_Key_0__Lake_DSL_expandPackageTargetKeyLit___regBuiltin___private_Lake_DSL_Key_0__Lake_DSL_expandPackageTargetKeyLit__1 "_private.Lake.DSL.Key.0.Lake.DSL.expandPackageTargetKeyLit" Declare,
        ];
    }
    "Lake.DSL.Meta" {
        imports ["Lean.ToExpr", "Lean.Elab.Eval", "Lake.DSL.Syntax"];
        steps [
            builtin l___private_Lake_DSL_Meta_0__Lake_DSL_elabMetaIf___regBuiltin___private_Lake_DSL_Meta_0__Lake_DSL_elabMetaIf__1 "_private.Lake.DSL.Meta.0.Lake.DSL.elabMetaIf" Declare,
            builtin l___private_Lake_DSL_Meta_0__Lake_DSL_elabRunIO___regBuiltin___private_Lake_DSL_Meta_0__Lake_DSL_elabRunIO__1 "_private.Lake.DSL.Meta.0.Lake.DSL.elabRunIO" Declare,
        ];
    }
    "Lake.DSL.Package" {
        imports ["Lake.DSL.Syntax", "Lake.Config.Package", "Lake.DSL.Extensions"];
        steps [
            builtin l___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_elabPackageCommand__1 "_private.Lake.DSL.Package.0.Lake.DSL.elabPackageCommand" Declare,
            builtin l___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl___regBuiltin___private_Lake_DSL_Package_0__Lake_DSL_expandPostUpdateDecl__1 "_private.Lake.DSL.Package.0.Lake.DSL.expandPostUpdateDecl" Declare,
        ];
    }
    "Lake.DSL.Require" {
        imports ["Lake.DSL.Syntax", "Lake.Config.Dependency"];
        steps [
            builtin l___private_Lake_DSL_Require_0__Lake_DSL_expandRequireDecl___regBuiltin___private_Lake_DSL_Require_0__Lake_DSL_expandRequireDecl__1 "_private.Lake.DSL.Require.0.Lake.DSL.expandRequireDecl" Declare,
        ];
    }
    "Lake.DSL.Script" {
        imports ["Init.Prelude", "Lake.Config.Package", "Lake.DSL.Attributes", "Lake.DSL.Syntax"];
        steps [
            builtin l___private_Lake_DSL_Script_0__Lake_DSL_expandScriptDecl___regBuiltin___private_Lake_DSL_Script_0__Lake_DSL_expandScriptDecl__1 "_private.Lake.DSL.Script.0.Lake.DSL.expandScriptDecl" Declare,
        ];
    }
    "Lake.DSL.Syntax" {
        imports ["Lake.DSL.DeclUtil"];
        meta_steps [
            exported l_Lake_DSL_packageCommand,
            exported l_Lake_DSL_postUpdateDecl,
            exported l_Lake_DSL_depName,
            exported l_Lake_DSL_depSpec,
            exported l_Lake_DSL_requireDecl,
            exported l_Lake_DSL_buildDeclSig,
            exported l_Lake_DSL_moduleFacetDecl,
            exported l_Lake_DSL_packageFacetDecl,
            exported l_Lake_DSL_libraryFacetDecl,
            exported l_Lake_DSL_targetCommand,
            exported l_Lake_DSL_leanLibCommand,
            exported l_Lake_DSL_leanExeCommand,
            exported l_Lake_DSL_inputFileCommand,
            exported l_Lake_DSL_inputDirCommand,
            exported l_Lake_DSL_externLibDeclSpec,
            exported l_Lake_DSL_externLibCommand,
            exported l_Lake_DSL_cacheServiceCommand,
            exported l_Lake_DSL_scriptDeclSpec,
            exported l_Lake_DSL_scriptDecl,
        ];
    }
    "Lake.DSL.Targets" {
        imports [
            "Lake.DSL.Syntax",
            "Lake.Config.TargetConfig",
            "Lake.Config.FacetConfig",
            "Lake.Build.Job.Register",
        ];
        steps [
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandModuleFacetDecl__1 "_private.Lake.DSL.Targets.0.Lake.DSL.expandModuleFacetDecl" Declare,
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandPackageFacetDecl__1 "_private.Lake.DSL.Targets.0.Lake.DSL.expandPackageFacetDecl" Declare,
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandLibraryFacetDecl__1 "_private.Lake.DSL.Targets.0.Lake.DSL.expandLibraryFacetDecl" Declare,
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandTargetCommand__1 "_private.Lake.DSL.Targets.0.Lake.DSL.expandTargetCommand" Declare,
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanLibCommand__1 "_private.Lake.DSL.Targets.0.Lake.DSL.elabLeanLibCommand" Declare,
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabLeanExeCommand__1 "_private.Lake.DSL.Targets.0.Lake.DSL.elabLeanExeCommand" Declare,
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputfileCommand__1 "_private.Lake.DSL.Targets.0.Lake.DSL.elabInputfileCommand" Declare,
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_elabInputDirCommand__1 "_private.Lake.DSL.Targets.0.Lake.DSL.elabInputDirCommand" Declare,
            builtin l___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand___regBuiltin___private_Lake_DSL_Targets_0__Lake_DSL_expandExternLibCommand__1 "_private.Lake.DSL.Targets.0.Lake.DSL.expandExternLibCommand" Declare,
        ];
    }
    "Lake.DSL.VerLit" {
        imports [
            "Lean.ToExpr",
            "Lake.Util.Version",
            "Lake.Config.Dependency",
            "Lake.DSL.Syntax",
            "Lean.Meta.Eval",
        ];
        steps [
            exported l_Lake_DSL_instToExprSemVerCore,
            exported l_Lake_DSL_instToExprStdVer,
            exported l_Lake_DSL_instToExprComparatorOp,
            exported l_Lake_DSL_instToExprVerComparator,
            exported l_Lake_DSL_instToExprVerRange,
            exported l_Lake_DSL_instToExprInputVer,
            builtin l___private_Lake_DSL_VerLit_0__Lake_DSL_elabEvalVersion___regBuiltin___private_Lake_DSL_VerLit_0__Lake_DSL_elabEvalVersion__1 "_private.Lake.DSL.VerLit.0.Lake.DSL.elabEvalVersion" Declare,
            builtin l___private_Lake_DSL_VerLit_0__Lake_DSL_expandVerLit___regBuiltin___private_Lake_DSL_VerLit_0__Lake_DSL_expandVerLit__1 "_private.Lake.DSL.VerLit.0.Lake.DSL.expandVerLit" Declare,
        ];
    }
    "Lake.Load" {
        imports [
            "Lake.Load.Config",
            "Lake.Load.Lean",
            "Lake.Load.Materialize",
            "Lake.Load.Package",
            "Lake.Load.Resolve",
            "Lake.Load.Workspace",
        ];
    }
    "Lake.Load.Config" {
        imports [
            "Lake.Config.Env",
            "Lake.Config.Lang",
            "Lake.Config.LakeConfig",
            "Lake.Load.Manifest",
        ];
    }
    "Lake.Load.Lean" {
        imports [
            "Lake.Config.Package",
            "Lake.Config.LakefileConfig",
            "Lake.Load.Config",
            "Lake.Load.Lean.Elab",
            "Lake.Load.Lean.Eval",
        ];
    }
    "Lake.Load.Lean.Elab" {
        imports [
            "Lake.Load.Config",
            "Lean.Elab.Frontend",
            "Lake.DSL.Extensions",
            "Lake.DSL.AttributesCore",
        ];
        runtime [
            "Lake.Load.Config",
            "Lean.Compiler.IR.CompilerM",
            "Lean.Elab.Frontend",
            "Lake.DSL.Extensions",
            "Lake.DSL.AttributesCore",
        ];
        globals [l___private_Lake_Load_Lean_Elab_0__Lake_importEnvCache];
        steps [
            init l___private_Lake_Load_Lean_Elab_0__Lake_initFn_00___x40_Lake_Load_Lean_Elab_851604885____hygCtx___hyg_2_ -> l___private_Lake_Load_Lean_Elab_0__Lake_importEnvCache,
            exported l___private_Lake_Load_Lean_Elab_0__Lake_importConfigFileCore_lakeExts,
        ];
        extern_boxed [
            l___private_Lake_Load_Lean_Elab_0__Lake_addToEnv___boxed = lake_environment_add(O, O) -> O;
        ];
    }
    "Lake.Load.Lean.Eval" {
        imports [
            "Lake.Config.Workspace",
            "Lake.Config.LakefileConfig",
            "Lean.DocString",
            "Lake.DSL.AttributesCore",
        ];
    }
    "Lake.Load.Manifest" {
        imports [
            "Lake.Util.Version",
            "Lake.Config.Defaults",
            "Lake.Util.Git",
            "Lake.Util.FilePath",
            "Lake.Util.JsonObject",
        ];
        steps [
            exported l_Lake_instInhabitedPackageEntry_default,
            exported l_Lake_instInhabitedPackageEntry,
        ];
    }
    "Lake.Load.Materialize" {
        imports ["Lake.Config.Env", "Lake.Load.Manifest", "Lake.Config.Package", "Lake.Reservoir"];
        steps [
            exported l_Lake_instInhabitedMaterializedDep_default,
            exported l_Lake_instInhabitedMaterializedDep,
        ];
    }
    "Lake.Load.Package" {
        imports [
            "Lake.Load.Config",
            "Lake.Config.Package",
            "Lake.Config.LakefileConfig",
            "Lake.Load.Lean",
            "Lake.Load.Toml",
        ];
    }
    "Lake.Load.Resolve" {
        imports [
            "Lake.Config.Workspace",
            "Lake.Load.Manifest",
            "Lake.Util.StoreInsts",
            "Lake.Config.Monad",
            "Lake.Load.Materialize",
            "Lake.Load.Lean.Eval",
            "Lake.Load.Package",
        ];
        steps [exported l___private_Lake_Load_Resolve_0__Lake_restartCode];
    }
    "Lake.Load.Toml" {
        imports [
            "Lake.Config.Package",
            "Lake.Config.LakefileConfig",
            "Lake.Load.Config",
            "Lake.Toml.Decode",
            "Lake.Toml.Load",
        ];
        meta [
            "Lake.Config.LakeConfig",
            "Lake.Config.InputFileConfig",
            "Lake.Config.LeanExeConfig",
            "Lake.Config.LeanLibConfig",
            "Lake.Config.PackageConfig",
        ];
        steps [
            exported l___private_Lake_Load_Toml_0__Lake_CacheConfig_instConfigTomlInfo,
            exported l___private_Lake_Load_Toml_0__Lake_LakeConfig_instConfigTomlInfo,
            exported l___private_Lake_Load_Toml_0__Lake_LeanConfig_instConfigTomlInfo,
            exported l___private_Lake_Load_Toml_0__Lake_WorkspaceConfig_instConfigTomlInfo,
        ];
    }
    "Lake.Load.Workspace" {
        imports [
            "Lake.Load.Config",
            "Lake.Config.Workspace",
            "Lake.Load.Resolve",
            "Lake.Build.InitFacets",
        ];
    }
    "Lake.Reservoir" {
        imports [
            "Init.Control.Except",
            "Init.Control.Option",
            "Lake.Util.JsonObject",
            "Lake.Util.Version",
            "Lake.Config.Env",
        ];
    }
    "Lake.Toml" {
        imports [
            "Lake.Toml.Data",
            "Lake.Toml.Decode",
            "Lake.Toml.Elab",
            "Lake.Toml.Encode",
            "Lake.Toml.Load",
        ];
    }
    "Lake.Toml.Data" {
        imports ["Lake.Toml.Data.DateTime", "Lake.Toml.Data.Dict", "Lake.Toml.Data.Value"];
    }
    "Lake.Toml.Data.DateTime" {
        imports ["Lake.Util.Date"];
        steps [
            exported l_Lake_Toml_instInhabitedDateTime_default,
            exported l_Lake_Toml_instInhabitedDateTime,
        ];
    }
    "Lake.Toml.Data.Dict" {
        imports ["Lean.Data.NameMap.Basic", "Init.Data.Nat.Fold"];
    }
    "Lake.Toml.Data.Value" {
        imports ["Init.Data.Float.Float", "Lake.Toml.Data.Dict", "Lake.Toml.Data.DateTime"];
        steps [exported l_Lake_Toml_Table_empty];
    }
    "Lake.Toml.Decode" {
        imports ["Init.System.FilePath", "Lake.Toml.Data"];
    }
    "Lake.Toml.Elab" {
        imports ["Lake.Toml.Elab.Value", "Lake.Toml.Elab.Expression"];
    }
    "Lake.Toml.Elab.Expression" {
        imports ["Lake.Toml.Elab.Value"];
        meta ["Lake.Toml.Grammar"];
        steps [
            exported l___private_Lake_Toml_Elab_Expression_0__Lake_Toml_instInhabitedKeyTy,
            exported l_Lake_Toml_instInhabitedKeyTy_default,
        ];
    }
    "Lake.Toml.Elab.Value" {
        imports ["Lake.Toml.Data.Value", "Lake.Toml.Grammar"];
        meta ["Lake.Toml.Grammar"];
    }
    "Lake.Toml.Encode" {
        imports ["Lake.Util.FilePath", "Lake.Toml.Data.Value"];
    }
    "Lake.Toml.Grammar" {
        imports ["Lake.Toml.ParserUtil"];
        steps [
            exported l_Lake_Toml_trailingWs,
            exported l_Lake_Toml_trailingSep,
            exported l_Lake_Toml_unquotedKey,
            exported l_Lake_Toml_basicString,
            exported l_Lake_Toml_literalString,
            exported l_Lake_Toml_mlBasicString,
            exported l_Lake_Toml_mlLiteralString,
            exported l_Lake_Toml_quotedKey,
            exported l_Lake_Toml_simpleKey,
            exported l_Lake_Toml_key_formatter___closed__0___boxed__const__1,
            exported l_Lake_Toml_key,
            exported l_Lake_Toml_stdTable_formatter___closed__0___boxed__const__1,
            exported l_Lake_Toml_stdTable_formatter___closed__5___boxed__const__1,
            exported l_Lake_Toml_stdTable,
            exported l_Lake_Toml_arrayTable,
            exported l_Lake_Toml_table,
            exported l___private_Lake_Toml_Grammar_0__Lake_Toml_keyvalCore_formatter___closed__0___boxed__const__1,
            exported l_Lake_Toml_header,
            exported l_Lake_Toml_string,
            exported l_Lake_Toml_true,
            exported l_Lake_Toml_false,
            exported l_Lake_Toml_boolean,
            exported l_Lake_Toml_numeralAntiquot,
            exported l_Lake_Toml_numeral,
            exported l_Lake_Toml_float,
            exported l_Lake_Toml_decInt,
            exported l_Lake_Toml_binNum,
            exported l_Lake_Toml_octNum,
            exported l_Lake_Toml_hexNum,
            exported l_Lake_Toml_dateTime,
            exported l_Lake_Toml_val,
            exported l_Lake_Toml_array,
            exported l_Lake_Toml_inlineTable,
            exported l_Lake_Toml_keyval,
            exported l_Lake_Toml_expression,
            exported l_Lake_Toml_toml,
        ];
    }
    "Lake.Toml.Load" {
        imports [
            "Lean.Parser.Types",
            "Lake.Toml.Data.Value",
            "Lake.Toml.Elab",
            "Lake.Util.Message",
        ];
    }
    "Lake.Toml.ParserUtil" {
        imports [
            "Lean.PrettyPrinter.Formatter",
            "Lean.PrettyPrinter.Parenthesizer",
            "Lean.Parser",
        ];
    }
    "Lake.Util" {
        imports [
            "Lake.Util.Binder",
            "Lake.Util.Casing",
            "Lake.Util.Cli",
            "Lake.Util.Cycle",
            "Lake.Util.Date",
            "Lake.Util.EquipT",
            "Lake.Util.Error",
            "Lake.Util.EStateT",
            "Lake.Util.Exit",
            "Lake.Util.Family",
            "Lake.Util.FilePath",
            "Lake.Util.Git",
            "Lake.Util.IO",
            "Lake.Util.JsonObject",
            "Lake.Util.Lock",
            "Lake.Util.MainM",
            "Lake.Util.Message",
            "Lake.Util.Name",
            "Lake.Util.NativeLib",
            "Lake.Util.Opaque",
            "Lake.Util.OrderedTagAttribute",
            "Lake.Util.OrdHashSet",
            "Lake.Util.Reservoir",
            "Lake.Util.Store",
            "Lake.Util.StoreInsts",
            "Lake.Util.Task",
            "Lake.Util.Url",
            "Lake.Util.Version",
        ];
    }
    "Lake.Util.Binder" {
        imports ["Lean.Parser.Term"];
        meta ["Lean.Parser.Term"];
        steps [exported l_Lake_binder];
    }
    "Lake.Util.Casing" {
        imports ["Init.Data.String.Basic", "Init.Data.String.Modify", "Init.Data.String.Search"];
    }
    "Lake.Util.Cli" {
        imports [
            "Init.Data.String.TakeDrop",
            "Init.Data.String.Search",
            "Init.Data.String.Length",
        ];
    }
    "Lake.Util.Cycle" {
        imports ["Init.Data.ToString.Basic", "Init.Meta", "Init.Data.ToString.Name"];
        runtime ["Init.Data.ToString.Basic", "Init.Data.ToString.Name"];
    }
    "Lake.Util.Date" {
        imports ["Init.Data.Ord.Basic", "Lean.Data.Json", "Lake.Util.String"];
        steps [exported l_Lake_Date_instLT, exported l_Lake_Date_instLE];
    }
    "Lake.Util.EStateT" {
        imports ["Init.Control.State"];
    }
    "Lake.Util.EquipT" {
        imports ["Init.Control.Except"];
    }
    "Lake.Util.Error" {
        imports ["Init.System.IO"];
    }
    "Lake.Util.Exit" {
        imports ["Init.Notation", "Init.Data.UInt.BasicAux"];
    }
    "Lake.Util.Family" {
        imports ["Init.Data.ToString.Name"];
        runtime ["Init.Data.ToString.Basic", "Init.Data.ToString.Name"];
        meta ["Init.Data.ToString.Name"];
    }
    "Lake.Util.FilePath" {
        imports ["Lean.Data.Json"];
    }
    "Lake.Util.Git" {
        imports [
            "Init.Data.ToString.Basic",
            "Init.Meta",
            "Init.Data.ToString.Name",
            "Lake.Util.Proc",
            "Lake.Util.String",
        ];
        runtime [
            "Init.Data.ToString.Basic",
            "Init.Data.ToString.Name",
            "Lake.Util.Proc",
            "Lake.Util.String",
        ];
    }
    "Lake.Util.IO" {
        imports ["Init.System.IO"];
    }
    "Lake.Util.JsonObject" {
        imports ["Lean.Data.Json"];
        steps [exported l_Lake_JsonObject_empty];
    }
    "Lake.Util.Lift" {
        imports ["Init.System.IO"];
    }
    "Lake.Util.Lock" {
        imports ["Init.System.IO"];
    }
    "Lake.Util.Log" {
        imports [
            "Lean.Data.Json",
            "Lake.Util.Error",
            "Lake.Util.EStateT",
            "Lean.Message",
            "Lake.Util.Lift",
        ];
        steps [
            exported l_Lake_instLTVerbosity,
            exported l_Lake_instLEVerbosity,
            exported l_Lake_instInhabitedVerbosity,
            exported l_Lake_instInhabitedLogLevel_default,
            exported l_Lake_instInhabitedLogLevel,
            exported l_Lake_instLTLogLevel,
            exported l_Lake_instLELogLevel,
            exported l_Lake_Log_instInhabitedPos_default,
            exported l_Lake_Log_instInhabitedPos,
            exported l_Lake_instOfNatPos,
            exported l_Lake_instLTPos,
            exported l_Lake_instLEPos,
            exported l_Lake_LoggerIO_instMonadLiftLogIO,
        ];
    }
    "Lake.Util.MainM" {
        imports ["Lake.Util.Log", "Lake.Util.Exit"];
        steps [
            exported l_Lake_MainM_tryCatchError___redArg___boxed__const__1,
            exported l_Lake_MainM_failure___redArg___boxed__const__1,
            exported l___private_Lake_Util_MainM_0__Lake_MainM_instAlternative,
        ];
    }
    "Lake.Util.Message" {
        imports ["Lean.Parser.Basic"];
    }
    "Lake.Util.Name" {
        imports ["Lean.Data.Json", "Lake.Util.RBArray"];
    }
    "Lake.Util.NativeLib" {
        imports ["Init.System.IO"];
        steps [exported l_Lake_sharedLibExt, exported l_Lake_sharedLibPathEnvVar];
    }
    "Lake.Util.Opaque" {
        imports ["Init.Prelude", "Init.Tactics"];
        steps [exported l___private_Lake_Util_Opaque_0__Lake_POpaque_nonemptyType];
    }
    "Lake.Util.OpaqueType" {
        imports ["Lake.Util.Binder"];
        runtime ["Init.Prelude"];
        meta ["Lake.Util.Binder"];
    }
    "Lake.Util.OrdHashSet" {
        imports ["Std.Data.HashSet.Basic"];
    }
    "Lake.Util.OrderedTagAttribute" {
        imports ["Lean.Attributes"];
        steps [
            exported l_Lake_instInhabitedOrderedTagAttribute_default,
            exported l_Lake_instInhabitedOrderedTagAttribute,
        ];
        meta_steps [exported l_Lake_registerOrderedTagAttribute___auto__1];
    }
    "Lake.Util.Proc" {
        imports ["Lake.Util.Log"];
    }
    "Lake.Util.RBArray" {
        imports ["Std.Data.TreeMap.Basic"];
    }
    "Lake.Util.Reservoir" {
        imports ["Lake.Util.JsonObject"];
    }
    "Lake.Util.Store" {
        imports ["Init.Notation"];
    }
    "Lake.Util.StoreInsts" {
        imports [
            "Init.Data.List.BasicAux",
            "Init.Data.List.Control",
            "Init.BinderPredicates",
            "Init.Grind.Annotated",
            "Init.TacticsExtra",
            "Init.Data.Nat.Log2",
            "Init.Data.Nat.MinMax",
            "Init.Omega",
            "Init.Data.Array.Lemmas",
            "Init.Data.Ord.Array",
            "Init.Data.Order.PackageFactories",
            "Lean.Data.NameMap.Basic",
            "Lake.Util.RBArray",
            "Lake.Util.Family",
            "Lake.Util.Store",
        ];
    }
    "Lake.Util.String" {
        imports [
            "Init.Data.ToString.Basic",
            "Init.Data.UInt.Lemmas",
            "Init.Data.String.Basic",
            "Init.Data.Nat.Fold",
            "Init.Data.String.Length",
        ];
    }
    "Lake.Util.Task" {
        imports ["Init.Control.Option", "Init.Control.Except"];
    }
    "Lake.Util.Url" {
        imports ["Lake.Util.Log", "Lake.Util.JsonObject", "Lake.Util.Proc"];
    }
    "Lake.Util.Version" {
        imports ["Lean.Data.Json", "Lake.Util.Date", "Lean.Data.Trie"];
        steps [
            exported l_Lake_SemVerCore_instLT,
            exported l_Lake_SemVerCore_instLE,
            exported l_Lake_StdVer_instLT,
            exported l_Lake_StdVer_instLE,
            exported l_Lake_ToolchainVer_instLT,
            exported l_Lake_ToolchainVer_instLE,
            exported l_Lake_instInhabitedComparatorOp_default,
            exported l_Lake_instInhabitedComparatorOp,
            exported l___private_Lake_Util_Version_0__Lake_ComparatorOp_parseM_trie,
        ];
    }
    "Lake.Version" {
        imports [
            "Init.Prelude",
            "Init.Data.ToString.Basic",
            "Init.Meta",
            "Init.Data.ToString.Name",
        ];
        runtime ["Init.Prelude", "Init.Data.ToString.Basic", "Init.Data.ToString.Name"];
        steps [
            exported l_Lake_version_major,
            exported l_Lake_version_minor,
            exported l_Lake_version_patch,
            exported l_Lake_version_isRelease,
            exported l_Lake_version_specialDesc,
            exported l_Lake_versionString,
            exported l_Lake_uiVersionString,
        ];
    }
}
