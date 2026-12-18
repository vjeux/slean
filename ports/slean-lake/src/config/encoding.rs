//! Lake's configuration encoders (`T.mkDeclFields`, `Lake.CLI.Translate.Lean`; `T.toToml`,
//! `Lake.CLI.Translate.Toml`) and TOML decoders (`T.decodeToml`, `Lake.Load.Toml`), the functions
//! `gen_lean_encoders%`, `gen_toml_encoders%` and `gen_toml_decoders%` elaborate
//! (`src/lake/Lake/CLI/Translate/{Lean,Toml}.lean`, `src/lake/Lake/Load/Toml.lean`, Copyright (c)
//! 2024 Mac Malone, Apache 2.0): one `#[derive(LakeConfig)]` description per configuration type,
//! each field's strategy and the instance objects its step names (spec 016).

#![allow(clippy::redundant_clone)]

use lean_obj::Obj;

lean_obj::import! {
    fn array_inst_beq(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Array_instBEq";
    fn lake_cache_service_reservoir_config_api_endpoint_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_CacheServiceReservoirConfig_apiEndpoint_instConfigField";
    fn lake_cache_service_reservoir_config_inst_empty_collection(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_CacheServiceReservoirConfig_instEmptyCollection";
    fn lake_cache_service_s3_config_artifact_endpoint_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_CacheServiceS3Config_artifactEndpoint_instConfigField";
    fn lake_cache_service_s3_config_has_package_scopes_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_CacheServiceS3Config_hasPackageScopes_instConfigField";
    fn lake_cache_service_s3_config_inst_empty_collection(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_CacheServiceS3Config_instEmptyCollection";
    fn lake_cache_service_s3_config_revision_endpoint_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_CacheServiceS3Config_revisionEndpoint_instConfigField";
    fn lake_input_dir_config_filter_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_InputDirConfig_filter_instConfigField";
    fn lake_input_dir_config_inst_empty_collection(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_InputDirConfig_instEmptyCollection";
    fn lake_input_dir_config_path_inst_config_field(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_InputDirConfig_path_instConfigField";
    fn lake_input_dir_config_text_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_InputDirConfig_text_instConfigField";
    fn lake_input_file_config_inst_empty_collection(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_InputFileConfig_instEmptyCollection";
    fn lake_input_file_config_path_inst_config_field(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_InputFileConfig_path_instConfigField";
    fn lake_input_file_config_text_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_InputFileConfig_text_instConfigField";
    fn lake_lean_exe_config_exe_name_inst_config_field(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanExeConfig_exeName_instConfigField";
    fn lake_lean_exe_config_extra_dep_targets_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanExeConfig_extraDepTargets_instConfigField";
    fn lake_lean_exe_config_inst_empty_collection(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanExeConfig_instEmptyCollection";
    fn lake_lean_exe_config_needs_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanExeConfig_needs_instConfigField";
    fn lake_lean_exe_config_root_inst_config_field(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanExeConfig_root_instConfigField";
    fn lake_lean_exe_config_src_dir_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanExeConfig_srcDir_instConfigField";
    fn lake_lean_exe_config_support_interpreter_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanExeConfig_supportInterpreter_instConfigField";
    fn lake_lean_exe_config_to_lean_config_inst_config_parent(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanExeConfig_toLeanConfig_instConfigParent";
    fn lake_lean_lib_config_allow_import_all_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_allowImportAll_instConfigField";
    fn lake_lean_lib_config_default_facets_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_defaultFacets_instConfigField";
    fn lake_lean_lib_config_extra_dep_targets_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_extraDepTargets_instConfigField";
    fn lake_lean_lib_config_globs_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_globs_instConfigField";
    fn lake_lean_lib_config_inst_empty_collection(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_instEmptyCollection";
    fn lake_lean_lib_config_lib_name_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_libName_instConfigField";
    fn lake_lean_lib_config_lib_prefix_on_windows_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_libPrefixOnWindows_instConfigField";
    fn lake_lean_lib_config_needs_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_needs_instConfigField";
    fn lake_lean_lib_config_precompile_library_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_precompileLibrary_instConfigField";
    fn lake_lean_lib_config_precompile_modules_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_precompileModules_instConfigField";
    fn lake_lean_lib_config_roots_inst_config_field(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_roots_instConfigField";
    fn lake_lean_lib_config_src_dir_inst_config_field(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_srcDir_instConfigField";
    fn lake_lean_lib_config_to_lean_config_inst_config_parent(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_LeanLibConfig_toLeanConfig_instConfigParent";
    fn lake_package_config_allow_import_all_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_allowImportAll_instConfigField";
    fn lake_package_config_bin_dir_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_binDir_instConfigField";
    fn lake_package_config_bootstrap_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_bootstrap_instConfigField";
    fn lake_package_config_build_archive_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_buildArchive_instConfigField";
    fn lake_package_config_build_archive_q_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_buildArchive_x3f_instConfigField";
    fn lake_package_config_build_dir_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_buildDir_instConfigField";
    fn lake_package_config_builtin_lint_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_builtinLint_instConfigField";
    fn lake_package_config_builtin_lint_q_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_builtinLint_x3f_instConfigField";
    fn lake_package_config_checks_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_checks_instConfigField";
    fn lake_package_config_description_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_description_instConfigField";
    fn lake_package_config_download_cache_service_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_downloadCacheService_instConfigField";
    fn lake_package_config_download_cache_service_q_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_downloadCacheService_x3f_instConfigField";
    fn lake_package_config_enable_artifact_cache_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_enableArtifactCache_instConfigField";
    fn lake_package_config_enable_artifact_cache_q_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_enableArtifactCache_x3f_instConfigField";
    fn lake_package_config_extra_dep_targets_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_extraDepTargets_instConfigField";
    fn lake_package_config_fixed_toolchain_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_fixedToolchain_instConfigField";
    fn lake_package_config_homepage_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_homepage_instConfigField";
    fn lake_package_config_inst_empty_collection(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_instEmptyCollection";
    fn lake_package_config_ir_dir_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_irDir_instConfigField";
    fn lake_package_config_keywords_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_keywords_instConfigField";
    fn lake_package_config_lean_lib_dir_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_leanLibDir_instConfigField";
    fn lake_package_config_lib_prefix_on_windows_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_libPrefixOnWindows_instConfigField";
    fn lake_package_config_license_files_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_licenseFiles_instConfigField";
    fn lake_package_config_license_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_license_instConfigField";
    fn lake_package_config_lint_driver_args_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_lintDriverArgs_instConfigField";
    fn lake_package_config_lint_driver_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_lintDriver_instConfigField";
    fn lake_package_config_more_global_server_args_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_moreGlobalServerArgs_instConfigField";
    fn lake_package_config_more_server_args_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_moreServerArgs_instConfigField";
    fn lake_package_config_native_lib_dir_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_nativeLibDir_instConfigField";
    fn lake_package_config_precompile_modules_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_precompileModules_instConfigField";
    fn lake_package_config_prefer_release_build_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_preferReleaseBuild_instConfigField";
    fn lake_package_config_readme_file_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_readmeFile_instConfigField";
    fn lake_package_config_release_repo_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_releaseRepo_instConfigField";
    fn lake_package_config_release_repo_q_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_releaseRepo_x3f_instConfigField";
    fn lake_package_config_reservoir_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_reservoir_instConfigField";
    fn lake_package_config_restore_all_artifacts_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_restoreAllArtifacts_instConfigField";
    fn lake_package_config_restore_all_artifacts_q_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_restoreAllArtifacts_x3f_instConfigField";
    fn lake_package_config_src_dir_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_srcDir_instConfigField";
    fn lake_package_config_test_driver_args_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_testDriverArgs_instConfigField";
    fn lake_package_config_test_driver_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_testDriver_instConfigField";
    fn lake_package_config_test_runner_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_testRunner_instConfigField";
    fn lake_package_config_to_lean_config_inst_config_parent(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_toLeanConfig_instConfigParent";
    fn lake_package_config_to_workspace_config_inst_config_parent(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_toWorkspaceConfig_instConfigParent";
    fn lake_package_config_version_inst_config_field(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_PackageConfig_version_instConfigField";
    fn lake_toml_table_inst_smart_insert_option_of_to_toml(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_Toml_Table_instSmartInsertOptionOfToToml";
    fn lake_toml_value_inst_decode_toml_array(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_Toml_Value_instDecodeTomlArray";
    fn lake_toml_inst_smart_insert_array_of_to_toml(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_Toml_instSmartInsertArrayOfToToml";
    fn lake_toml_inst_smart_insert_of_to_toml_q(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_Toml_instSmartInsertOfToToml_x3f";
    fn lake_inst_config_field_of_config_parent(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: &lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj, a5: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instConfigFieldOfConfigParent";
    fn lake_inst_decode_field_lean_lib_config_mk_str1(a0: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instDecodeFieldLeanLibConfigMkStr1";
    fn lake_inst_decode_field_lean_lib_config_mk_str1_1(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instDecodeFieldLeanLibConfigMkStr1__1";
    fn lake_inst_decode_field_package_config_mk_str1(a0: &lean_obj::Obj, a1: &lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instDecodeFieldPackageConfigMkStr1";
    fn lake_inst_decode_toml_option(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instDecodeTomlOption";
    fn lake_inst_decode_toml_pattern_of_is_pattern(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj, a3: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instDecodeTomlPatternOfIsPattern";
    fn lake_inst_decode_toml_target(a0: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instDecodeTomlTarget";
    fn lake_inst_to_toml_array(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instToTomlArray";
    fn lake_inst_to_toml_q_of_to_toml(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instToToml_x3fOfToToml";
    fn lake_inst_to_toml_q_pattern(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_Lake_instToToml_x3fPattern";
    fn lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(a0: lean_obj::Obj, a1: &lean_obj::Obj, a2: &lean_obj::Obj, a3: lean_obj::Obj, a4: lean_obj::Obj) -> lean_obj::Obj = "l_Lean_instQuoteOfCoeHTCTTSyntaxConsSyntaxNodeKindNil";
    fn lean_enc_inst_to_lean_array_mk_str1(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanArrayMkStr1";
    fn lean_enc_inst_to_lean_of_quote(a0: lean_obj::Obj, a1: &lean_obj::Obj, a2: &lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanOfQuote";
    fn lean_enc_inst_to_lean_target_mk_str1(a0: lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanTargetMkStr1";
    fn lean_enc_inst_to_lean_q_of_to_lean_mk_str1(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLean_x3fOfToLeanMkStr1";
    fn lean_enc_inst_to_lean_q_pattern_descr(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLean_x3fPatternDescr";
    fn lean_enc_inst_to_lean_q_pattern_of_pattern_descr(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLean_x3fPatternOfPatternDescr";
    fn toml_enc_inst_encode_field_lean_lib_config_mk_str1_array_name(a0: &lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Toml_0__Lake_instEncodeFieldLeanLibConfigMkStr1ArrayName";
    fn toml_enc_inst_encode_field_of_to_toml(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: &lean_obj::Obj, a3: &lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Toml_0__Lake_instEncodeFieldOfToToml";
    fn toml_enc_inst_to_toml_target(a0: lean_obj::Obj) -> lean_obj::Obj = "l___private_Lake_CLI_Translate_Toml_0__Lake_instToTomlTarget";
    fn inst_beq_of_decidable_eq(a0: lean_obj::Obj, a1: lean_obj::Obj) -> lean_obj::Obj = "l_instBEqOfDecidableEq";
    fn inst_coe_htc_of_coe_otc(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_instCoeHTCOfCoeOTC";
    fn inst_coe_htct_of_coe_htc(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_instCoeHTCTOfCoeHTC";
    fn inst_coe_otc_of_coe_tc(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_instCoeOTCOfCoeTC";
    fn inst_coe_tc_of_coe_1(a0: lean_obj::Obj, a1: lean_obj::Obj, a2: lean_obj::Obj) -> lean_obj::Obj = "l_instCoeTCOfCoe__1";
    pap fn pap_bool_dec_eq_boxed() -> lean_obj::closure::Closure = "l_Bool_decEq___boxed" / 2;
    pap fn pap_lake_inst_decidable_eq_backend_boxed() -> lean_obj::closure::Closure = "l_Lake_instDecidableEqBackend___boxed" / 2;
    pap fn pap_lake_inst_decidable_eq_build_type_boxed() -> lean_obj::closure::Closure = "l_Lake_instDecidableEqBuildType___boxed" / 2;
    pap fn pap_lake_inst_decidable_eq_glob_boxed() -> lean_obj::closure::Closure = "l_Lake_instDecidableEqGlob___boxed" / 2;
    pap fn pap_lake_inst_decidable_eq_std_ver_boxed() -> lean_obj::closure::Closure = "l_Lake_instDecidableEqStdVer___boxed" / 2;
}

lean_obj::global! {
    pub static LAKE_CACHE_CONFIG_DEFAULT_SERVICE_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_CacheConfig_defaultService_instConfigField";
    pub static LAKE_CACHE_CONFIG_DEFAULT_UPLOAD_SERVICE_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_CacheConfig_defaultUploadService_instConfigField";
    pub static LAKE_CACHE_CONFIG_INST_DECODE_TOML: lean_obj::Obj = "l_Lake_CacheConfig_instDecodeToml";
    pub static LAKE_CACHE_CONFIG_INST_EMPTY_COLLECTION: lean_obj::Obj = "l_Lake_CacheConfig_instEmptyCollection";
    pub static LAKE_CACHE_CONFIG_SERVICE_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_CacheConfig_service_instConfigField";
    pub static LAKE_LAKE_CONFIG_CACHE_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LakeConfig_cache_instConfigField";
    pub static LAKE_LAKE_CONFIG_INST_EMPTY_COLLECTION: lean_obj::Obj = "l_Lake_LakeConfig_instEmptyCollection";
    pub static LAKE_LEAN_CONFIG_ALLOW_NON_MODULES_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_allowNonModules_instConfigField";
    pub static LAKE_LEAN_CONFIG_BACKEND_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_backend_instConfigField";
    pub static LAKE_LEAN_CONFIG_BUILD_TYPE_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_buildType_instConfigField";
    pub static LAKE_LEAN_CONFIG_DYNLIBS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_dynlibs_instConfigField";
    pub static LAKE_LEAN_CONFIG_INST_EMPTY_COLLECTION: lean_obj::Obj = "l_Lake_LeanConfig_instEmptyCollection";
    pub static LAKE_LEAN_CONFIG_LEAN_OPTIONS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_leanOptions_instConfigField";
    pub static LAKE_LEAN_CONFIG_MORE_LEAN_ARGS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_moreLeanArgs_instConfigField";
    pub static LAKE_LEAN_CONFIG_MORE_LEANC_ARGS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_moreLeancArgs_instConfigField";
    pub static LAKE_LEAN_CONFIG_MORE_LINK_ARGS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_moreLinkArgs_instConfigField";
    pub static LAKE_LEAN_CONFIG_MORE_LINK_LIBS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_moreLinkLibs_instConfigField";
    pub static LAKE_LEAN_CONFIG_MORE_LINK_OBJS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_moreLinkObjs_instConfigField";
    pub static LAKE_LEAN_CONFIG_MORE_SERVER_OPTIONS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_moreServerOptions_instConfigField";
    pub static LAKE_LEAN_CONFIG_PLATFORM_INDEPENDENT_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_platformIndependent_instConfigField";
    pub static LAKE_LEAN_CONFIG_PLUGINS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_plugins_instConfigField";
    pub static LAKE_LEAN_CONFIG_PRECOMPILE_IMPORTS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_precompileImports_instConfigField";
    pub static LAKE_LEAN_CONFIG_REQUIRES_MODULE_SYSTEM_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_requiresModuleSystem_instConfigField";
    pub static LAKE_LEAN_CONFIG_WEAK_LEAN_ARGS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_weakLeanArgs_instConfigField";
    pub static LAKE_LEAN_CONFIG_WEAK_LEANC_ARGS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_weakLeancArgs_instConfigField";
    pub static LAKE_LEAN_CONFIG_WEAK_LINK_ARGS_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_LeanConfig_weakLinkArgs_instConfigField";
    pub static LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL: lean_obj::Obj = "l_Lake_Toml_Value_instDecodeTomlBool";
    pub static LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH: lean_obj::Obj = "l_Lake_Toml_Value_instDecodeTomlFilePath";
    pub static LAKE_TOML_VALUE_INST_DECODE_TOML_NAME: lean_obj::Obj = "l_Lake_Toml_Value_instDecodeTomlName";
    pub static LAKE_TOML_VALUE_INST_DECODE_TOML_STRING: lean_obj::Obj = "l_Lake_Toml_Value_instDecodeTomlString";
    pub static LAKE_WORKSPACE_CONFIG_INST_EMPTY_COLLECTION: lean_obj::Obj = "l_Lake_WorkspaceConfig_instEmptyCollection";
    pub static LAKE_WORKSPACE_CONFIG_PACKAGES_DIR_INST_CONFIG_FIELD: lean_obj::Obj = "l_Lake_WorkspaceConfig_packagesDir_instConfigField";
    pub static LAKE_INST_DECODE_TOML_ARRAY_GLOB: lean_obj::Obj = "l_Lake_instDecodeTomlArrayGlob";
    pub static LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION: lean_obj::Obj = "l_Lake_instDecodeTomlArrayLeanOption";
    pub static LAKE_INST_DECODE_TOML_BACKEND: lean_obj::Obj = "l_Lake_instDecodeTomlBackend";
    pub static LAKE_INST_DECODE_TOML_BUILD_TYPE: lean_obj::Obj = "l_Lake_instDecodeTomlBuildType";
    pub static LAKE_INST_DECODE_TOML_CACHE_SERVICE_MAP: lean_obj::Obj = "l_Lake_instDecodeTomlCacheServiceMap";
    pub static LAKE_INST_DECODE_TOML_PARTIAL_BUILD_KEY: lean_obj::Obj = "l_Lake_instDecodeTomlPartialBuildKey";
    pub static LAKE_INST_DECODE_TOML_PATH_PAT_DESCR: lean_obj::Obj = "l_Lake_instDecodeTomlPathPatDescr";
    pub static LAKE_INST_DECODE_TOML_STD_VER: lean_obj::Obj = "l_Lake_instDecodeTomlStdVer";
    pub static LAKE_INST_IS_PATTERN_PATH_PAT_DESCR_FILE_PATH: lean_obj::Obj = "l_Lake_instIsPatternPathPatDescrFilePath";
    pub static LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION: lean_obj::Obj = "l_Lake_instToTomlArrayLeanOption";
    pub static LAKE_INST_TO_TOML_BACKEND: lean_obj::Obj = "l_Lake_instToTomlBackend";
    pub static LAKE_INST_TO_TOML_BOOL: lean_obj::Obj = "l_Lake_instToTomlBool";
    pub static LAKE_INST_TO_TOML_BUILD_TYPE: lean_obj::Obj = "l_Lake_instToTomlBuildType";
    pub static LAKE_INST_TO_TOML_FILE_PATH: lean_obj::Obj = "l_Lake_instToTomlFilePath";
    pub static LAKE_INST_TO_TOML_GLOB: lean_obj::Obj = "l_Lake_instToTomlGlob";
    pub static LAKE_INST_TO_TOML_LEAN_VER: lean_obj::Obj = "l_Lake_instToTomlLeanVer";
    pub static LAKE_INST_TO_TOML_NAME: lean_obj::Obj = "l_Lake_instToTomlName";
    pub static LAKE_INST_TO_TOML_STRING: lean_obj::Obj = "l_Lake_instToTomlString";
    pub static LEAN_NAME_INST_BEQ: lean_obj::Obj = "l_Lean_Name_instBEq";
    pub static LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM: lean_obj::Obj = "l_Lean_TSyntax_instCoeStrLitTerm";
    pub static LEAN_INST_QUOTE_NAME_MK_STR1: lean_obj::Obj = "l_Lean_instQuoteNameMkStr1";
    pub static LEAN_INST_QUOTE_STRING_STR_LIT_KIND: lean_obj::Obj = "l_Lean_instQuoteStringStrLitKind";
    pub static LEAN_STR_LIT_KIND: lean_obj::Obj = "l_Lean_strLitKind";
    pub static STRING_INST_LINEAR_ORDER_PACKAGE: lean_obj::Obj = "l_String_instLinearOrderPackage";
    pub static LEAN_ENC_INST_BEQ_FILE_PATH_LAKE: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instBEqFilePath__lake";
    pub static LEAN_ENC_INST_TO_LEAN_BACKEND_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanBackendMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanBoolMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_BUILD_TYPE_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanBuildTypeMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanFilePathMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_GLOB_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanGlobMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanLeanOptionMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_LEAN_VER_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanLeanVerMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_PARTIAL_BUILD_KEY_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanPartialBuildKeyMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_STR_PAT_DESCR_MK_STR1: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLeanStrPatDescrMkStr1";
    pub static LEAN_ENC_INST_TO_LEAN_Q_PATH_PAT_DESCR: lean_obj::Obj = "l___private_Lake_CLI_Translate_Lean_0__Lake_instToLean_x3fPathPatDescr";
    pub static TOML_ENC_INST_BEQ_FILE_PATH_LAKE: lean_obj::Obj = "l___private_Lake_CLI_Translate_Toml_0__Lake_instBEqFilePath__lake";
    pub static TOML_ENC_INST_TO_TOML_PARTIAL_BUILD_KEY: lean_obj::Obj = "l___private_Lake_CLI_Translate_Toml_0__Lake_instToTomlPartialBuildKey";
    pub static TOML_ENC_INST_TO_TOML_STR_PAT_DESCR: lean_obj::Obj = "l___private_Lake_CLI_Translate_Toml_0__Lake_instToTomlStrPatDescr";
    pub static TOML_ENC_INST_TO_TOML_Q_PATH_PAT_DESCR: lean_obj::Obj = "l___private_Lake_CLI_Translate_Toml_0__Lake_instToToml_x3fPathPatDescr";
}

/// `Lake.CacheServiceS3Config`'s TOML decoder (v4.37, `gen_service_toml_decoders%`; one
/// parameter, the service's name).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export(decode_toml(boxed)), config = "Lake.CacheServiceS3Config")]
#[lake(decode_toml(x_1: &lean_obj::Obj, t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = lake_cache_service_s3_config_inst_empty_collection(&x_1.clone()))]
struct CacheServiceS3Config {
    #[lake(
        decode = set(
            dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING,
            field = lake_cache_service_s3_config_artifact_endpoint_inst_config_field(&x_1.clone()),
        ),
    )]
    artifact_endpoint: (),
    #[lake(
        decode = set(
            dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING,
            field = lake_cache_service_s3_config_revision_endpoint_inst_config_field(&x_1.clone()),
        ),
    )]
    revision_endpoint: (),
    #[lake(
        decode = set(
            dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL,
            field = lake_cache_service_s3_config_has_package_scopes_inst_config_field(&x_1.clone()),
        ),
    )]
    has_package_scopes: (),
}

/// `Lake.CacheServiceReservoirConfig`'s TOML decoder (v4.37, `gen_service_toml_decoders%`; one
/// parameter, the service's name).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(
    export(decode_toml(boxed)),
    config = "Lake.CacheServiceReservoirConfig"
)]
#[lake(decode_toml(x_1: &lean_obj::Obj, t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = lake_cache_service_reservoir_config_inst_empty_collection(&x_1.clone()))]
struct CacheServiceReservoirConfig {
    #[lake(
        decode = set(
            dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING,
            field = lake_cache_service_reservoir_config_api_endpoint_inst_config_field(&x_1.clone()),
        ),
    )]
    api_endpoint: (),
}

/// `Lake.CacheConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export, config = "Lake.CacheConfig")]
#[lake(decode_toml(t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = LAKE_CACHE_CONFIG_INST_EMPTY_COLLECTION)]
struct CacheConfig {
    #[lake(
        decode = set(
            dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING,
            field = LAKE_CACHE_CONFIG_DEFAULT_SERVICE_INST_CONFIG_FIELD,
        ),
    )]
    default_service: (),
    #[lake(
        decode = set(
            dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING,
            field = LAKE_CACHE_CONFIG_DEFAULT_UPLOAD_SERVICE_INST_CONFIG_FIELD,
        ),
    )]
    default_upload_service: (),
    #[lake(
        decode = set(
            dec = LAKE_INST_DECODE_TOML_CACHE_SERVICE_MAP,
            field = LAKE_CACHE_CONFIG_SERVICE_INST_CONFIG_FIELD,
        ),
    )]
    service: (),
}

/// `Lake.LakeConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export, config = "Lake.LakeConfig")]
#[lake(decode_toml(t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = LAKE_LAKE_CONFIG_INST_EMPTY_COLLECTION)]
struct LakeConfig {
    #[lake(
        decode = set(
            dec = LAKE_CACHE_CONFIG_INST_DECODE_TOML,
            field = LAKE_LAKE_CONFIG_CACHE_INST_CONFIG_FIELD,
        ),
    )]
    cache: (),
}

/// `Lake.LeanConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export, config = "Lake.LeanConfig")]
#[lake(mk_decl_fields(cfg: Obj, acc: lean_obj::LArray<lean_types::init::prelude::TSyntax>))]
#[lake(to_toml(cfg: Obj, acc: Obj))]
#[lake(decode_toml(t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = LAKE_LEAN_CONFIG_INST_EMPTY_COLLECTION)]
struct LeanConfig {
    #[lake(
        get = rt::scalar_u8(&cfg, 0),
        field = LAKE_LEAN_CONFIG_BUILD_TYPE_INST_CONFIG_FIELD,
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BUILD_TYPE_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_build_type_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("buildType"),
                &LAKE_INST_TO_TOML_BUILD_TYPE,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_build_type_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_BUILD_TYPE),
    )]
    build_type: (),
    #[lake(
        get = rt::field(&cfg, 0),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION,
            ),
        ),
        decode = set(
            dec = LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION,
            field = LAKE_LEAN_CONFIG_LEAN_OPTIONS_INST_CONFIG_FIELD,
        ),
    )]
    lean_options: (),
    #[lake(
        get = rt::field(&cfg, 1),
        field = LAKE_LEAN_CONFIG_MORE_LEAN_ARGS_INST_CONFIG_FIELD,
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLeanArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_lean_args: (),
    #[lake(
        get = rt::field(&cfg, 2),
        field = LAKE_LEAN_CONFIG_WEAK_LEAN_ARGS_INST_CONFIG_FIELD,
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLeanArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_lean_args: (),
    #[lake(
        get = rt::field(&cfg, 3),
        field = LAKE_LEAN_CONFIG_MORE_LEANC_ARGS_INST_CONFIG_FIELD,
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLeancArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_leanc_args: (),
    #[lake(
        get = rt::field(&cfg, 4),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION,
            ),
        ),
        decode = set(
            dec = LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION,
            field = LAKE_LEAN_CONFIG_MORE_SERVER_OPTIONS_INST_CONFIG_FIELD,
        ),
    )]
    more_server_options: (),
    #[lake(
        get = rt::field(&cfg, 5),
        field = LAKE_LEAN_CONFIG_WEAK_LEANC_ARGS_INST_CONFIG_FIELD,
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLeancArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_leanc_args: (),
    #[lake(
        get = rt::field(&cfg, 6),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = LAKE_LEAN_CONFIG_MORE_LINK_OBJS_INST_CONFIG_FIELD,
        ),
    )]
    more_link_objs: (),
    #[lake(
        get = rt::field(&cfg, 7),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = LAKE_LEAN_CONFIG_MORE_LINK_LIBS_INST_CONFIG_FIELD,
        ),
    )]
    more_link_libs: (),
    #[lake(
        get = rt::field(&cfg, 8),
        field = LAKE_LEAN_CONFIG_MORE_LINK_ARGS_INST_CONFIG_FIELD,
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLinkArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_link_args: (),
    #[lake(
        get = rt::field(&cfg, 9),
        field = LAKE_LEAN_CONFIG_WEAK_LINK_ARGS_INST_CONFIG_FIELD,
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLinkArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_link_args: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 1),
        field = LAKE_LEAN_CONFIG_BACKEND_INST_CONFIG_FIELD,
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BACKEND_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_backend_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("backend"),
                &LAKE_INST_TO_TOML_BACKEND,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_backend_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_BACKEND),
    )]
    backend: (),
    #[lake(
        get = rt::field(&cfg, 10),
        decl = opt(enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_BOOL),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = LAKE_LEAN_CONFIG_PLATFORM_INDEPENDENT_INST_CONFIG_FIELD,
        ),
    )]
    platform_independent: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 2),
        field = LAKE_LEAN_CONFIG_PRECOMPILE_IMPORTS_INST_CONFIG_FIELD,
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("precompileImports"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    precompile_imports: (),
    #[lake(
        get = rt::field(&cfg, 11),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = LAKE_LEAN_CONFIG_DYNLIBS_INST_CONFIG_FIELD,
        ),
    )]
    dynlibs: (),
    #[lake(
        get = rt::field(&cfg, 12),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = LAKE_LEAN_CONFIG_PLUGINS_INST_CONFIG_FIELD,
        ),
    )]
    plugins: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 3),
        field = LAKE_LEAN_CONFIG_REQUIRES_MODULE_SYSTEM_INST_CONFIG_FIELD,
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("requiresModuleSystem"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    requires_module_system: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 4),
        field = LAKE_LEAN_CONFIG_ALLOW_NON_MODULES_INST_CONFIG_FIELD,
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("allowNonModules"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    allow_non_modules: (),
}

/// `Lake.LeanLibConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export, config = "Lake.LeanLibConfig")]
#[lake(mk_decl_fields(x_1: lean_types::init::prelude::Name, cfg: Obj, acc: lean_obj::LArray<lean_types::init::prelude::TSyntax>))]
#[lake(to_toml(x_1: lean_types::init::prelude::Name, cfg: Obj, acc: Obj))]
#[lake(named(inst = LAKE_INST_TO_TOML_NAME, value = x_1.clone()))]
#[lake(decode_toml(x_1: lean_types::init::prelude::Name, t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = lake_lean_lib_config_inst_empty_collection(x_1.clone()))]
struct LeanLibConfig {
    #[lake(
        get = rt::field(&cfg, 1),
        field = lake_lean_lib_config_src_dir_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("srcDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    src_dir: (),
    #[lake(
        get = rt::field(&cfg, 2),
        field = lake_lean_lib_config_roots_inst_config_field(x_1.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(_, &rt::name("term"), &LEAN_INST_QUOTE_NAME_MK_STR1),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("roots"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_NAME),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        decode = custom(f = lake_inst_decode_field_lean_lib_config_mk_str1_1(x_1.clone())),
    )]
    roots: (),
    #[lake(
        get = rt::field(&cfg, 3),
        field = lake_lean_lib_config_globs_inst_config_field(&x_1.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_GLOB_MK_STR1),
            eq = array_inst_beq(
                _,
                inst_beq_of_decidable_eq(
                    _,
                    lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_glob_boxed()),
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("globs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_GLOB),
            ),
            eq = array_inst_beq(
                _,
                inst_beq_of_decidable_eq(
                    _,
                    lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_glob_boxed()),
                ),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_ARRAY_GLOB),
    )]
    globs: (),
    #[lake(
        get = rt::field(&cfg, 4),
        field = lake_lean_lib_config_lib_name_inst_config_field(&x_1.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_of_quote(
                _,
                &rt::name("term"),
                &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                    _,
                    &LEAN_STR_LIT_KIND,
                    &rt::name("term"),
                    LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                    inst_coe_htct_of_coe_htc(
                        _,
                        _,
                        inst_coe_htc_of_coe_otc(
                            _,
                            _,
                            inst_coe_otc_of_coe_tc(
                                _,
                                _,
                                inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                            ),
                        ),
                    ),
                ),
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("libName"),
                &LAKE_INST_TO_TOML_STRING,
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
    )]
    lib_name: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 0),
        field = lake_lean_lib_config_lib_prefix_on_windows_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("libPrefixOnWindows"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    lib_prefix_on_windows: (),
    #[lake(
        get = rt::field(&cfg, 5),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                LEAN_ENC_INST_TO_LEAN_PARTIAL_BUILD_KEY_MK_STR1,
            ),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, TOML_ENC_INST_TO_TOML_PARTIAL_BUILD_KEY),
            ),
        ),
        decode = set(
            dec =
                lake_toml_value_inst_decode_toml_array(_, LAKE_INST_DECODE_TOML_PARTIAL_BUILD_KEY),
            field = lake_lean_lib_config_needs_inst_config_field(&x_1.clone()),
        ),
    )]
    needs: (),
    #[lake(
        get = rt::field(&cfg, 6),
        field = lake_lean_lib_config_extra_dep_targets_inst_config_field(&x_1.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(_, &rt::name("term"), &LEAN_INST_QUOTE_NAME_MK_STR1),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("extraDepTargets"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_NAME),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        decode =
            set(dec =
                lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_NAME)),
    )]
    extra_dep_targets: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 1),
        field = lake_lean_lib_config_precompile_library_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("precompileLibrary"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    precompile_library: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 2),
        field = lake_lean_lib_config_precompile_modules_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("precompileModules"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    precompile_modules: (),
    #[lake(
        get = rt::field(&cfg, 7),
        field = lake_lean_lib_config_default_facets_inst_config_field(&x_1.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(_, &rt::name("term"), &LEAN_INST_QUOTE_NAME_MK_STR1),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_lean_lib_config_mk_str1_array_name(&x_1.clone()),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        decode = custom(f = lake_inst_decode_field_lean_lib_config_mk_str1(&x_1.clone())),
    )]
    default_facets: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 3),
        field = lake_lean_lib_config_allow_import_all_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("allowImportAll"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    allow_import_all: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 0),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("buildType"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_BUILD_TYPE_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BUILD_TYPE_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_build_type_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("buildType"),
                &LAKE_INST_TO_TOML_BUILD_TYPE,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_build_type_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_BUILD_TYPE),
    )]
    build_type: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 0),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION,
            ),
        ),
        decode = set(
            dec = LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION,
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("leanOptions"),
                _,
                lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_LEAN_OPTIONS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    lean_options: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 1),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLeanArgs"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_MORE_LEAN_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLeanArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_lean_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 2),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLeanArgs"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_WEAK_LEAN_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLeanArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_lean_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 3),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLeancArgs"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_MORE_LEANC_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLeancArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_leanc_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 4),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION,
            ),
        ),
        decode = set(
            dec = LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION,
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreServerOptions"),
                _,
                lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_MORE_SERVER_OPTIONS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_server_options: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 5),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLeancArgs"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_WEAK_LEANC_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLeancArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_leanc_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 6),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreLinkObjs"),
                _,
                lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_MORE_LINK_OBJS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_link_objs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 7),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreLinkLibs"),
                _,
                lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_MORE_LINK_LIBS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_link_libs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 8),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLinkArgs"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_MORE_LINK_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLinkArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_link_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 9),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLinkArgs"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_WEAK_LINK_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLinkArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_link_args: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 1),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("backend"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_BACKEND_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BACKEND_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_backend_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("backend"),
                &LAKE_INST_TO_TOML_BACKEND,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_backend_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_BACKEND),
    )]
    backend: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 10),
        decl = opt(enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_BOOL),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("platformIndependent"),
                _,
                lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_PLATFORM_INDEPENDENT_INST_CONFIG_FIELD,
            ),
        ),
    )]
    platform_independent: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 2),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("precompileImports"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_PRECOMPILE_IMPORTS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("precompileImports"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    precompile_imports: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 11),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("dynlibs"),
                _,
                lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_DYNLIBS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    dynlibs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 12),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("plugins"),
                _,
                lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_PLUGINS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    plugins: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 3),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("requiresModuleSystem"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_REQUIRES_MODULE_SYSTEM_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("requiresModuleSystem"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    requires_module_system: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 4),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("allowNonModules"),
            _,
            lake_lean_lib_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_ALLOW_NON_MODULES_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("allowNonModules"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    allow_non_modules: (),
}

/// `Lake.LeanExeConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export, config = "Lake.LeanExeConfig")]
#[lake(mk_decl_fields(x_1: lean_types::init::prelude::Name, cfg: Obj, acc: lean_obj::LArray<lean_types::init::prelude::TSyntax>))]
#[lake(to_toml(x_1: lean_types::init::prelude::Name, cfg: Obj, acc: Obj))]
#[lake(named(inst = LAKE_INST_TO_TOML_NAME, value = x_1.clone()))]
#[lake(decode_toml(x_1: lean_types::init::prelude::Name, t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = lake_lean_exe_config_inst_empty_collection(x_1.clone()))]
struct LeanExeConfig {
    #[lake(
        get = rt::field(&cfg, 1),
        field = lake_lean_exe_config_src_dir_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("srcDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    src_dir: (),
    #[lake(
        get = rt::field(&cfg, 2),
        field = lake_lean_exe_config_root_inst_config_field(x_1.clone()),
        decl = d(
            enc =
                lean_enc_inst_to_lean_of_quote(_, &rt::name("term"), &LEAN_INST_QUOTE_NAME_MK_STR1),
            eq = LEAN_NAME_INST_BEQ,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("root"),
                &LAKE_INST_TO_TOML_NAME,
            ),
            eq = LEAN_NAME_INST_BEQ,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_NAME),
    )]
    root: (),
    #[lake(
        get = rt::field(&cfg, 3),
        field = lake_lean_exe_config_exe_name_inst_config_field(x_1.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_of_quote(
                _,
                &rt::name("term"),
                &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                    _,
                    &LEAN_STR_LIT_KIND,
                    &rt::name("term"),
                    LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                    inst_coe_htct_of_coe_htc(
                        _,
                        _,
                        inst_coe_htc_of_coe_otc(
                            _,
                            _,
                            inst_coe_otc_of_coe_tc(
                                _,
                                _,
                                inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                            ),
                        ),
                    ),
                ),
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("exeName"),
                &LAKE_INST_TO_TOML_STRING,
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
    )]
    exe_name: (),
    #[lake(
        get = rt::field(&cfg, 4),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                LEAN_ENC_INST_TO_LEAN_PARTIAL_BUILD_KEY_MK_STR1,
            ),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, TOML_ENC_INST_TO_TOML_PARTIAL_BUILD_KEY),
            ),
        ),
        decode = set(
            dec =
                lake_toml_value_inst_decode_toml_array(_, LAKE_INST_DECODE_TOML_PARTIAL_BUILD_KEY),
            field = lake_lean_exe_config_needs_inst_config_field(&x_1.clone()),
        ),
    )]
    needs: (),
    #[lake(
        get = rt::field(&cfg, 5),
        field = lake_lean_exe_config_extra_dep_targets_inst_config_field(&x_1.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(_, &rt::name("term"), &LEAN_INST_QUOTE_NAME_MK_STR1),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("extraDepTargets"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_NAME),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        decode =
            set(dec =
                lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_NAME)),
    )]
    extra_dep_targets: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 0),
        field = lake_lean_exe_config_support_interpreter_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("supportInterpreter"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    support_interpreter: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 0),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("buildType"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_BUILD_TYPE_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BUILD_TYPE_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_build_type_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("buildType"),
                &LAKE_INST_TO_TOML_BUILD_TYPE,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_build_type_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_BUILD_TYPE),
    )]
    build_type: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 0),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION,
            ),
        ),
        decode = set(
            dec = LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION,
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("leanOptions"),
                _,
                lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_LEAN_OPTIONS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    lean_options: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 1),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLeanArgs"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_MORE_LEAN_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLeanArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_lean_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 2),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLeanArgs"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_WEAK_LEAN_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLeanArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_lean_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 3),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLeancArgs"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_MORE_LEANC_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLeancArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_leanc_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 4),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION,
            ),
        ),
        decode = set(
            dec = LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION,
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreServerOptions"),
                _,
                lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_MORE_SERVER_OPTIONS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_server_options: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 5),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLeancArgs"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_WEAK_LEANC_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLeancArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_leanc_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 6),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreLinkObjs"),
                _,
                lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_MORE_LINK_OBJS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_link_objs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 7),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreLinkLibs"),
                _,
                lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_MORE_LINK_LIBS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_link_libs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 8),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLinkArgs"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_MORE_LINK_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLinkArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_link_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 9),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLinkArgs"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_WEAK_LINK_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLinkArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_link_args: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 1),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("backend"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_BACKEND_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BACKEND_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_backend_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("backend"),
                &LAKE_INST_TO_TOML_BACKEND,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_backend_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_BACKEND),
    )]
    backend: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 10),
        decl = opt(enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_BOOL),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("platformIndependent"),
                _,
                lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_PLATFORM_INDEPENDENT_INST_CONFIG_FIELD,
            ),
        ),
    )]
    platform_independent: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 2),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("precompileImports"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_PRECOMPILE_IMPORTS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("precompileImports"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    precompile_imports: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 11),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("dynlibs"),
                _,
                lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_DYNLIBS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    dynlibs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 0)), 12),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("plugins"),
                _,
                lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
                LAKE_LEAN_CONFIG_PLUGINS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    plugins: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 3),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("requiresModuleSystem"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_REQUIRES_MODULE_SYSTEM_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("requiresModuleSystem"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    requires_module_system: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 0)), 4),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("allowNonModules"),
            _,
            lake_lean_exe_config_to_lean_config_inst_config_parent(&x_1.clone()),
            LAKE_LEAN_CONFIG_ALLOW_NON_MODULES_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("allowNonModules"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    allow_non_modules: (),
}

/// `Lake.InputFileConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export, config = "Lake.InputFileConfig")]
#[lake(mk_decl_fields(x_1: lean_types::init::prelude::Name, cfg: Obj, acc: lean_obj::LArray<lean_types::init::prelude::TSyntax>))]
#[lake(to_toml(x_1: lean_types::init::prelude::Name, cfg: Obj, acc: Obj))]
#[lake(named(inst = LAKE_INST_TO_TOML_NAME, value = x_1.clone()))]
#[lake(decode_toml(x_1: lean_types::init::prelude::Name, t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = lake_input_file_config_inst_empty_collection(x_1.clone()))]
struct InputFileConfig {
    #[lake(
        get = rt::field(&cfg, 0),
        field = lake_input_file_config_path_inst_config_field(x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("path"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    path: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 0),
        field = lake_input_file_config_text_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("text"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    text: (),
}

/// `Lake.InputDirConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export, config = "Lake.InputDirConfig")]
#[lake(mk_decl_fields(x_1: lean_types::init::prelude::Name, cfg: Obj, acc: lean_obj::LArray<lean_types::init::prelude::TSyntax>))]
#[lake(to_toml(x_1: lean_types::init::prelude::Name, cfg: Obj, acc: Obj))]
#[lake(named(inst = LAKE_INST_TO_TOML_NAME, value = x_1.clone()))]
#[lake(decode_toml(x_1: lean_types::init::prelude::Name, t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = lake_input_dir_config_inst_empty_collection(x_1.clone()))]
struct InputDirConfig {
    #[lake(
        get = rt::field(&cfg, 0),
        field = lake_input_dir_config_path_inst_config_field(x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("path"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    path: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 0),
        field = lake_input_dir_config_text_inst_config_field(&x_1.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("text"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    text: (),
    #[lake(
        get = rt::field(&cfg, 1),
        decl = to_lean_opt(
            enc = lean_enc_inst_to_lean_q_pattern_of_pattern_descr(
                _,
                _,
                lean_enc_inst_to_lean_q_pattern_descr(_, _, LEAN_ENC_INST_TO_LEAN_Q_PATH_PAT_DESCR),
            ),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_of_to_toml_q(
                _,
                lake_inst_to_toml_q_pattern(_, _, TOML_ENC_INST_TO_TOML_Q_PATH_PAT_DESCR),
            ),
        ),
        decode = set(
            dec = lake_inst_decode_toml_pattern_of_is_pattern(
                _,
                _,
                LAKE_INST_IS_PATTERN_PATH_PAT_DESCR_FILE_PATH,
                LAKE_INST_DECODE_TOML_PATH_PAT_DESCR,
            ),
            field = lake_input_dir_config_filter_inst_config_field(&x_1.clone()),
        ),
    )]
    filter: (),
}

/// `Lake.WorkspaceConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(export, config = "Lake.WorkspaceConfig")]
#[lake(mk_decl_fields(cfg: Obj, acc: lean_obj::LArray<lean_types::init::prelude::TSyntax>))]
#[lake(to_toml(cfg: Obj, acc: Obj))]
#[lake(decode_toml(t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = LAKE_WORKSPACE_CONFIG_INST_EMPTY_COLLECTION)]
struct WorkspaceConfig {
    #[lake(
        get = cfg.clone(),
        field = LAKE_WORKSPACE_CONFIG_PACKAGES_DIR_INST_CONFIG_FIELD,
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("packagesDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    packages_dir: (),
}

/// `Lake.PackageConfig`'s Lean fields, TOML table and TOML decoder (spec 016).
#[allow(dead_code)]
#[derive(lean_obj_macros::LakeConfig)]
#[lake(
    export(
        mk_decl_fields(boxed, red_arg(x2, x3)),
        to_toml(boxed, red_arg(x1, x2, x3)),
        decode_toml(boxed)
    ),
    config = "Lake.PackageConfig"
)]
#[lake(mk_decl_fields(x_1: &lean_types::init::prelude::Name, x_2: &lean_types::init::prelude::Name, cfg: Obj, acc: lean_obj::LArray<lean_types::init::prelude::TSyntax>))]
#[lake(to_toml(x_1: &lean_types::init::prelude::Name, x_2: lean_types::init::prelude::Name, cfg: Obj, acc: Obj))]
#[lake(named(inst = LAKE_INST_TO_TOML_NAME, value = x_2.clone()))]
#[lake(decode_toml(x_1: &lean_types::init::prelude::Name, x_2: &lean_types::init::prelude::Name, t: lean_obj::Obj, es: lean_obj::LArray<lean_obj::Obj>))]
#[lake(empty = lake_package_config_inst_empty_collection(&x_1.clone(), &x_2.clone()))]
struct PackageConfig {
    #[lake(
        get = rt::scalar_u8(&cfg, 0),
        field = lake_package_config_bootstrap_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("bootstrap"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    bootstrap: (),
    #[lake(
        get = rt::field(&cfg, 2),
        field = lake_package_config_extra_dep_targets_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(_, &rt::name("term"), &LEAN_INST_QUOTE_NAME_MK_STR1),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("extraDepTargets"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_NAME),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        decode =
            set(dec =
                lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_NAME)),
    )]
    extra_dep_targets: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 1),
        field =
            lake_package_config_precompile_modules_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("precompileModules"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    precompile_modules: (),
    #[lake(
        get = rt::field(&cfg, 3),
        field = lake_package_config_more_global_server_args_inst_config_field(
            &x_1.clone(),
            &x_2.clone(),
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreGlobalServerArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_global_server_args: (),
    #[lake(
        get = rt::field(&cfg, 4),
        field = lake_package_config_src_dir_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("srcDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    src_dir: (),
    #[lake(
        get = rt::field(&cfg, 5),
        field = lake_package_config_build_dir_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("buildDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    build_dir: (),
    #[lake(
        get = rt::field(&cfg, 6),
        field = lake_package_config_lean_lib_dir_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("leanLibDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    lean_lib_dir: (),
    #[lake(
        get = rt::field(&cfg, 7),
        field = lake_package_config_native_lib_dir_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("nativeLibDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    native_lib_dir: (),
    #[lake(
        get = rt::field(&cfg, 8),
        field = lake_package_config_bin_dir_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("binDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    bin_dir: (),
    #[lake(
        get = rt::field(&cfg, 9),
        field = lake_package_config_ir_dir_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("irDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    ir_dir: (),
    #[lake(
        get = rt::field(&cfg, 10),
        decl = opt(enc = lean_enc_inst_to_lean_of_quote(
            _,
            &rt::name("term"),
            &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                _,
                &LEAN_STR_LIT_KIND,
                &rt::name("term"),
                LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                inst_coe_htct_of_coe_htc(
                    _,
                    _,
                    inst_coe_htc_of_coe_otc(
                        _,
                        _,
                        inst_coe_otc_of_coe_tc(
                            _,
                            _,
                            inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                        ),
                    ),
                ),
            ),
        )),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_STRING),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
            field = lake_package_config_release_repo_inst_config_field(&x_1.clone(), &x_2.clone()),
        ),
    )]
    release_repo: (),
    #[lake(
        get = rt::field(&cfg, 11),
        decl = opt(enc = lean_enc_inst_to_lean_of_quote(
            _,
            &rt::name("term"),
            &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                _,
                &LEAN_STR_LIT_KIND,
                &rt::name("term"),
                LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                inst_coe_htct_of_coe_htc(
                    _,
                    _,
                    inst_coe_htc_of_coe_otc(
                        _,
                        _,
                        inst_coe_otc_of_coe_tc(
                            _,
                            _,
                            inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                        ),
                    ),
                ),
            ),
        )),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_STRING),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
            field = lake_package_config_build_archive_inst_config_field(&x_1.clone(), &x_2.clone()),
        ),
    )]
    build_archive: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 2),
        field =
            lake_package_config_prefer_release_build_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("preferReleaseBuild"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    prefer_release_build: (),
    #[lake(
        get = rt::field(&cfg, 12),
        decl = opt(enc = lean_enc_inst_to_lean_of_quote(
            _,
            &rt::name("term"),
            &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                _,
                &LEAN_STR_LIT_KIND,
                &rt::name("term"),
                LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                inst_coe_htct_of_coe_htc(
                    _,
                    _,
                    inst_coe_htc_of_coe_otc(
                        _,
                        _,
                        inst_coe_otc_of_coe_tc(
                            _,
                            _,
                            inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                        ),
                    ),
                ),
            ),
        )),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_STRING),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
            field = lake_package_config_download_cache_service_inst_config_field(
                &x_1.clone(),
                &x_2.clone(),
            ),
        ),
    )]
    download_cache_service: (),
    #[lake(
        get = rt::field(&cfg, 13),
        field = lake_package_config_test_driver_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_of_quote(
                _,
                &rt::name("term"),
                &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                    _,
                    &LEAN_STR_LIT_KIND,
                    &rt::name("term"),
                    LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                    inst_coe_htct_of_coe_htc(
                        _,
                        _,
                        inst_coe_htc_of_coe_otc(
                            _,
                            _,
                            inst_coe_otc_of_coe_tc(
                                _,
                                _,
                                inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                            ),
                        ),
                    ),
                ),
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("testDriver"),
                &LAKE_INST_TO_TOML_STRING,
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
    )]
    test_driver: (),
    #[lake(
        get = rt::field(&cfg, 14),
        field = lake_package_config_test_driver_args_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("testDriverArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    test_driver_args: (),
    #[lake(
        get = rt::field(&cfg, 15),
        field = lake_package_config_lint_driver_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_of_quote(
                _,
                &rt::name("term"),
                &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                    _,
                    &LEAN_STR_LIT_KIND,
                    &rt::name("term"),
                    LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                    inst_coe_htct_of_coe_htc(
                        _,
                        _,
                        inst_coe_htc_of_coe_otc(
                            _,
                            _,
                            inst_coe_otc_of_coe_tc(
                                _,
                                _,
                                inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                            ),
                        ),
                    ),
                ),
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("lintDriver"),
                &LAKE_INST_TO_TOML_STRING,
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
    )]
    lint_driver: (),
    #[lake(
        get = rt::field(&cfg, 16),
        field = lake_package_config_lint_driver_args_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("lintDriverArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    lint_driver_args: (),
    #[lake(
        get = rt::field(&cfg, 17),
        field = lake_package_config_version_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_LEAN_VER_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_std_ver_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("version"),
                &LAKE_INST_TO_TOML_LEAN_VER,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_std_ver_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_STD_VER),
    )]
    version: (),
    #[lake(
        get = rt::field(&cfg, 18),
        decl = to_lean_opt(
            enc = lean_enc_inst_to_lean_q_pattern_of_pattern_descr(
                _,
                _,
                lean_enc_inst_to_lean_q_pattern_descr(
                    _,
                    _,
                    lean_enc_inst_to_lean_q_of_to_lean_mk_str1(
                        _,
                        LEAN_ENC_INST_TO_LEAN_STR_PAT_DESCR_MK_STR1,
                    ),
                ),
            ),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_of_to_toml_q(
                _,
                lake_inst_to_toml_q_pattern(
                    _,
                    _,
                    lake_inst_to_toml_q_of_to_toml(_, TOML_ENC_INST_TO_TOML_STR_PAT_DESCR),
                ),
            ),
        ),
        decode =
            custom(f = lake_inst_decode_field_package_config_mk_str1(&x_1.clone(), &x_2.clone())),
    )]
    version_tags: (),
    #[lake(
        get = rt::field(&cfg, 19),
        field = lake_package_config_description_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_of_quote(
                _,
                &rt::name("term"),
                &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                    _,
                    &LEAN_STR_LIT_KIND,
                    &rt::name("term"),
                    LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                    inst_coe_htct_of_coe_htc(
                        _,
                        _,
                        inst_coe_htc_of_coe_otc(
                            _,
                            _,
                            inst_coe_otc_of_coe_tc(
                                _,
                                _,
                                inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                            ),
                        ),
                    ),
                ),
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("description"),
                &LAKE_INST_TO_TOML_STRING,
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
    )]
    description: (),
    #[lake(
        get = rt::field(&cfg, 20),
        field = lake_package_config_keywords_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("keywords"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    keywords: (),
    #[lake(
        get = rt::field(&cfg, 21),
        field = lake_package_config_homepage_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_of_quote(
                _,
                &rt::name("term"),
                &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                    _,
                    &LEAN_STR_LIT_KIND,
                    &rt::name("term"),
                    LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                    inst_coe_htct_of_coe_htc(
                        _,
                        _,
                        inst_coe_htc_of_coe_otc(
                            _,
                            _,
                            inst_coe_otc_of_coe_tc(
                                _,
                                _,
                                inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                            ),
                        ),
                    ),
                ),
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("homepage"),
                &LAKE_INST_TO_TOML_STRING,
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
    )]
    homepage: (),
    #[lake(
        get = rt::field(&cfg, 22),
        field = lake_package_config_license_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_of_quote(
                _,
                &rt::name("term"),
                &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                    _,
                    &LEAN_STR_LIT_KIND,
                    &rt::name("term"),
                    LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                    inst_coe_htct_of_coe_htc(
                        _,
                        _,
                        inst_coe_htc_of_coe_otc(
                            _,
                            _,
                            inst_coe_otc_of_coe_tc(
                                _,
                                _,
                                inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                            ),
                        ),
                    ),
                ),
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("license"),
                &LAKE_INST_TO_TOML_STRING,
            ),
            eq = rt::field(
                &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                2,
            ),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
    )]
    license: (),
    #[lake(
        get = rt::field(&cfg, 23),
        field = lake_package_config_license_files_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1),
            eq = array_inst_beq(_, LEAN_ENC_INST_BEQ_FILE_PATH_LAKE),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("licenseFiles"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_FILE_PATH),
            ),
            eq = array_inst_beq(_, TOML_ENC_INST_BEQ_FILE_PATH_LAKE),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH)),
    )]
    license_files: (),
    #[lake(
        get = rt::field(&cfg, 24),
        field = lake_package_config_readme_file_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("readmeFile"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    readme_file: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 3),
        field = lake_package_config_reservoir_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("reservoir"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    reservoir: (),
    #[lake(
        get = rt::field(&cfg, 25),
        decl = opt(enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_BOOL),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = lake_package_config_enable_artifact_cache_inst_config_field(
                &x_1.clone(),
                &x_2.clone(),
            ),
        ),
    )]
    enable_artifact_cache: (),
    #[lake(
        get = rt::field(&cfg, 26),
        decl = opt(enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_BOOL),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = lake_package_config_restore_all_artifacts_inst_config_field(
                &x_1.clone(),
                &x_2.clone(),
            ),
        ),
    )]
    restore_all_artifacts: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 4),
        field =
            lake_package_config_lib_prefix_on_windows_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("libPrefixOnWindows"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    lib_prefix_on_windows: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 5),
        field = lake_package_config_allow_import_all_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("allowImportAll"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    allow_import_all: (),
    #[lake(
        get = rt::field(&cfg, 27),
        decl = opt(enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_BOOL),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = lake_package_config_builtin_lint_inst_config_field(&x_1.clone(), &x_2.clone()),
        ),
    )]
    builtin_lint: (),
    #[lake(
        get = rt::field(&cfg, 28),
        field = lake_package_config_checks_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(_, &rt::name("term"), &LEAN_INST_QUOTE_NAME_MK_STR1),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("checks"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_NAME),
            ),
            eq = array_inst_beq(_, LEAN_NAME_INST_BEQ),
        ),
        decode =
            set(dec =
                lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_NAME)),
    )]
    checks: (),
    #[lake(
        get = rt::scalar_u8(&cfg, 6),
        field = lake_package_config_fixed_toolchain_inst_config_field(&x_1.clone(), &x_2.clone()),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("fixedToolchain"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    fixed_toolchain: (),
    #[lake(
        get = (rt::field(&cfg, 0)).clone(),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("packagesDir"),
            _,
            lake_package_config_to_workspace_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_WORKSPACE_CONFIG_PACKAGES_DIR_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_FILE_PATH_MK_STR1,
            eq = LEAN_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("packagesDir"),
                &LAKE_INST_TO_TOML_FILE_PATH,
            ),
            eq = TOML_ENC_INST_BEQ_FILE_PATH_LAKE,
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_FILE_PATH),
    )]
    packages_dir: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 1)), 0),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("buildType"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_BUILD_TYPE_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BUILD_TYPE_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_build_type_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("buildType"),
                &LAKE_INST_TO_TOML_BUILD_TYPE,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_build_type_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_BUILD_TYPE),
    )]
    build_type: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 0),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION,
            ),
        ),
        decode = set(
            dec = LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION,
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("leanOptions"),
                _,
                lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
                LAKE_LEAN_CONFIG_LEAN_OPTIONS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    lean_options: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 1),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLeanArgs"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_MORE_LEAN_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLeanArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_lean_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 2),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLeanArgs"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_WEAK_LEAN_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLeanArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_lean_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 3),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLeancArgs"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_MORE_LEANC_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLeancArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_leanc_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 4),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, LEAN_ENC_INST_TO_LEAN_LEAN_OPTION_MK_STR1),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                LAKE_INST_TO_TOML_ARRAY_LEAN_OPTION,
            ),
        ),
        decode = set(
            dec = LAKE_INST_DECODE_TOML_ARRAY_LEAN_OPTION,
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreServerOptions"),
                _,
                lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
                LAKE_LEAN_CONFIG_MORE_SERVER_OPTIONS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_server_options: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 5),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLeancArgs"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_WEAK_LEANC_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLeancArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_leanc_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 6),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreLinkObjs"),
                _,
                lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
                LAKE_LEAN_CONFIG_MORE_LINK_OBJS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_link_objs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 7),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("moreLinkLibs"),
                _,
                lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
                LAKE_LEAN_CONFIG_MORE_LINK_LIBS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    more_link_libs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 8),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("moreLinkArgs"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_MORE_LINK_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("moreLinkArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    more_link_args: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 9),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("weakLinkArgs"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_WEAK_LINK_ARGS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = lean_enc_inst_to_lean_array_mk_str1(
                _,
                lean_enc_inst_to_lean_of_quote(
                    _,
                    &rt::name("term"),
                    &lean_inst_quote_of_coe_htctt_syntax_cons_syntax_node_kind_nil(
                        _,
                        &LEAN_STR_LIT_KIND,
                        &rt::name("term"),
                        LEAN_INST_QUOTE_STRING_STR_LIT_KIND,
                        inst_coe_htct_of_coe_htc(
                            _,
                            _,
                            inst_coe_htc_of_coe_otc(
                                _,
                                _,
                                inst_coe_otc_of_coe_tc(
                                    _,
                                    _,
                                    inst_coe_tc_of_coe_1(_, _, LEAN_T_SYNTAX_INST_COE_STR_LIT_TERM),
                                ),
                            ),
                        ),
                    ),
                ),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("weakLinkArgs"),
                &lake_inst_to_toml_array(_, LAKE_INST_TO_TOML_STRING),
            ),
            eq = array_inst_beq(
                _,
                rt::field(
                    &(rt::field(&(rt::field(&(STRING_INST_LINEAR_ORDER_PACKAGE), 0)), 0)),
                    2,
                ),
            ),
        ),
        decode = set(dec =
            lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING)),
    )]
    weak_link_args: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 1)), 1),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("backend"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_BACKEND_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BACKEND_MK_STR1,
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_backend_boxed()),
            ),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("backend"),
                &LAKE_INST_TO_TOML_BACKEND,
            ),
            eq = inst_beq_of_decidable_eq(
                _,
                lean_obj::Value::into_obj(pap_lake_inst_decidable_eq_backend_boxed()),
            ),
        ),
        decode = set(dec = LAKE_INST_DECODE_TOML_BACKEND),
    )]
    backend: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 10),
        decl = opt(enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1),
        toml = smart(
            inst = lake_toml_table_inst_smart_insert_option_of_to_toml(_, LAKE_INST_TO_TOML_BOOL),
        ),
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("platformIndependent"),
                _,
                lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
                LAKE_LEAN_CONFIG_PLATFORM_INDEPENDENT_INST_CONFIG_FIELD,
            ),
        ),
    )]
    platform_independent: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 1)), 2),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("precompileImports"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_PRECOMPILE_IMPORTS_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("precompileImports"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    precompile_imports: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 11),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("dynlibs"),
                _,
                lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
                LAKE_LEAN_CONFIG_DYNLIBS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    dynlibs: (),
    #[lake(
        get = rt::field(&(rt::field(&cfg, 1)), 12),
        decl = not_empty(
            enc = lean_enc_inst_to_lean_array_mk_str1(_, lean_enc_inst_to_lean_target_mk_str1(_)),
        ),
        toml = smart(
            inst = lake_toml_inst_smart_insert_array_of_to_toml(
                _,
                lake_inst_to_toml_array(_, toml_enc_inst_to_toml_target(_)),
            ),
        ),
        decode = set(
            dec = lake_toml_value_inst_decode_toml_array(_, lake_inst_decode_toml_target(_)),
            field = lake_inst_config_field_of_config_parent(
                _,
                _,
                &rt::name("plugins"),
                _,
                lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
                LAKE_LEAN_CONFIG_PLUGINS_INST_CONFIG_FIELD,
            ),
        ),
    )]
    plugins: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 1)), 3),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("requiresModuleSystem"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_REQUIRES_MODULE_SYSTEM_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("requiresModuleSystem"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    requires_module_system: (),
    #[lake(
        get = rt::scalar_u8(&(rt::field(&cfg, 1)), 4),
        field = lake_inst_config_field_of_config_parent(
            _,
            _,
            &rt::name("allowNonModules"),
            _,
            lake_package_config_to_lean_config_inst_config_parent(&x_1.clone(), &x_2.clone()),
            LAKE_LEAN_CONFIG_ALLOW_NON_MODULES_INST_CONFIG_FIELD,
        ),
        decl = d(
            enc = LEAN_ENC_INST_TO_LEAN_BOOL_MK_STR1,
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        toml = d(
            enc = toml_enc_inst_encode_field_of_to_toml(
                _,
                _,
                &rt::name("allowNonModules"),
                &LAKE_INST_TO_TOML_BOOL,
            ),
            eq = inst_beq_of_decidable_eq(_, lean_obj::Value::into_obj(pap_bool_dec_eq_boxed())),
        ),
        decode = set(dec = LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
    )]
    allow_non_modules: (),
    #[lake(
        decode = set(
            dec =
                lake_toml_value_inst_decode_toml_array(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
            field =
                lake_package_config_more_server_args_inst_config_field(&x_1.clone(), &x_2.clone()),
        ),
    )]
    more_server_args: (),
    #[lake(
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
            field =
                lake_package_config_release_repo_q_inst_config_field(&x_1.clone(), &x_2.clone()),
        ),
    )]
    release_repo_q: (),
    #[lake(
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
            field =
                lake_package_config_build_archive_q_inst_config_field(&x_1.clone(), &x_2.clone()),
        ),
    )]
    build_archive_q: (),
    #[lake(
        decode = set(
            dec = LAKE_TOML_VALUE_INST_DECODE_TOML_STRING,
            field = lake_package_config_test_runner_inst_config_field(&x_1.clone(), &x_2.clone()),
        ),
    )]
    test_runner: (),
    #[lake(
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_STRING),
            field = lake_package_config_download_cache_service_q_inst_config_field(
                &x_1.clone(),
                &x_2.clone(),
            ),
        ),
    )]
    download_cache_service_q: (),
    #[lake(
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = lake_package_config_enable_artifact_cache_q_inst_config_field(
                &x_1.clone(),
                &x_2.clone(),
            ),
        ),
    )]
    enable_artifact_cache_q: (),
    #[lake(
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field = lake_package_config_restore_all_artifacts_q_inst_config_field(
                &x_1.clone(),
                &x_2.clone(),
            ),
        ),
    )]
    restore_all_artifacts_q: (),
    #[lake(
        decode = set(
            dec = lake_inst_decode_toml_option(_, LAKE_TOML_VALUE_INST_DECODE_TOML_BOOL),
            field =
                lake_package_config_builtin_lint_q_inst_config_field(&x_1.clone(), &x_2.clone()),
        ),
    )]
    builtin_lint_q: (),
}
