//! Typed readers of the globals this crate defines that the workspace reads, under their Lean
//! modules' paths: each reads the crate's own storage by its C symbol (spec 016).
//! Hand-maintained: a reader a port needs is added here. (An option's object has its name in its symbol.)
pub mod lean {
    pub mod add_decl {
        lean_obj::global! {
            pub static SORRY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_warn_sorry";
        }
    }
    pub mod attributes {
        lean_obj::global! {
            /// `Lean.instInhabitedAttributeExtensionState.default`
            pub static INST_INHABITED_ATTRIBUTE_EXTENSION_STATE_DEFAULT: lean_types::lean::attributes::AttributeExtensionState = "l_Lean_instInhabitedAttributeExtensionState_default";
            /// `Lean.attributeMapRef`
            pub static ATTRIBUTE_MAP_REF: lean_obj::Obj = "l_Lean_attributeMapRef";
            /// `Lean.attributeExtension`
            pub static ATTRIBUTE_EXTENSION: lean_types::lean::environment::PersistentEnvExtension<lean_types::lean::attributes::AttributeExtensionOLeanEntry, lean_types::Prod<lean_types::lean::attributes::AttributeExtensionOLeanEntry, lean_types::lean::attributes::AttributeImpl>, lean_types::lean::attributes::AttributeExtensionState> = "l_Lean_attributeExtension";
            /// `Lean.automationAttrsRef`
            pub static AUTOMATION_ATTRS_REF: lean_obj::Obj = "l_Lean_automationAttrsRef";
            /// `Lean.attributeImplBuilderTableRef`
            pub static ATTRIBUTE_IMPL_BUILDER_TABLE_REF: lean_obj::Obj = "l_Lean_attributeImplBuilderTableRef";
        }
    }
    pub mod aux_recursor {
        lean_obj::global! {
            /// `Lean.casesOnSuffix`
            pub static CASES_ON_SUFFIX: lean_obj::LString = "l_Lean_casesOnSuffix";
            /// `Lean.auxRecExt`
            pub static AUX_REC_EXT: lean_obj::Obj = "l_Lean_auxRecExt";
            /// `Lean.instInhabitedNoConfusionInfo.default`
            pub static DEFAULT: lean_types::lean::aux_recursor::NoConfusionInfo = "l_Lean_instInhabitedNoConfusionInfo_default";
            /// `Lean.belowSuffix`
            pub static BELOW_SUFFIX: lean_obj::LString = "l_Lean_belowSuffix";
            /// `Lean.recOnSuffix`
            pub static REC_ON_SUFFIX: lean_obj::LString = "l_Lean_recOnSuffix";
            /// `Lean.brecOnSuffix`
            pub static BREC_ON_SUFFIX: lean_obj::LString = "l_Lean_brecOnSuffix";
            /// `_private.Lean.AuxRecursor.0.Lean.sparseCasesOnExt`
            pub static SPARSE_CASES_ON_EXT: lean_obj::Obj = "l___private_Lean_AuxRecursor_0__Lean_sparseCasesOnExt";
            /// `Lean.noConfusionExt`
            pub static NO_CONFUSION_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::aux_recursor::NoConfusionInfo> = "l_Lean_noConfusionExt";
        }
    }
    pub mod class {
        lean_obj::global! {
            /// `Lean.classExtension`
            pub static CLASS_EXTENSION: lean_obj::Obj = "l_Lean_classExtension";
        }
    }
    pub mod compiler {
        pub mod c_simp_attr {
            lean_obj::global! {
                /// `Lean.Compiler.CSimp.instInhabitedState.default`
                pub static INST_INHABITED_STATE_DEFAULT: lean_types::lean::compiler::c_simp_attr::State = "l_Lean_Compiler_CSimp_instInhabitedState_default";
                /// `Lean.Compiler.CSimp.ext`
                pub static EXT: lean_obj::Obj = "l_Lean_Compiler_CSimp_ext";
                pub static LINTER_CSIMP_NONCOMPUTABLE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_linter_csimpNoncomputable";
            }
        }
        pub mod closed_term_cache {
            lean_obj::global! {
                /// `Lean.instInhabitedClosedTermCache.default`
                pub static DEFAULT: lean_types::lean::compiler::closed_term_cache::ClosedTermCache = "l_Lean_instInhabitedClosedTermCache_default";
                /// `Lean.closedTermCacheExt`
                pub static CLOSED_TERM_CACHE_EXT: lean_types::lean::environment::EnvExtension<lean_types::lean::compiler::closed_term_cache::ClosedTermCache> = "l_Lean_closedTermCacheExt";
            }
        }
        pub mod export_attr {
            lean_obj::global! {
                /// `Lean.exportAttr`
                pub static EXPORT_ATTR: lean_types::lean::attributes::ParametricAttribute<lean_types::init::prelude::Name> = "l_Lean_exportAttr";
            }
        }
        pub mod extern_attr {
            lean_obj::global! {
                /// `Lean.externAttr`
                pub static EXTERN_ATTR: lean_types::lean::attributes::ParametricAttribute<lean_types::lean::compiler::extern_attr::ExternAttrData> = "l_Lean_externAttr";
            }
        }
        pub mod ffi {
            lean_obj::global! {
                /// `Lean.Compiler.FFI.getCFlags'`
                pub static GET_C_FLAGS_PRIME: lean_obj::LArray<lean_obj::LString> = "l_Lean_Compiler_FFI_getCFlags_x27";
            }
        }
        pub mod implemented_by_attr {
            lean_obj::global! {
                /// `Lean.Compiler.implementedByAttr`
                pub static IMPLEMENTED_BY_ATTR: lean_types::lean::attributes::ParametricAttribute<lean_types::init::prelude::Name> = "l_Lean_Compiler_implementedByAttr";
            }
        }
        pub mod init_attr {
            lean_obj::global! {
                /// `Lean.builtinInitAttr`
                pub static BUILTIN_INIT_ATTR: lean_types::lean::attributes::ParametricAttribute<lean_types::init::prelude::Name> = "l_Lean_builtinInitAttr";
                /// `Lean.regularInitAttr`
                pub static REGULAR_INIT_ATTR: lean_types::lean::attributes::ParametricAttribute<lean_types::init::prelude::Name> = "l_Lean_regularInitAttr";
            }
        }
        pub mod inline_attrs {
            lean_obj::global! {
                /// `Lean.Compiler.inlineAttrs`
                pub static INLINE_ATTRS: lean_types::lean::attributes::EnumAttributes<lean_types::Boxed<lean_types::lean::compiler::inline_attrs::InlineAttributeKind>> = "l_Lean_Compiler_inlineAttrs";
            }
        }
        pub mod ir {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.IR.instInhabitedParam`
                    pub static INST_INHABITED_PARAM: lean_types::init::prelude::Inhabited<lean_types::lean::compiler::ir::basic::Param> = "l_Lean_IR_instInhabitedParam";
                    /// `Lean.IR.instInhabitedAlt.default_1`
                    pub static INST_INHABITED_ALT_DEFAULT_1: lean_types::lean::compiler::ir::basic::Alt = "l_Lean_IR_instInhabitedAlt_default__1";
                }
            }
            pub mod compiler_m {
                lean_obj::global! {
                    /// `Lean.IR.declMapExt`
                    pub static DECL_MAP_EXT: lean_obj::Obj = "l_Lean_IR_declMapExt";
                    /// `Lean.IR.tracePrefixOptionName`
                    pub static TRACE_PREFIX_OPTION_NAME: lean_types::init::prelude::Name = "l_Lean_IR_tracePrefixOptionName";
                }
            }
            pub mod format {
                lean_obj::global! {
                    /// `Lean.IR.instToStringExpr`
                    pub static INST_TO_STRING_EXPR: lean_types::init::data::to_string::basic::ToString<lean_types::lean::compiler::ir::basic::Expr> = "l_Lean_IR_instToStringExpr";
                    /// `Lean.IR.instToStringDecl`
                    pub static INST_TO_STRING_DECL: lean_types::init::data::to_string::basic::ToString<lean_types::lean::compiler::ir::basic::Decl> = "l_Lean_IR_instToStringDecl";
                    /// `Lean.IR.instToStringIRType`
                    pub static INST_TO_STRING_IR_TYPE: lean_types::init::data::to_string::basic::ToString<lean_types::lean::compiler::ir::basic::IRType> = "l_Lean_IR_instToStringIRType";
                }
            }
            pub mod unbox_result {
                lean_obj::global! {
                    /// `Lean.IR.UnboxResult.unboxAttr`
                    pub static UNBOX_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_IR_UnboxResult_unboxAttr";
                }
            }
        }
        pub mod lcnf {
            pub mod aux_decl_cache {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.instHashableAuxDeclCacheKey`
                    pub static INST_HASHABLE_AUX_DECL_CACHE_KEY: lean_types::init::prelude::Hashable<lean_types::lean::compiler::lcnf::aux_decl_cache::AuxDeclCacheKey> = "l_Lean_Compiler_LCNF_instHashableAuxDeclCacheKey";
                    /// `Lean.Compiler.LCNF.instBEqAuxDeclCacheKey`
                    pub static INST_B_EQ_AUX_DECL_CACHE_KEY: lean_types::init::prelude::BEq<lean_types::lean::compiler::lcnf::aux_decl_cache::AuxDeclCacheKey> = "l_Lean_Compiler_LCNF_instBEqAuxDeclCacheKey";
                }
            }
            pub mod config_options {
                lean_obj::global! {
                    pub static COMPILER_CHECK_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_LCNF_compiler_checkTypes";
                    pub static COMPILER_EXTRACT_CLOSED: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_LCNF_compiler_extract__closed";
                    pub static COMPILER_MAX_REC_INLINE: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Compiler_LCNF_compiler_maxRecInline";
                    pub static COMPILER_MAX_REC_INLINE_IF_REDUCE: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Compiler_LCNF_compiler_maxRecInlineIfReduce";
                    pub static COMPILER_MAX_REC_SPECIALIZE: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Compiler_LCNF_compiler_maxRecSpecialize";
                    pub static COMPILER_REUSE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_LCNF_compiler_reuse";
                    pub static COMPILER_SMALL: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Compiler_LCNF_compiler_small";
                }
            }
            pub mod elim_dead_branches {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.UnreachableBranches.functionSummariesExt`
                    pub static FUNCTION_SUMMARIES_EXT: lean_obj::Obj = "l_Lean_Compiler_LCNF_UnreachableBranches_functionSummariesExt";
                }
            }
            pub mod float_let_in {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.FloatLetIn.instInhabitedDecision.default`
                    pub static DEFAULT: lean_types::lean::compiler::lcnf::float_let_in::Decision = "l_Lean_Compiler_LCNF_FloatLetIn_instInhabitedDecision_default";
                    /// `Lean.Compiler.LCNF.FloatLetIn.instHashableDecision`
                    pub static INST_HASHABLE_DECISION: lean_types::init::prelude::Hashable<lean_types::lean::compiler::lcnf::float_let_in::Decision> = "l_Lean_Compiler_LCNF_FloatLetIn_instHashableDecision";
                    /// `Lean.Compiler.LCNF.FloatLetIn.instBEqDecision`
                    pub static INST_B_EQ_DECISION: lean_types::init::prelude::BEq<lean_types::lean::compiler::lcnf::float_let_in::Decision> = "l_Lean_Compiler_LCNF_FloatLetIn_instBEqDecision";
                }
            }
            pub mod infer_borrow {
                lean_obj::global! {
                    /// `_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.ParamMap.instHashableKey`
                    pub static INST_HASHABLE_KEY: lean_types::init::prelude::Hashable<lean_types::lean::compiler::lcnf::infer_borrow::Key> = "l___private_Lean_Compiler_LCNF_InferBorrow_0__Lean_Compiler_LCNF_ParamMap_instHashableKey";
                    /// `_private.Lean.Compiler.LCNF.InferBorrow.0.Lean.Compiler.LCNF.ParamMap.instBEqKey`
                    pub static INST_B_EQ_KEY: lean_types::init::prelude::BEq<lean_types::lean::compiler::lcnf::infer_borrow::Key> = "l___private_Lean_Compiler_LCNF_InferBorrow_0__Lean_Compiler_LCNF_ParamMap_instBEqKey";
                }
            }
            pub mod l_ctx {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.instInhabitedLCtx.default`
                    pub static DEFAULT: lean_types::lean::compiler::lcnf::l_ctx::LCtx = "l_Lean_Compiler_LCNF_instInhabitedLCtx_default";
                }
            }
            pub mod main {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.postponedCompileDeclsExt`
                    pub static POSTPONED_COMPILE_DECLS_EXT: lean_obj::Obj = "l_Lean_Compiler_LCNF_postponedCompileDeclsExt";
                }
            }
            pub mod pass_manager {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.instInhabitedPass`
                    pub static INST_INHABITED_PASS: lean_types::init::prelude::Inhabited<lean_types::lean::compiler::lcnf::pass_manager::Pass> = "l_Lean_Compiler_LCNF_instInhabitedPass";
                }
            }
            pub mod phase_ext {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.baseExt`
                    pub static BASE_EXT: lean_obj::Obj = "l_Lean_Compiler_LCNF_baseExt";
                    /// `Lean.Compiler.LCNF.impureExt`
                    pub static IMPURE_EXT: lean_types::lean::environment::EnvExtension<lean_obj::Obj> = "l_Lean_Compiler_LCNF_impureExt";
                    /// `Lean.Compiler.LCNF.monoExt`
                    pub static MONO_EXT: lean_obj::Obj = "l_Lean_Compiler_LCNF_monoExt";
                    /// `Lean.Compiler.LCNF.impureSigExt`
                    pub static IMPURE_SIG_EXT: lean_obj::Obj = "l_Lean_Compiler_LCNF_impureSigExt";
                }
            }
            pub mod simp {
                pub mod constant_fold {
                    lean_obj::global! {
                        /// `Lean.Compiler.LCNF.Simp.ConstantFold.folderExt`
                        pub static FOLDER_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::lean::compiler::lcnf::simp::constant_fold::FolderOleanEntry, lean_types::lean::compiler::lcnf::simp::constant_fold::FolderEntry, lean_types::Prod<lean_types::List<lean_types::lean::compiler::lcnf::simp::constant_fold::FolderEntry>, lean_types::lean::data::s_map::SMap<lean_types::init::prelude::Name, lean_obj::Obj>>> = "l_Lean_Compiler_LCNF_Simp_ConstantFold_folderExt";
                    }
                }
            }
            pub mod simple_ground_expr {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.instInhabitedSimpleGroundExpr.default`
                    pub static INST_INHABITED_SIMPLE_GROUND_EXPR_DEFAULT: lean_types::lean::compiler::lcnf::simple_ground_expr::SimpleGroundExpr = "l_Lean_Compiler_LCNF_instInhabitedSimpleGroundExpr_default";
                    /// `_private.Lean.Compiler.LCNF.SimpleGroundExpr.0.Lean.Compiler.LCNF.simpleGroundDeclExt`
                    pub static SIMPLE_GROUND_DECL_EXT: lean_types::lean::environment::EnvExtension<lean_types::lean::compiler::lcnf::simple_ground_expr::SimpleGroundExtState> = "l___private_Lean_Compiler_LCNF_SimpleGroundExpr_0__Lean_Compiler_LCNF_simpleGroundDeclExt";
                    /// `Lean.Compiler.LCNF.instInhabitedSimpleGroundExtState`
                    pub static INST_INHABITED_SIMPLE_GROUND_EXT_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::compiler::lcnf::simple_ground_expr::SimpleGroundExtState> = "l_Lean_Compiler_LCNF_instInhabitedSimpleGroundExtState";
                }
            }
            pub mod spec_info {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.specExtension`
                    pub static SPEC_EXTENSION: lean_obj::Obj = "l_Lean_Compiler_LCNF_specExtension";
                    /// `Lean.Compiler.LCNF.instToMessageDataSpecParamInfo`
                    pub static INST_TO_MESSAGE_DATA_SPEC_PARAM_INFO: lean_types::lean::message::ToMessageData<lean_types::lean::compiler::lcnf::spec_info::SpecParamInfo> = "l_Lean_Compiler_LCNF_instToMessageDataSpecParamInfo";
                    /// `Lean.Compiler.LCNF.instToMessageDataSpecEntry`
                    pub static INST_TO_MESSAGE_DATA_SPEC_ENTRY: lean_types::lean::message::ToMessageData<lean_types::lean::compiler::lcnf::spec_info::SpecEntry> = "l_Lean_Compiler_LCNF_instToMessageDataSpecEntry";
                }
            }
            pub mod specialize {
                lean_obj::global! {
                    /// `_private.Lean.Compiler.LCNF.Specialize.0.Lean.Compiler.LCNF.Specialize.specCacheExt`
                    pub static SPEC_CACHE_EXT: lean_obj::Obj = "l___private_Lean_Compiler_LCNF_Specialize_0__Lean_Compiler_LCNF_Specialize_specCacheExt";
                }
            }
            pub mod to_impure {
                lean_obj::global! {
                    /// `_private.Lean.Compiler.LCNF.ToImpure.0.Lean.Compiler.LCNF.taggedReturnAttr`
                    pub static TAGGED_RETURN_ATTR: lean_types::lean::attributes::TagAttribute = "l___private_Lean_Compiler_LCNF_ToImpure_0__Lean_Compiler_LCNF_taggedReturnAttr";
                }
            }
            pub mod to_impure_type {
                lean_obj::global! {
                    /// `_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.impureTypeExt`
                    pub static IMPURE_TYPE_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::expr::Expr> = "l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_impureTypeExt";
                    /// `_private.Lean.Compiler.LCNF.ToImpureType.0.Lean.Compiler.LCNF.ctorLayoutExt`
                    pub static CTOR_LAYOUT_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::compiler::lcnf::to_impure_type::CtorLayout> = "l___private_Lean_Compiler_LCNF_ToImpureType_0__Lean_Compiler_LCNF_ctorLayoutExt";
                }
            }
            pub mod types {
                lean_obj::global! {
                    /// `Lean.Compiler.LCNF.erasedExpr`
                    pub static ERASED_EXPR: lean_types::lean::expr::Expr = "l_Lean_Compiler_LCNF_erasedExpr";
                    /// `Lean.Compiler.LCNF.ImpureType.void`
                    pub static VOID: lean_types::lean::expr::Expr = "l_Lean_Compiler_LCNF_ImpureType_void";
                    /// `Lean.Compiler.LCNF.ImpureType.object`
                    pub static OBJECT: lean_types::lean::expr::Expr = "l_Lean_Compiler_LCNF_ImpureType_object";
                    /// `Lean.Compiler.LCNF.ImpureType.tagged`
                    pub static TAGGED: lean_types::lean::expr::Expr = "l_Lean_Compiler_LCNF_ImpureType_tagged";
                    /// `Lean.Compiler.LCNF.anyExpr`
                    pub static ANY_EXPR: lean_types::lean::expr::Expr = "l_Lean_Compiler_LCNF_anyExpr";
                }
            }
        }
        pub mod meta_attr {
            lean_obj::global! {
                /// `_private.Lean.Compiler.MetaAttr.0.Lean.metaExt`
                pub static META_EXT: lean_obj::Obj = "l___private_Lean_Compiler_MetaAttr_0__Lean_metaExt";
                /// `_private.Lean.Compiler.MetaAttr.0.Lean.declMetaExt`
                pub static DECL_META_EXT: lean_obj::Obj = "l___private_Lean_Compiler_MetaAttr_0__Lean_declMetaExt";
            }
        }
        pub mod mod_pkg_ext {
            lean_obj::global! {
                /// `_private.Lean.Compiler.ModPkgExt.0.Lean.modPkgExt`
                pub static MOD_PKG_EXT: lean_obj::Obj = "l___private_Lean_Compiler_ModPkgExt_0__Lean_modPkgExt";
            }
        }
        pub mod never_extract_attr {
            lean_obj::global! {
                /// `Lean.neverExtractAttr`
                pub static NEVER_EXTRACT_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_neverExtractAttr";
            }
        }
        pub mod noncomputable_attr {
            lean_obj::global! {
                /// `Lean.noncomputableExt`
                pub static NONCOMPUTABLE_EXT: lean_obj::Obj = "l_Lean_noncomputableExt";
            }
        }
        pub mod options {
            lean_obj::global! {
                pub static POSTPONE_COMPILE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_compiler_postponeCompile";
                pub static IN_LEAN_IR: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_compiler_inLeanIR";
                pub static COMPILER_CHECK: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_compiler_check";
                pub static COMPILER_CHECK_META: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_compiler_checkMeta";
                pub static COMPILER_IGNORE_BORROW_ANNOTATION: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_compiler_ignoreBorrowAnnotation";
                pub static COMPILER_RELAXED_META_CHECK: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_compiler_relaxedMetaCheck";
                pub static COMPILER_TRACE_UNNORMALIZED: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Compiler_compiler_traceUnnormalized";
            }
        }
        pub mod specialize {
            lean_obj::global! {
                /// `Lean.Compiler.specializeAttr`
                pub static SPECIALIZE_ATTR: lean_types::lean::attributes::ParametricAttribute<lean_obj::LArray<lean_obj::Nat>> = "l_Lean_Compiler_specializeAttr";
                /// `Lean.Compiler.weakSpecializeAttr`
                pub static WEAK_SPECIALIZE_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_Compiler_weakSpecializeAttr";
                /// `Lean.Compiler.nospecializeAttr`
                pub static NOSPECIALIZE_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_Compiler_nospecializeAttr";
            }
        }
    }
    pub mod core_m {
        lean_obj::global! {
            /// `Lean.Core.instMonadTraceCoreM`
            pub static INST_MONAD_TRACE_CORE_M: lean_types::lean::util::trace::MonadTrace<lean_obj::Obj> = "l_Lean_Core_instMonadTraceCoreM";
            /// `Lean.instMonadExceptOfExceptionCoreM`
            pub static INST_MONAD_EXCEPT_OF_EXCEPTION_CORE_M: lean_types::init::prelude::MonadExceptOf<lean_obj::Obj> = "l_Lean_instMonadExceptOfExceptionCoreM";
            /// `Lean.Core.instMonadRefCoreM`
            pub static INST_MONAD_REF_CORE_M: lean_types::init::prelude::MonadRef<lean_obj::Obj> = "l_Lean_Core_instMonadRefCoreM";
            /// `Lean.Core.instMonadEnvCoreM`
            pub static INST_MONAD_ENV_CORE_M: lean_types::lean::environment::MonadEnv<lean_obj::Obj> = "l_Lean_Core_instMonadEnvCoreM";
            /// `Lean.Core.instMonadDeclNameGeneratorCoreM`
            pub static INST_MONAD_DECL_NAME_GENERATOR_CORE_M: lean_types::lean::core_m::MonadDeclNameGenerator<lean_obj::Obj> = "l_Lean_Core_instMonadDeclNameGeneratorCoreM";
            /// `Lean.Core.instMonadOptionsCoreM`
            pub static INST_MONAD_OPTIONS_CORE_M: lean_types::lean::data::options::MonadOptions<lean_obj::Obj> = "l_Lean_Core_instMonadOptionsCoreM";
            pub static R_ASYNC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_async";
            /// `Lean.Core.instMonadLogCoreM`
            pub static INST_MONAD_LOG_CORE_M: lean_types::lean::log::MonadLog<lean_obj::Obj> = "l_Lean_Core_instMonadLogCoreM";
            /// `Lean.Core.instMonadQuotationCoreM`
            pub static INST_MONAD_QUOTATION_CORE_M: lean_types::init::prelude::MonadQuotation<lean_obj::Obj> = "l_Lean_Core_instMonadQuotationCoreM";
            /// `Lean.Core.instInhabitedCache.default`
            pub static INST_INHABITED_CACHE_DEFAULT: lean_types::lean::core_m::Cache = "l_Lean_Core_instInhabitedCache_default";
            /// `Lean.compileDeclsRef`
            pub static COMPILE_DECLS_REF: lean_obj::Obj = "l_Lean_compileDeclsRef";
            /// `Lean.Core.instMonadCoreM`
            pub static INST_MONAD_CORE_M: lean_types::init::prelude::Monad<lean_obj::Obj> = "l_Lean_Core_instMonadCoreM";
            pub static STDERR_AS_MESSAGES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Core_stderrAsMessages";
            /// `Lean.Core.instMonadInfoTreeCoreM`
            pub static INST_MONAD_INFO_TREE_CORE_M: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj> = "l_Lean_Core_instMonadInfoTreeCoreM";
            pub static THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_diagnostics_threshold";
            /// `Lean.useDiagnosticMsg`
            pub static USE_DIAGNOSTIC_MSG: lean_types::lean::message::MessageData = "l_Lean_useDiagnosticMsg";
            pub static IN_SERVER: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_inServer";
            /// `Lean.Core.instAddMessageContextCoreM`
            pub static INST_ADD_MESSAGE_CONTEXT_CORE_M: lean_types::lean::message::AddMessageContext<lean_obj::Obj> = "l_Lean_Core_instAddMessageContextCoreM";
            pub static MAX_HEARTBEATS: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_maxHeartbeats";
            pub static CMDLINE_SNAPSHOTS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_internal_cmdlineSnapshots";
            /// `Lean.instInhabitedRecordedDeps.default`
            pub static INST_INHABITED_RECORDED_DEPS_DEFAULT: lean_types::lean::core_m::RecordedDeps = "l_Lean_instInhabitedRecordedDeps_default";
            pub static DEBUG_MODULE_NAME_AT_TIMEOUT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Core_debug_moduleNameAtTimeout";
            pub static DIAGNOSTICS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_diagnostics";
        }
    }
    pub mod data {
        pub mod declaration_range {
            lean_obj::global! {
                /// `Lean.instInhabitedDeclarationRanges.default`
                pub static INST_INHABITED_DECLARATION_RANGES_DEFAULT: lean_types::lean::data::declaration_range::DeclarationRanges = "l_Lean_instInhabitedDeclarationRanges_default";
                /// `Lean.instToExprDeclarationRanges`
                pub static INST_TO_EXPR_DECLARATION_RANGES: lean_types::lean::to_expr::ToExpr<lean_types::lean::data::declaration_range::DeclarationRanges> = "l_Lean_instToExprDeclarationRanges";
                /// `Lean.instInhabitedDeclarationRanges`
                pub static INST_INHABITED_DECLARATION_RANGES: lean_types::init::prelude::Inhabited<lean_types::lean::data::declaration_range::DeclarationRanges> = "l_Lean_instInhabitedDeclarationRanges";
            }
        }
        pub mod format {
            lean_obj::global! {
                /// `Lean.instToFormatDataValue`
                pub static INST_TO_FORMAT_DATA_VALUE: lean_types::init::data::format::basic::ToFormat<lean_types::lean::data::kv_map::DataValue> = "l_Lean_instToFormatDataValue";
                /// `Lean.instToFormatName_lean`
                pub static INST_TO_FORMAT_NAME_LEAN: lean_types::init::data::format::basic::ToFormat<lean_types::init::prelude::Name> = "l_Lean_instToFormatName__lean";
                pub static FORMAT_INDENT: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Std_Format_format_indent";
                pub static FORMAT_UNICODE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Std_Format_format_unicode";
                pub static FORMAT_WIDTH: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Std_Format_format_width";
            }
        }
        pub mod json {
            pub mod from_to_json {
                pub mod basic {
                    lean_obj::global! {
                        /// `Lean.instFromJsonNat`
                        pub static INST_FROM_JSON_NAT: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_obj::Nat> = "l_Lean_instFromJsonNat";
                        /// `Lean.instToJsonName`
                        pub static INST_TO_JSON_NAME: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::init::prelude::Name> = "l_Lean_instToJsonName";
                        /// `Lean.instFromJsonName`
                        pub static INST_FROM_JSON_NAME: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::init::prelude::Name> = "l_Lean_instFromJsonName";
                        /// `Lean.instToJsonUSize`
                        pub static INST_TO_JSON_U_SIZE: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<usize>> = "l_Lean_instToJsonUSize";
                        /// `Lean.Json.instToJsonStructured`
                        pub static INST_TO_JSON_STRUCTURED: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::json::basic::Structured> = "l_Lean_Json_instToJsonStructured";
                        /// `Lean.Json.instFromJsonStructured`
                        pub static INST_FROM_JSON_STRUCTURED: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::json::basic::Structured> = "l_Lean_Json_instFromJsonStructured";
                        /// `Lean.instToJsonJson`
                        pub static INST_TO_JSON_JSON: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::json::basic::Json> = "l_Lean_instToJsonJson";
                        /// `Lean.instFromJsonJson`
                        pub static INST_FROM_JSON_JSON: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::json::basic::Json> = "l_Lean_instFromJsonJson";
                        /// `Lean.instToJsonNat`
                        pub static INST_TO_JSON_NAT: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_obj::Nat> = "l_Lean_instToJsonNat";
                        /// `Lean.instToJsonUInt64`
                        pub static INST_TO_JSON_U_INT64: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<u64>> = "l_Lean_instToJsonUInt64";
                    }
                }
            }
            pub mod printer {
                lean_obj::global! {
                    /// `Lean.Json.instToString`
                    pub static INST_TO_STRING: lean_types::init::data::to_string::basic::ToString<lean_types::lean::data::json::basic::Json> = "l_Lean_Json_instToString";
                }
            }
        }
        pub mod json_rpc {
            lean_obj::global! {
                /// `Lean.JsonRpc.instFromJsonMessage`
                pub static INST_FROM_JSON_MESSAGE: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::json_rpc::Message> = "l_Lean_JsonRpc_instFromJsonMessage";
                /// `Lean.JsonRpc.instBEqRequestID`
                pub static INST_B_EQ_REQUEST_ID: lean_types::init::prelude::BEq<lean_types::lean::data::json_rpc::RequestID> = "l_Lean_JsonRpc_instBEqRequestID";
                /// `Lean.JsonRpc.instInhabitedMessage`
                pub static INST_INHABITED_MESSAGE: lean_types::init::prelude::Inhabited<lean_types::lean::data::json_rpc::Message> = "l_Lean_JsonRpc_instInhabitedMessage";
                /// `Lean.JsonRpc.instToJsonMessage`
                pub static INST_TO_JSON_MESSAGE: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::json_rpc::Message> = "l_Lean_JsonRpc_instToJsonMessage";
                /// `Lean.JsonRpc.instHashableRequestID`
                pub static INST_HASHABLE_REQUEST_ID: lean_types::init::prelude::Hashable<lean_types::lean::data::json_rpc::RequestID> = "l_Lean_JsonRpc_instHashableRequestID";
            }
        }
        pub mod kv_map {
            lean_obj::global! {
                /// `Lean.KVMap.instValueString`
                pub static INST_VALUE_STRING: lean_types::lean::data::kv_map::Value<lean_obj::LString> = "l_Lean_KVMap_instValueString";
                /// `Lean.instBEqDataValue`
                pub static INST_B_EQ_DATA_VALUE: lean_types::init::prelude::BEq<lean_types::lean::data::kv_map::DataValue> = "l_Lean_instBEqDataValue";
                /// `Lean.KVMap.instValueBool`
                pub static INST_VALUE_BOOL: lean_types::lean::data::kv_map::Value<lean_types::Boxed<bool>> = "l_Lean_KVMap_instValueBool";
                /// `Lean.KVMap.instValueNat`
                pub static INST_VALUE_NAT: lean_types::lean::data::kv_map::Value<lean_obj::Nat> = "l_Lean_KVMap_instValueNat";
                /// `Lean.KVMap.empty`
                pub static EMPTY: lean_types::lean::data::kv_map::KVMap = "l_Lean_KVMap_empty";
                /// `Lean.instToStringDataValue`
                pub static INST_TO_STRING_DATA_VALUE: lean_types::init::data::to_string::basic::ToString<lean_types::lean::data::kv_map::DataValue> = "l_Lean_instToStringDataValue";
            }
        }
        pub mod lsp {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Lsp.instToJsonMarkupContent`
                    pub static INST_TO_JSON_MARKUP_CONTENT: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::MarkupContent> = "l_Lean_Lsp_instToJsonMarkupContent";
                    /// `Lean.Lsp.instToJsonTextDocumentEdit`
                    pub static INST_TO_JSON_TEXT_DOCUMENT_EDIT: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::TextDocumentEdit> = "l_Lean_Lsp_instToJsonTextDocumentEdit";
                    /// `Lean.Lsp.instFromJsonTextDocumentEdit`
                    pub static INST_FROM_JSON_TEXT_DOCUMENT_EDIT: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::basic::TextDocumentEdit> = "l_Lean_Lsp_instFromJsonTextDocumentEdit";
                    /// `Lean.Lsp.instToJsonRenameFile`
                    pub static INST_TO_JSON_RENAME_FILE: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::RenameFile> = "l_Lean_Lsp_instToJsonRenameFile";
                    /// `Lean.Lsp.instToJsonLocation`
                    pub static INST_TO_JSON_LOCATION: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::Location> = "l_Lean_Lsp_instToJsonLocation";
                    /// `Lean.Lsp.instToJsonTextDocumentIdentifier`
                    pub static INST_TO_JSON_TEXT_DOCUMENT_IDENTIFIER: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::TextDocumentIdentifier> = "l_Lean_Lsp_instToJsonTextDocumentIdentifier";
                    /// `Lean.Lsp.instToJsonTextEdit`
                    pub static INST_TO_JSON_TEXT_EDIT: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::TextEdit> = "l_Lean_Lsp_instToJsonTextEdit";
                    /// `Lean.Lsp.instFromJsonTextDocumentPositionParams`
                    pub static INST_FROM_JSON_TEXT_DOCUMENT_POSITION_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::basic::TextDocumentPositionParams> = "l_Lean_Lsp_instFromJsonTextDocumentPositionParams";
                    /// `Lean.Lsp.instFromJsonCreateFile`
                    pub static INST_FROM_JSON_CREATE_FILE: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::basic::CreateFile> = "l_Lean_Lsp_instFromJsonCreateFile";
                    /// `Lean.Lsp.instToJsonWorkspaceEdit`
                    pub static INST_TO_JSON_WORKSPACE_EDIT: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::WorkspaceEdit> = "l_Lean_Lsp_instToJsonWorkspaceEdit";
                    /// `Lean.Lsp.instFromJsonDeleteFile`
                    pub static INST_FROM_JSON_DELETE_FILE: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::basic::DeleteFile> = "l_Lean_Lsp_instFromJsonDeleteFile";
                    /// `Lean.Lsp.instFromJsonMarkupContent`
                    pub static INST_FROM_JSON_MARKUP_CONTENT: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::basic::MarkupContent> = "l_Lean_Lsp_instFromJsonMarkupContent";
                    /// `Lean.Lsp.instFromJsonTextEdit`
                    pub static INST_FROM_JSON_TEXT_EDIT: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::basic::TextEdit> = "l_Lean_Lsp_instFromJsonTextEdit";
                    /// `Lean.Lsp.instToJsonDeleteFile`
                    pub static INST_TO_JSON_DELETE_FILE: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::DeleteFile> = "l_Lean_Lsp_instToJsonDeleteFile";
                    /// `Lean.Lsp.instToJsonLocationLink`
                    pub static INST_TO_JSON_LOCATION_LINK: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::LocationLink> = "l_Lean_Lsp_instToJsonLocationLink";
                    /// `Lean.Lsp.instFromJsonRenameFile`
                    pub static INST_FROM_JSON_RENAME_FILE: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::basic::RenameFile> = "l_Lean_Lsp_instFromJsonRenameFile";
                    /// `Lean.Lsp.instToJsonCreateFile`
                    pub static INST_TO_JSON_CREATE_FILE: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic::CreateFile> = "l_Lean_Lsp_instToJsonCreateFile";
                }
            }
            pub mod basic_aux {
                lean_obj::global! {
                    /// `Lean.Lsp.instToJsonPosition`
                    pub static INST_TO_JSON_POSITION: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic_aux::Position> = "l_Lean_Lsp_instToJsonPosition";
                    /// `Lean.Lsp.instFromJsonRange`
                    pub static INST_FROM_JSON_RANGE: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::basic_aux::Range> = "l_Lean_Lsp_instFromJsonRange";
                    /// `Lean.Lsp.instOrdRange`
                    pub static INST_ORD_RANGE: lean_types::init::data::ord::basic::Ord<lean_types::lean::data::lsp::basic_aux::Range> = "l_Lean_Lsp_instOrdRange";
                    /// `Lean.Lsp.instBEqRange`
                    pub static INST_B_EQ_RANGE: lean_types::init::prelude::BEq<lean_types::lean::data::lsp::basic_aux::Range> = "l_Lean_Lsp_instBEqRange";
                    /// `Lean.Lsp.instHashableRange`
                    pub static INST_HASHABLE_RANGE: lean_types::init::prelude::Hashable<lean_types::lean::data::lsp::basic_aux::Range> = "l_Lean_Lsp_instHashableRange";
                    /// `Lean.Lsp.instToJsonRange`
                    pub static INST_TO_JSON_RANGE: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::basic_aux::Range> = "l_Lean_Lsp_instToJsonRange";
                }
            }
            pub mod cancel_params {
                lean_obj::global! {
                    /// `Lean.Lsp.instToJsonCancelParams`
                    pub static INST_TO_JSON_CANCEL_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::cancel_params::CancelParams> = "l_Lean_Lsp_instToJsonCancelParams";
                    /// `Lean.Lsp.instFromJsonCancelParams`
                    pub static INST_FROM_JSON_CANCEL_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::cancel_params::CancelParams> = "l_Lean_Lsp_instFromJsonCancelParams";
                }
            }
            pub mod capabilities {
                lean_obj::global! {
                    /// `Lean.Lsp.instFromJsonClientCapabilities`
                    pub static INST_FROM_JSON_CLIENT_CAPABILITIES: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::capabilities::ClientCapabilities> = "l_Lean_Lsp_instFromJsonClientCapabilities";
                }
            }
            pub mod client {
                lean_obj::global! {
                    /// `Lean.Lsp.instToJsonRegistrationParams`
                    pub static INST_TO_JSON_REGISTRATION_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::client::RegistrationParams> = "l_Lean_Lsp_instToJsonRegistrationParams";
                }
            }
            pub mod code_actions {
                lean_obj::global! {
                    /// `Lean.Lsp.instFromJsonCodeActionParams`
                    pub static INST_FROM_JSON_CODE_ACTION_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::code_actions::CodeActionParams> = "l_Lean_Lsp_instFromJsonCodeActionParams";
                    /// `Lean.Lsp.instToJsonCodeAction`
                    pub static INST_TO_JSON_CODE_ACTION: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::code_actions::CodeAction> = "l_Lean_Lsp_instToJsonCodeAction";
                    /// `Lean.Lsp.instFromJsonCodeAction`
                    pub static INST_FROM_JSON_CODE_ACTION: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::code_actions::CodeAction> = "l_Lean_Lsp_instFromJsonCodeAction";
                    /// `Lean.Lsp.instToJsonCodeActionParams`
                    pub static INST_TO_JSON_CODE_ACTION_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::code_actions::CodeActionParams> = "l_Lean_Lsp_instToJsonCodeActionParams";
                }
            }
            pub mod diagnostics {
                lean_obj::global! {
                    /// `Lean.Lsp.instToJsonPublishDiagnosticsParams`
                    pub static INST_TO_JSON_PUBLISH_DIAGNOSTICS_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::diagnostics::PublishDiagnosticsParams> = "l_Lean_Lsp_instToJsonPublishDiagnosticsParams";
                    /// `Lean.Lsp.instFromJsonPublishDiagnosticsParams`
                    pub static INST_FROM_JSON_PUBLISH_DIAGNOSTICS_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::diagnostics::PublishDiagnosticsParams> = "l_Lean_Lsp_instFromJsonPublishDiagnosticsParams";
                }
            }
            pub mod extra {
                lean_obj::global! {
                    /// `Lean.Lsp.instFromJsonRpcConnectParams`
                    pub static INST_FROM_JSON_RPC_CONNECT_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::RpcConnectParams> = "l_Lean_Lsp_instFromJsonRpcConnectParams";
                    /// `Lean.Lsp.instFromJsonLeanImport`
                    pub static INST_FROM_JSON_LEAN_IMPORT: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::LeanImport> = "l_Lean_Lsp_instFromJsonLeanImport";
                    /// `Lean.Lsp.instFromJsonLeanDidOpenTextDocumentParams`
                    pub static INST_FROM_JSON_LEAN_DID_OPEN_TEXT_DOCUMENT_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::LeanDidOpenTextDocumentParams> = "l_Lean_Lsp_instFromJsonLeanDidOpenTextDocumentParams";
                    /// `Lean.Lsp.instFromJsonRpcKeepAliveParams`
                    pub static INST_FROM_JSON_RPC_KEEP_ALIVE_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::RpcKeepAliveParams> = "l_Lean_Lsp_instFromJsonRpcKeepAliveParams";
                    /// `Lean.Lsp.instToJsonRpcCallParams`
                    pub static INST_TO_JSON_RPC_CALL_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::RpcCallParams> = "l_Lean_Lsp_instToJsonRpcCallParams";
                    /// `Lean.Lsp.instToJsonLeanPrepareModuleHierarchyParams`
                    pub static INST_TO_JSON_LEAN_PREPARE_MODULE_HIERARCHY_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::LeanPrepareModuleHierarchyParams> = "l_Lean_Lsp_instToJsonLeanPrepareModuleHierarchyParams";
                    /// `Lean.Lsp.instFromJsonRpcCallParams`
                    pub static INST_FROM_JSON_RPC_CALL_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::RpcCallParams> = "l_Lean_Lsp_instFromJsonRpcCallParams";
                    /// `Lean.Lsp.instFromJsonLeanFileProgressParams`
                    pub static INST_FROM_JSON_LEAN_FILE_PROGRESS_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::LeanFileProgressParams> = "l_Lean_Lsp_instFromJsonLeanFileProgressParams";
                    /// `Lean.Lsp.instFromJsonWaitForILeansParams`
                    pub static INST_FROM_JSON_WAIT_FOR_I_LEANS_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::WaitForILeansParams> = "l_Lean_Lsp_instFromJsonWaitForILeansParams";
                    /// `Lean.Lsp.instToJsonRpcConnectParams`
                    pub static INST_TO_JSON_RPC_CONNECT_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::RpcConnectParams> = "l_Lean_Lsp_instToJsonRpcConnectParams";
                    /// `Lean.Lsp.instToJsonLeanImport`
                    pub static INST_TO_JSON_LEAN_IMPORT: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::LeanImport> = "l_Lean_Lsp_instToJsonLeanImport";
                    /// `Lean.Lsp.instToJsonRpcConnected`
                    pub static INST_TO_JSON_RPC_CONNECTED: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<u64>> = "l_Lean_Lsp_instToJsonRpcConnected";
                    /// `Lean.Lsp.instToJsonWaitForILeansParams`
                    pub static INST_TO_JSON_WAIT_FOR_I_LEANS_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::WaitForILeansParams> = "l_Lean_Lsp_instToJsonWaitForILeansParams";
                    /// `Lean.Lsp.instToJsonWaitForDiagnosticsParams`
                    pub static INST_TO_JSON_WAIT_FOR_DIAGNOSTICS_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::WaitForDiagnosticsParams> = "l_Lean_Lsp_instToJsonWaitForDiagnosticsParams";
                    /// `Lean.Lsp.instFromJsonLeanModuleHierarchyImportsParams`
                    pub static INST_FROM_JSON_LEAN_MODULE_HIERARCHY_IMPORTS_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::LeanModuleHierarchyImportsParams> = "l_Lean_Lsp_instFromJsonLeanModuleHierarchyImportsParams";
                    /// `Lean.Lsp.instFromJsonLeanModule`
                    pub static INST_FROM_JSON_LEAN_MODULE: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::LeanModule> = "l_Lean_Lsp_instFromJsonLeanModule";
                    /// `Lean.Lsp.instToJsonPlainTermGoalParams`
                    pub static INST_TO_JSON_PLAIN_TERM_GOAL_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::PlainTermGoalParams> = "l_Lean_Lsp_instToJsonPlainTermGoalParams";
                    /// `Lean.Lsp.instFromJsonRpcConnected`
                    pub static INST_FROM_JSON_RPC_CONNECTED: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::Boxed<u64>> = "l_Lean_Lsp_instFromJsonRpcConnected";
                    /// `Lean.Lsp.instToJsonLeanModuleHierarchyImportedByParams`
                    pub static INST_TO_JSON_LEAN_MODULE_HIERARCHY_IMPORTED_BY_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::LeanModuleHierarchyImportedByParams> = "l_Lean_Lsp_instToJsonLeanModuleHierarchyImportedByParams";
                    /// `Lean.Lsp.instFromJsonRpcReleaseParams`
                    pub static INST_FROM_JSON_RPC_RELEASE_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::RpcReleaseParams> = "l_Lean_Lsp_instFromJsonRpcReleaseParams";
                    /// `Lean.Lsp.instToJsonPlainGoalParams`
                    pub static INST_TO_JSON_PLAIN_GOAL_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::PlainGoalParams> = "l_Lean_Lsp_instToJsonPlainGoalParams";
                    /// `Lean.Lsp.instFromJsonLeanPrepareModuleHierarchyParams`
                    pub static INST_FROM_JSON_LEAN_PREPARE_MODULE_HIERARCHY_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::LeanPrepareModuleHierarchyParams> = "l_Lean_Lsp_instFromJsonLeanPrepareModuleHierarchyParams";
                    /// `Lean.Lsp.instToJsonRpcKeepAliveParams`
                    pub static INST_TO_JSON_RPC_KEEP_ALIVE_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::RpcKeepAliveParams> = "l_Lean_Lsp_instToJsonRpcKeepAliveParams";
                    /// `Lean.Lsp.instToJsonLeanModuleHierarchyImportsParams`
                    pub static INST_TO_JSON_LEAN_MODULE_HIERARCHY_IMPORTS_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::LeanModuleHierarchyImportsParams> = "l_Lean_Lsp_instToJsonLeanModuleHierarchyImportsParams";
                    /// `Lean.Lsp.instFromJsonLeanModuleHierarchyImportedByParams`
                    pub static INST_FROM_JSON_LEAN_MODULE_HIERARCHY_IMPORTED_BY_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::extra::LeanModuleHierarchyImportedByParams> = "l_Lean_Lsp_instFromJsonLeanModuleHierarchyImportedByParams";
                    /// `Lean.Lsp.instToJsonLeanModule`
                    pub static INST_TO_JSON_LEAN_MODULE: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::LeanModule> = "l_Lean_Lsp_instToJsonLeanModule";
                    /// `Lean.Lsp.instToJsonLeanFileProgressParams`
                    pub static INST_TO_JSON_LEAN_FILE_PROGRESS_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::LeanFileProgressParams> = "l_Lean_Lsp_instToJsonLeanFileProgressParams";
                    /// `Lean.Lsp.instToJsonWaitForILeans`
                    pub static INST_TO_JSON_WAIT_FOR_I_LEANS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::WaitForILeans> = "l_Lean_Lsp_instToJsonWaitForILeans";
                    /// `Lean.Lsp.instToJsonRpcReleaseParams`
                    pub static INST_TO_JSON_RPC_RELEASE_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::RpcReleaseParams> = "l_Lean_Lsp_instToJsonRpcReleaseParams";
                    /// `Lean.Lsp.instToJsonLeanDidOpenTextDocumentParams`
                    pub static INST_TO_JSON_LEAN_DID_OPEN_TEXT_DOCUMENT_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::extra::LeanDidOpenTextDocumentParams> = "l_Lean_Lsp_instToJsonLeanDidOpenTextDocumentParams";
                }
            }
            pub mod init_shutdown {
                lean_obj::global! {
                    /// `Lean.Lsp.instFromJsonInitializationOptions`
                    pub static INST_FROM_JSON_INITIALIZATION_OPTIONS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::init_shutdown::InitializationOptions> = "l_Lean_Lsp_instFromJsonInitializationOptions";
                    /// `Lean.Lsp.instToJsonInitializeResult`
                    pub static INST_TO_JSON_INITIALIZE_RESULT: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::init_shutdown::InitializeResult> = "l_Lean_Lsp_instToJsonInitializeResult";
                    /// `Lean.Lsp.instFromJsonInitializedParams`
                    pub static INST_FROM_JSON_INITIALIZED_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::init_shutdown::InitializedParams> = "l_Lean_Lsp_instFromJsonInitializedParams";
                    /// `Lean.Lsp.instToJsonInitializeParams`
                    pub static INST_TO_JSON_INITIALIZE_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::init_shutdown::InitializeParams> = "l_Lean_Lsp_instToJsonInitializeParams";
                    /// `Lean.Lsp.instToJsonInitializedParams`
                    pub static INST_TO_JSON_INITIALIZED_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::init_shutdown::InitializedParams> = "l_Lean_Lsp_instToJsonInitializedParams";
                    /// `Lean.Lsp.instFromJsonInitializeParams`
                    pub static INST_FROM_JSON_INITIALIZE_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::init_shutdown::InitializeParams> = "l_Lean_Lsp_instFromJsonInitializeParams";
                    /// `Lean.Lsp.instFromJsonInitializeResult`
                    pub static INST_FROM_JSON_INITIALIZE_RESULT: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::init_shutdown::InitializeResult> = "l_Lean_Lsp_instFromJsonInitializeResult";
                    /// `Lean.Lsp.instFromJsonClientInfo`
                    pub static INST_FROM_JSON_CLIENT_INFO: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::init_shutdown::ClientInfo> = "l_Lean_Lsp_instFromJsonClientInfo";
                }
            }
            pub mod internal {
                lean_obj::global! {
                    /// `Lean.Lsp.instOrdRefIdent`
                    pub static INST_ORD_REF_IDENT: lean_types::init::data::ord::basic::Ord<lean_types::lean::data::lsp::internal::RefIdent> = "l_Lean_Lsp_instOrdRefIdent";
                    /// `Lean.Lsp.instInhabitedLeanQueryModuleResponse`
                    pub static INST_INHABITED_LEAN_QUERY_MODULE_RESPONSE: lean_types::init::prelude::Inhabited<lean_types::lean::data::lsp::internal::LeanQueryModuleResponse> = "l_Lean_Lsp_instInhabitedLeanQueryModuleResponse";
                    /// `Lean.Lsp.instFromJsonLeanIleanInfoParams`
                    pub static INST_FROM_JSON_LEAN_ILEAN_INFO_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::internal::LeanIleanInfoParams> = "l_Lean_Lsp_instFromJsonLeanIleanInfoParams";
                    /// `Lean.Lsp.instFromJsonLeanQueryModuleParams`
                    pub static INST_FROM_JSON_LEAN_QUERY_MODULE_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::internal::LeanQueryModuleParams> = "l_Lean_Lsp_instFromJsonLeanQueryModuleParams";
                    /// `Lean.Lsp.instFromJsonLeanStaleDependencyParams`
                    pub static INST_FROM_JSON_LEAN_STALE_DEPENDENCY_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::internal::LeanStaleDependencyParams> = "l_Lean_Lsp_instFromJsonLeanStaleDependencyParams";
                    /// `Lean.Lsp.instFromJsonLeanQueryModuleResponse`
                    pub static INST_FROM_JSON_LEAN_QUERY_MODULE_RESPONSE: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::internal::LeanQueryModuleResponse> = "l_Lean_Lsp_instFromJsonLeanQueryModuleResponse";
                    /// `Lean.Lsp.instToJsonLeanStaleDependencyParams`
                    pub static INST_TO_JSON_LEAN_STALE_DEPENDENCY_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::internal::LeanStaleDependencyParams> = "l_Lean_Lsp_instToJsonLeanStaleDependencyParams";
                    /// `Lean.Lsp.instFromJsonLeanLocationLink`
                    pub static INST_FROM_JSON_LEAN_LOCATION_LINK: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::internal::LeanLocationLink> = "l_Lean_Lsp_instFromJsonLeanLocationLink";
                    /// `Lean.Lsp.instToJsonLeanQueryModuleParams`
                    pub static INST_TO_JSON_LEAN_QUERY_MODULE_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::internal::LeanQueryModuleParams> = "l_Lean_Lsp_instToJsonLeanQueryModuleParams";
                    /// `Lean.Lsp.instToJsonLeanIleanInfoParams`
                    pub static INST_TO_JSON_LEAN_ILEAN_INFO_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::internal::LeanIleanInfoParams> = "l_Lean_Lsp_instToJsonLeanIleanInfoParams";
                    /// `Lean.Lsp.instFromJsonLeanILeanHeaderSetupInfoParams`
                    pub static INST_FROM_JSON_LEAN_I_LEAN_HEADER_SETUP_INFO_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::internal::LeanILeanHeaderSetupInfoParams> = "l_Lean_Lsp_instFromJsonLeanILeanHeaderSetupInfoParams";
                    /// `Lean.Lsp.instToJsonLeanQueryModuleResponse`
                    pub static INST_TO_JSON_LEAN_QUERY_MODULE_RESPONSE: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::internal::LeanQueryModuleResponse> = "l_Lean_Lsp_instToJsonLeanQueryModuleResponse";
                    /// `Lean.Lsp.instHashableRefIdent`
                    pub static INST_HASHABLE_REF_IDENT: lean_types::init::prelude::Hashable<lean_types::lean::data::lsp::internal::RefIdent> = "l_Lean_Lsp_instHashableRefIdent";
                    /// `Lean.Lsp.instBEqRefIdent`
                    pub static INST_B_EQ_REF_IDENT: lean_types::init::prelude::BEq<lean_types::lean::data::lsp::internal::RefIdent> = "l_Lean_Lsp_instBEqRefIdent";
                    /// `Lean.Lsp.instFromJsonLeanImportClosureParams`
                    pub static INST_FROM_JSON_LEAN_IMPORT_CLOSURE_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::internal::LeanImportClosureParams> = "l_Lean_Lsp_instFromJsonLeanImportClosureParams";
                    /// `Lean.Lsp.instToJsonLeanImportClosureParams`
                    pub static INST_TO_JSON_LEAN_IMPORT_CLOSURE_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::internal::LeanImportClosureParams> = "l_Lean_Lsp_instToJsonLeanImportClosureParams";
                }
            }
            pub mod ipc {
                lean_obj::global! {
                    /// `Lean.Lsp.Ipc.instToJsonCallHierarchy`
                    pub static INST_TO_JSON_CALL_HIERARCHY: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::ipc::CallHierarchy> = "l_Lean_Lsp_Ipc_instToJsonCallHierarchy";
                    /// `Lean.Lsp.Ipc.ipcStdioConfig`
                    pub static IPC_STDIO_CONFIG: lean_types::init::system::io::StdioConfig = "l_Lean_Lsp_Ipc_ipcStdioConfig";
                    /// `Lean.Lsp.Ipc.instToJsonModuleHierarchy`
                    pub static INST_TO_JSON_MODULE_HIERARCHY: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::ipc::ModuleHierarchy> = "l_Lean_Lsp_Ipc_instToJsonModuleHierarchy";
                }
            }
            pub mod language_features {
                lean_obj::global! {
                    /// `Lean.Lsp.instHashableCallHierarchyItem`
                    pub static INST_HASHABLE_CALL_HIERARCHY_ITEM: lean_types::init::prelude::Hashable<lean_types::lean::data::lsp::language_features::CallHierarchyItem> = "l_Lean_Lsp_instHashableCallHierarchyItem";
                    /// `Lean.Lsp.instToJsonCallHierarchyOutgoingCall`
                    pub static INST_TO_JSON_CALL_HIERARCHY_OUTGOING_CALL: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CallHierarchyOutgoingCall> = "l_Lean_Lsp_instToJsonCallHierarchyOutgoingCall";
                    /// `Lean.Lsp.instFromJsonCallHierarchyPrepareParams`
                    pub static INST_FROM_JSON_CALL_HIERARCHY_PREPARE_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::CallHierarchyPrepareParams> = "l_Lean_Lsp_instFromJsonCallHierarchyPrepareParams";
                    /// `Lean.Lsp.instToJsonCompletionParams`
                    pub static INST_TO_JSON_COMPLETION_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CompletionParams> = "l_Lean_Lsp_instToJsonCompletionParams";
                    /// `Lean.Lsp.instFromJsonCallHierarchyOutgoingCallsParams`
                    pub static INST_FROM_JSON_CALL_HIERARCHY_OUTGOING_CALLS_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::CallHierarchyOutgoingCallsParams> = "l_Lean_Lsp_instFromJsonCallHierarchyOutgoingCallsParams";
                    /// `Lean.Lsp.SemanticTokenType.names`
                    pub static SEMANTIC_TOKEN_TYPE_NAMES: lean_obj::LArray<lean_obj::LString> = "l_Lean_Lsp_SemanticTokenType_names";
                    /// `Lean.Lsp.instToJsonCompletionItem`
                    pub static INST_TO_JSON_COMPLETION_ITEM: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CompletionItem> = "l_Lean_Lsp_instToJsonCompletionItem";
                    /// `Lean.Lsp.instFromJsonWorkspaceSymbolParams`
                    pub static INST_FROM_JSON_WORKSPACE_SYMBOL_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::WorkspaceSymbolParams> = "l_Lean_Lsp_instFromJsonWorkspaceSymbolParams";
                    /// `Lean.Lsp.instToJsonCallHierarchyOutgoingCallsParams`
                    pub static INST_TO_JSON_CALL_HIERARCHY_OUTGOING_CALLS_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CallHierarchyOutgoingCallsParams> = "l_Lean_Lsp_instToJsonCallHierarchyOutgoingCallsParams";
                    /// `Lean.Lsp.instFromJsonCallHierarchyIncomingCall`
                    pub static INST_FROM_JSON_CALL_HIERARCHY_INCOMING_CALL: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::CallHierarchyIncomingCall> = "l_Lean_Lsp_instFromJsonCallHierarchyIncomingCall";
                    /// `Lean.Lsp.instFromJsonResolvableCompletionItemData`
                    pub static INST_FROM_JSON_RESOLVABLE_COMPLETION_ITEM_DATA: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::ResolvableCompletionItemData> = "l_Lean_Lsp_instFromJsonResolvableCompletionItemData";
                    /// `Lean.Lsp.instFromJsonReferenceParams`
                    pub static INST_FROM_JSON_REFERENCE_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::ReferenceParams> = "l_Lean_Lsp_instFromJsonReferenceParams";
                    /// `Lean.Lsp.instToJsonCallHierarchyIncomingCall`
                    pub static INST_TO_JSON_CALL_HIERARCHY_INCOMING_CALL: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CallHierarchyIncomingCall> = "l_Lean_Lsp_instToJsonCallHierarchyIncomingCall";
                    /// `Lean.Lsp.instToJsonCallHierarchyItem`
                    pub static INST_TO_JSON_CALL_HIERARCHY_ITEM: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CallHierarchyItem> = "l_Lean_Lsp_instToJsonCallHierarchyItem";
                    /// `Lean.Lsp.instFromJsonPrepareRenameParams`
                    pub static INST_FROM_JSON_PREPARE_RENAME_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::PrepareRenameParams> = "l_Lean_Lsp_instFromJsonPrepareRenameParams";
                    /// `Lean.Lsp.instToJsonCallHierarchyPrepareParams`
                    pub static INST_TO_JSON_CALL_HIERARCHY_PREPARE_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CallHierarchyPrepareParams> = "l_Lean_Lsp_instToJsonCallHierarchyPrepareParams";
                    /// `Lean.Lsp.instFromJsonCompletionList`
                    pub static INST_FROM_JSON_COMPLETION_LIST: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::CompletionList> = "l_Lean_Lsp_instFromJsonCompletionList";
                    /// `Lean.Lsp.instBEqCallHierarchyItem`
                    pub static INST_B_EQ_CALL_HIERARCHY_ITEM: lean_types::init::prelude::BEq<lean_types::lean::data::lsp::language_features::CallHierarchyItem> = "l_Lean_Lsp_instBEqCallHierarchyItem";
                    /// `Lean.Lsp.instFromJsonCallHierarchyOutgoingCall`
                    pub static INST_FROM_JSON_CALL_HIERARCHY_OUTGOING_CALL: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::CallHierarchyOutgoingCall> = "l_Lean_Lsp_instFromJsonCallHierarchyOutgoingCall";
                    /// `Lean.Lsp.instToJsonCompletionList`
                    pub static INST_TO_JSON_COMPLETION_LIST: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CompletionList> = "l_Lean_Lsp_instToJsonCompletionList";
                    /// `Lean.Lsp.instToJsonCallHierarchyIncomingCallsParams`
                    pub static INST_TO_JSON_CALL_HIERARCHY_INCOMING_CALLS_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::CallHierarchyIncomingCallsParams> = "l_Lean_Lsp_instToJsonCallHierarchyIncomingCallsParams";
                    /// `Lean.Lsp.instFromJsonRenameParams`
                    pub static INST_FROM_JSON_RENAME_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::RenameParams> = "l_Lean_Lsp_instFromJsonRenameParams";
                    /// `Lean.Lsp.instFromJsonCompletionParams`
                    pub static INST_FROM_JSON_COMPLETION_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::CompletionParams> = "l_Lean_Lsp_instFromJsonCompletionParams";
                    /// `Lean.Lsp.instFromJsonCallHierarchyItem`
                    pub static INST_FROM_JSON_CALL_HIERARCHY_ITEM: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::CallHierarchyItem> = "l_Lean_Lsp_instFromJsonCallHierarchyItem";
                    /// `Lean.Lsp.instToJsonReferenceParams`
                    pub static INST_TO_JSON_REFERENCE_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::ReferenceParams> = "l_Lean_Lsp_instToJsonReferenceParams";
                    /// `Lean.Lsp.SemanticTokenModifier.names`
                    pub static SEMANTIC_TOKEN_MODIFIER_NAMES: lean_obj::LArray<lean_obj::LString> = "l_Lean_Lsp_SemanticTokenModifier_names";
                    /// `Lean.Lsp.instToJsonSymbolInformation`
                    pub static INST_TO_JSON_SYMBOL_INFORMATION: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::SymbolInformation> = "l_Lean_Lsp_instToJsonSymbolInformation";
                    /// `Lean.Lsp.instToJsonWorkspaceSymbolParams`
                    pub static INST_TO_JSON_WORKSPACE_SYMBOL_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::WorkspaceSymbolParams> = "l_Lean_Lsp_instToJsonWorkspaceSymbolParams";
                    /// `Lean.Lsp.instFromJsonInlayHintLabelPart`
                    pub static INST_FROM_JSON_INLAY_HINT_LABEL_PART: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::InlayHintLabelPart> = "l_Lean_Lsp_instFromJsonInlayHintLabelPart";
                    /// `Lean.Lsp.instToJsonInlayHintLabelPart`
                    pub static INST_TO_JSON_INLAY_HINT_LABEL_PART: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::InlayHintLabelPart> = "l_Lean_Lsp_instToJsonInlayHintLabelPart";
                    /// `Lean.Lsp.instToJsonResolvableCompletionItemData`
                    pub static INST_TO_JSON_RESOLVABLE_COMPLETION_ITEM_DATA: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::ResolvableCompletionItemData> = "l_Lean_Lsp_instToJsonResolvableCompletionItemData";
                    /// `Lean.Lsp.instToJsonInlayHintParams`
                    pub static INST_TO_JSON_INLAY_HINT_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::language_features::InlayHintParams> = "l_Lean_Lsp_instToJsonInlayHintParams";
                    /// `Lean.Lsp.instFromJsonCallHierarchyIncomingCallsParams`
                    pub static INST_FROM_JSON_CALL_HIERARCHY_INCOMING_CALLS_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::language_features::CallHierarchyIncomingCallsParams> = "l_Lean_Lsp_instFromJsonCallHierarchyIncomingCallsParams";
                }
            }
            pub mod text_sync {
                lean_obj::global! {
                    /// `Lean.Lsp.instToJsonDidOpenTextDocumentParams`
                    pub static INST_TO_JSON_DID_OPEN_TEXT_DOCUMENT_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::text_sync::DidOpenTextDocumentParams> = "l_Lean_Lsp_instToJsonDidOpenTextDocumentParams";
                    /// `Lean.Lsp.instToJsonDidChangeTextDocumentParams`
                    pub static INST_TO_JSON_DID_CHANGE_TEXT_DOCUMENT_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams> = "l_Lean_Lsp_instToJsonDidChangeTextDocumentParams";
                    /// `Lean.Lsp.instToJsonDidCloseTextDocumentParams`
                    pub static INST_TO_JSON_DID_CLOSE_TEXT_DOCUMENT_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::text_sync::DidCloseTextDocumentParams> = "l_Lean_Lsp_instToJsonDidCloseTextDocumentParams";
                    /// `Lean.Lsp.instFromJsonDidCloseTextDocumentParams`
                    pub static INST_FROM_JSON_DID_CLOSE_TEXT_DOCUMENT_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::text_sync::DidCloseTextDocumentParams> = "l_Lean_Lsp_instFromJsonDidCloseTextDocumentParams";
                    /// `Lean.Lsp.instFromJsonDidChangeTextDocumentParams`
                    pub static INST_FROM_JSON_DID_CHANGE_TEXT_DOCUMENT_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::text_sync::DidChangeTextDocumentParams> = "l_Lean_Lsp_instFromJsonDidChangeTextDocumentParams";
                    /// `Lean.Lsp.instFromJsonDidSaveTextDocumentParams`
                    pub static INST_FROM_JSON_DID_SAVE_TEXT_DOCUMENT_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::text_sync::DidSaveTextDocumentParams> = "l_Lean_Lsp_instFromJsonDidSaveTextDocumentParams";
                }
            }
            pub mod workspace {
                lean_obj::global! {
                    /// `Lean.Lsp.instFromJsonDidChangeWatchedFilesParams`
                    pub static INST_FROM_JSON_DID_CHANGE_WATCHED_FILES_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::workspace::DidChangeWatchedFilesParams> = "l_Lean_Lsp_instFromJsonDidChangeWatchedFilesParams";
                    /// `Lean.Lsp.instFromJsonWorkspaceFolder`
                    pub static INST_FROM_JSON_WORKSPACE_FOLDER: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::data::lsp::workspace::WorkspaceFolder> = "l_Lean_Lsp_instFromJsonWorkspaceFolder";
                    /// `Lean.Lsp.instToJsonDidChangeWatchedFilesRegistrationOptions`
                    pub static INST_TO_JSON_DID_CHANGE_WATCHED_FILES_REGISTRATION_OPTIONS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::data::lsp::workspace::DidChangeWatchedFilesRegistrationOptions> = "l_Lean_Lsp_instToJsonDidChangeWatchedFilesRegistrationOptions";
                }
            }
        }
        pub mod name_map {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.NameSet.empty`
                    pub static NAME_SET_EMPTY: lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name> = "l_Lean_NameSet_empty";
                    /// `Lean.NameSet.instInhabited`
                    pub static NAME_SET_INST_INHABITED: lean_types::init::prelude::Inhabited<lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name>> = "l_Lean_NameSet_instInhabited";
                }
            }
        }
        pub mod options {
            lean_obj::global! {
                /// `Lean.Options.instInhabited`
                pub static INST_INHABITED: lean_types::init::prelude::Inhabited<lean_types::lean::data::options::Options> = "l_Lean_Options_instInhabited";
                /// `Lean.Options.instBEq`
                pub static INST_B_EQ: lean_types::init::prelude::BEq<lean_types::lean::data::options::Options> = "l_Lean_Options_instBEq";
                /// `_private.Lean.Data.Options.0.Lean.optionDeclsRef`
                pub static OPTION_DECLS_REF: lean_obj::Obj = "l___private_Lean_Data_Options_0__Lean_optionDeclsRef";
                /// `Lean.Options.empty`
                pub static EMPTY: lean_types::lean::data::options::Options = "l_Lean_Options_empty";
            }
        }
        pub mod position {
            lean_obj::global! {
                /// `Lean.instInhabitedFileMap.default`
                pub static INST_INHABITED_FILE_MAP_DEFAULT: lean_types::lean::data::position::FileMap = "l_Lean_instInhabitedFileMap_default";
                /// `Lean.instInhabitedFileMap`
                pub static INST_INHABITED_FILE_MAP: lean_types::init::prelude::Inhabited<lean_types::lean::data::position::FileMap> = "l_Lean_instInhabitedFileMap";
            }
        }
    }
    pub mod declaration {
        lean_obj::global! {
            /// `Lean.instInhabitedConstantInfo`
            pub static INST_INHABITED_CONSTANT_INFO: lean_types::init::prelude::Inhabited<lean_types::lean::declaration::ConstantInfo> = "l_Lean_instInhabitedConstantInfo";
            /// `Lean.instInhabitedInductiveType.default`
            pub static INST_INHABITED_INDUCTIVE_TYPE_DEFAULT: lean_types::lean::declaration::InductiveType = "l_Lean_instInhabitedInductiveType_default";
            /// `Lean.instInhabitedInductiveVal.default`
            pub static INST_INHABITED_INDUCTIVE_VAL_DEFAULT: lean_types::lean::declaration::InductiveVal = "l_Lean_instInhabitedInductiveVal_default";
            /// `Lean.instInhabitedConstantVal`
            pub static INST_INHABITED_CONSTANT_VAL: lean_types::init::prelude::Inhabited<lean_types::lean::declaration::ConstantVal> = "l_Lean_instInhabitedConstantVal";
        }
    }
    pub mod declaration_range {
        lean_obj::global! {
            /// `Lean.declRangeExt`
            pub static DECL_RANGE_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::data::declaration_range::DeclarationRanges> = "l_Lean_declRangeExt";
            /// `Lean.builtinDeclRanges`
            pub static BUILTIN_DECL_RANGES: lean_obj::Obj = "l_Lean_builtinDeclRanges";
        }
    }
    pub mod def_eq_attrib {
        lean_obj::global! {
            pub static USE_BACKWARD: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_backward_defeqAttrib_useBackward";
            /// `Lean.defeqAttr`
            pub static DEFEQ_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_defeqAttr";
            /// `Lean.backwardDefeqAttr`
            pub static BACKWARD_DEFEQ_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_backwardDefeqAttr";
        }
    }
    pub mod deprecated_module {
        lean_obj::global! {
            pub static MODULE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_linter_deprecated_module";
            /// `Lean.deprecatedModuleExt`
            pub static DEPRECATED_MODULE_EXT: lean_obj::Obj = "l_Lean_deprecatedModuleExt";
        }
    }
    pub mod doc_string {
        pub mod deferred_check {
            lean_obj::global! {
                /// `Lean.Doc.deferredCheckExt`
                pub static DEFERRED_CHECK_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::lean::doc_string::deferred_check::DeferredCheck, lean_types::lean::doc_string::deferred_check::DeferredCheck, lean_obj::LArray<lean_types::lean::doc_string::deferred_check::DeferredCheck>> = "l_Lean_Doc_deferredCheckExt";
            }
        }
        pub mod extension {
            lean_obj::global! {
                /// `_private.Lean.DocString.Extension.0.Lean.inheritDocStringExt`
                pub static INHERIT_DOC_STRING_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::init::prelude::Name> = "l___private_Lean_DocString_Extension_0__Lean_inheritDocStringExt";
                /// `_private.Lean.DocString.Extension.0.Lean.moduleDocExt`
                pub static MODULE_DOC_EXT: lean_obj::Obj = "l___private_Lean_DocString_Extension_0__Lean_moduleDocExt";
                /// `_private.Lean.DocString.Extension.0.Lean.builtinDocStrings`
                pub static BUILTIN_DOC_STRINGS: lean_obj::Obj = "l___private_Lean_DocString_Extension_0__Lean_builtinDocStrings";
                /// `_private.Lean.DocString.Extension.0.Lean.builtinVersoDocStrings`
                pub static BUILTIN_VERSO_DOC_STRINGS: lean_obj::Obj = "l___private_Lean_DocString_Extension_0__Lean_builtinVersoDocStrings";
                /// `Lean.instInhabitedVersoModuleDocs.default`
                pub static INST_INHABITED_VERSO_MODULE_DOCS_DEFAULT: lean_types::lean::doc_string::extension::VersoModuleDocs = "l_Lean_instInhabitedVersoModuleDocs_default";
                /// `Lean.docStringExt`
                pub static DOC_STRING_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_obj::LString> = "l_Lean_docStringExt";
                /// `Lean.instInhabitedVersoModuleDocs`
                pub static INST_INHABITED_VERSO_MODULE_DOCS: lean_types::init::prelude::Inhabited<lean_types::lean::doc_string::extension::VersoModuleDocs> = "l_Lean_instInhabitedVersoModuleDocs";
                /// `Lean.versoDocStringExt`
                pub static VERSO_DOC_STRING_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::doc_string::extension::VersoDocString> = "l_Lean_versoDocStringExt";
                /// `Lean.instInhabitedVersoDocString.default`
                pub static INST_INHABITED_VERSO_DOC_STRING_DEFAULT: lean_types::lean::doc_string::extension::VersoDocString = "l_Lean_instInhabitedVersoDocString_default";
                /// `Lean.VersoModuleDocs.instReprSnippet`
                pub static INST_REPR_SNIPPET: lean_types::init::data::repr::Repr<lean_types::lean::doc_string::extension::Snippet> = "l_Lean_VersoModuleDocs_instReprSnippet";
                /// `_private.Lean.DocString.Extension.0.Lean.versoModuleDocExt`
                pub static VERSO_MODULE_DOC_EXT: lean_obj::Obj = "l___private_Lean_DocString_Extension_0__Lean_versoModuleDocExt";
                pub static DOC_VERSO: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_doc_verso";
                pub static DOC_VERSO_MODULE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_doc_verso_module";
            }
        }
        pub mod links {
            lean_obj::global! {
                /// `Lean.manualRoot`
                pub static MANUAL_ROOT: lean_obj::LString = "l_Lean_manualRoot";
                /// `Lean.manualDomains`
                pub static MANUAL_DOMAINS: lean_types::List<lean_obj::LString> = "l_Lean_manualDomains";
                /// `Lean.errorExplanationManualDomain`
                pub static ERROR_EXPLANATION_MANUAL_DOMAIN: lean_obj::LString = "l_Lean_errorExplanationManualDomain";
            }
        }
        pub mod markdown {
            lean_obj::global! {
                /// `_private.Lean.DocString.Markdown.0.Lean.Doc.builtinInlineMdRenderers`
                pub static BUILTIN_INLINE_MD_RENDERERS: lean_obj::Obj = "l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinInlineMdRenderers";
                /// `Lean.Doc.docInlineMdExt`
                pub static DOC_INLINE_MD_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_types::init::prelude::Name>, lean_types::Prod<lean_types::init::prelude::Name, lean_types::init::prelude::Name>, lean_types::lean::doc_string::markdown::MdRendererState> = "l_Lean_Doc_docInlineMdExt";
                /// `_private.Lean.DocString.Markdown.0.Lean.Doc.builtinBlockMdRenderers`
                pub static BUILTIN_BLOCK_MD_RENDERERS: lean_obj::Obj = "l___private_Lean_DocString_Markdown_0__Lean_Doc_builtinBlockMdRenderers";
                /// `Lean.Doc.instInhabitedMdRendererState`
                pub static INST_INHABITED_MD_RENDERER_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::doc_string::markdown::MdRendererState> = "l_Lean_Doc_instInhabitedMdRendererState";
                /// `Lean.Doc.instToMarkdownVersoDocString`
                pub static INST_TO_MARKDOWN_VERSO_DOC_STRING: lean_types::lean::doc_string::markdown::ToMarkdown<lean_types::lean::doc_string::extension::VersoDocString> = "l_Lean_Doc_instToMarkdownVersoDocString";
                /// `Lean.Doc.instMarkdownInlineElabInline`
                pub static INST_MARKDOWN_INLINE_ELAB_INLINE: lean_types::lean::doc_string::markdown::MarkdownInline<lean_types::lean::doc_string::extension::ElabInline> = "l_Lean_Doc_instMarkdownInlineElabInline";
                /// `Lean.Doc.docBlockMdExt`
                pub static DOC_BLOCK_MD_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_types::init::prelude::Name>, lean_types::Prod<lean_types::init::prelude::Name, lean_types::init::prelude::Name>, lean_types::lean::doc_string::markdown::MdRendererState> = "l_Lean_Doc_docBlockMdExt";
            }
        }
        pub mod parser {
            lean_obj::global! {
                /// `Lean.Doc.Parser.documentInfo`
                pub static DOCUMENT_INFO: lean_types::lean::parser::types::ParserInfo = "l_Lean_Doc_Parser_documentInfo";
                /// `Lean.Doc.Parser.metadataContents`
                pub static METADATA_CONTENTS: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_metadataContents";
                /// `Lean.Doc.Parser.documentKinds`
                pub static DOCUMENT_KINDS: lean_types::List<lean_types::init::prelude::Name> = "l_Lean_Doc_Parser_documentKinds";
            }
        }
        pub mod syntax {
            lean_obj::global! {
                /// `Lean.Doc.Parser.Arg.named_no_paren`
                pub static NAMED_NO_PAREN: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_Arg_named__no__paren";
                /// `Lean.Doc.Parser.LinkTarget.ref`
                pub static R_REF: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_LinkTarget_ref";
                /// `_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.inlineCode`
                pub static INLINE_CODE: lean_types::lean::parser::types::Parser = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_inlineCode";
                /// `Lean.Doc.Parser.block`
                pub static BLOCK: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_block";
                /// `Lean.Doc.Parser.versoImageAlt`
                pub static VERSO_IMAGE_ALT: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_versoImageAlt";
                /// `Lean.Doc.Parser.arg`
                pub static ARG: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_arg";
                /// `Lean.Doc.Parser.directiveDelimiter`
                pub static DIRECTIVE_DELIMITER: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_directiveDelimiter";
                /// `Lean.Doc.Parser.Arg.flag_on`
                pub static FLAG_ON: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_Arg_flag__on";
                /// `Lean.Doc.Parser.listMarker`
                pub static LIST_MARKER: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_listMarker";
                /// `Lean.Doc.Parser.versoLinkRefUrl`
                pub static VERSO_LINK_REF_URL: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_versoLinkRefUrl";
                /// `Lean.Doc.versoLinkUrlKind`
                pub static VERSO_LINK_URL_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_versoLinkUrlKind";
                /// `Lean.Doc.Parser.versoCodeBlock`
                pub static VERSO_CODE_BLOCK: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_versoCodeBlock";
                /// `Lean.Doc.parseFailureKind`
                pub static PARSE_FAILURE_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_parseFailureKind";
                /// `_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.descItemMarker`
                pub static DESC_ITEM_MARKER: lean_types::lean::parser::types::Parser = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_descItemMarker";
                /// `Lean.Doc.Parser.versoCode`
                pub static VERSO_CODE: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_versoCode";
                /// `_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.unorderedListMarker`
                pub static UNORDERED_LIST_MARKER: lean_types::lean::parser::types::Parser = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_unorderedListMarker";
                /// `Lean.Doc.Parser.linkTarget`
                pub static LINK_TARGET: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_linkTarget";
                /// `Lean.Doc.versoCodeKind`
                pub static VERSO_CODE_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_versoCodeKind";
                /// `Lean.Doc.Parser.versoText`
                pub static VERSO_TEXT: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_versoText";
                /// `Lean.Doc.Parser.emphDelimiter`
                pub static EMPH_DELIMITER: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_emphDelimiter";
                /// `Lean.Doc.versoLinkRefUrlKind`
                pub static VERSO_LINK_REF_URL_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_versoLinkRefUrlKind";
                /// `Lean.Doc.Parser.codeDelimiter`
                pub static CODE_DELIMITER: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_codeDelimiter";
                /// `Lean.Doc.versoCodeBlockKind`
                pub static VERSO_CODE_BLOCK_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_versoCodeBlockKind";
                /// `Lean.Doc.Parser.inlineMathMarker`
                pub static INLINE_MATH_MARKER: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_inlineMathMarker";
                /// `_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.numberAtom`
                pub static NUMBER_ATOM: lean_types::lean::parser::types::Parser = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_numberAtom";
                /// `_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.metadataContentsLit`
                pub static METADATA_CONTENTS_LIT: lean_types::lean::parser::types::Parser = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_metadataContentsLit";
                /// `Lean.Doc.Parser.ArgVal.ident`
                pub static IDENT: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_ArgVal_ident";
                /// `Lean.Doc.versoTextKind`
                pub static VERSO_TEXT_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_versoTextKind";
                /// `Lean.Doc.Parser.versoLinkUrl`
                pub static VERSO_LINK_URL: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_versoLinkUrl";
                /// `Lean.Doc.Parser.displayMathMarker`
                pub static DISPLAY_MATH_MARKER: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_displayMathMarker";
                /// `_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.orderedListMarker`
                pub static ORDERED_LIST_MARKER: lean_types::lean::parser::types::Parser = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_orderedListMarker";
                /// `Lean.Doc.Parser.ArgVal.num`
                pub static NUM: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_ArgVal_num";
                /// `Lean.Doc.versoCodeLineKind`
                pub static VERSO_CODE_LINE_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_versoCodeLineKind";
                /// `Lean.Doc.Parser.argVal`
                pub static ARG_VAL: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_argVal";
                /// `Lean.Doc.Parser.headerMarker`
                pub static HEADER_MARKER: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_headerMarker";
                /// `_private.Lean.DocString.Syntax.0.Lean.Doc.Parser.bulletAtom`
                pub static BULLET_ATOM: lean_types::lean::parser::types::Parser = "l___private_Lean_DocString_Syntax_0__Lean_Doc_Parser_bulletAtom";
                /// `Lean.Doc.Parser.Arg.anon`
                pub static ANON: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_Arg_anon";
                /// `Lean.Doc.Parser.ArgVal.str`
                pub static STR: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_ArgVal_str";
                /// `Lean.Doc.Parser.codeBlockFence`
                pub static CODE_BLOCK_FENCE: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_codeBlockFence";
                /// `Lean.Doc.Parser.boldDelimiter`
                pub static BOLD_DELIMITER: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_boldDelimiter";
                /// `Lean.Doc.versoImageAltKind`
                pub static VERSO_IMAGE_ALT_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_versoImageAltKind";
                /// `Lean.Doc.Parser.Arg.flag_off`
                pub static FLAG_OFF: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_Arg_flag__off";
                /// `Lean.Doc.Parser.Arg.named`
                pub static NAMED: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_Arg_named";
                /// `Lean.Doc.Parser.versoRef`
                pub static VERSO_REF: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_versoRef";
                /// `Lean.Doc.versoRefKind`
                pub static VERSO_REF_KIND: lean_types::init::prelude::Name = "l_Lean_Doc_versoRefKind";
                /// `Lean.Doc.Parser.LinkTarget.url`
                pub static URL: lean_types::lean::parser::types::Parser = "l_Lean_Doc_Parser_LinkTarget_url";
            }
        }
        pub mod view {
            lean_obj::global! {
                /// `Lean.Doc.instInhabitedInlineView.default`
                pub static INST_INHABITED_INLINE_VIEW_DEFAULT: lean_types::lean::doc_string::view::InlineView = "l_Lean_Doc_instInhabitedInlineView_default";
                /// `Lean.Doc.instInhabitedBlockView.default`
                pub static INST_INHABITED_BLOCK_VIEW_DEFAULT: lean_types::lean::doc_string::view::BlockView = "l_Lean_Doc_instInhabitedBlockView_default";
            }
        }
    }
    pub mod elab {
        pub mod app {
            lean_obj::global! {
                /// `Lean.Elab.Term.elabWithoutExpectedTypeAttr`
                pub static ELAB_WITHOUT_EXPECTED_TYPE_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_Elab_Term_elabWithoutExpectedTypeAttr";
                /// `Lean.Elab.Term.elabAsElim`
                pub static ELAB_AS_ELIM: lean_types::lean::attributes::TagAttribute = "l_Lean_Elab_Term_elabAsElim";
            }
        }
        pub mod auto_bound {
            lean_obj::global! {
                pub static AUTO_IMPLICIT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_autoImplicit";
                pub static RELAXED_AUTO_IMPLICIT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_relaxedAutoImplicit";
            }
        }
        pub mod binders {
            lean_obj::global! {
                pub static CHECK_BINDER_ANNOTATIONS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_checkBinderAnnotations";
            }
        }
        pub mod builtin_eval_command {
            lean_obj::global! {
                pub static EVAL_DERIVE_REPR: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Command_eval_derive_repr";
                pub static EVAL_PP: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Command_eval_pp";
                pub static EVAL_TYPE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Command_eval_type";
            }
        }
        pub mod builtin_notation {
            lean_obj::global! {
                pub static DEBUG_ASSERTIONS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_debugAssertions";
            }
        }
        pub mod calc {
            lean_obj::global! {
                /// `Lean.Elab.Term.instInhabitedCalcStepView`
                pub static INST_INHABITED_CALC_STEP_VIEW: lean_types::init::prelude::Inhabited<lean_types::lean::elab::calc::CalcStepView> = "l_Lean_Elab_Term_instInhabitedCalcStepView";
            }
        }
        pub mod command {
            lean_obj::global! {
                /// `Lean.Elab.Command.lintersRef`
                pub static LINTERS_REF: lean_obj::Obj = "l_Lean_Elab_Command_lintersRef";
                /// `Lean.Elab.Command.instMonadTraceCommandElabM`
                pub static INST_MONAD_TRACE_COMMAND_ELAB_M: lean_types::lean::util::trace::MonadTrace<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadTraceCommandElabM";
                /// `Lean.Elab.Command.moduleLintersRef`
                pub static MODULE_LINTERS_REF: lean_obj::Obj = "l_Lean_Elab_Command_moduleLintersRef";
                /// `Lean.Elab.Command.instMonadLogCommandElabM`
                pub static INST_MONAD_LOG_COMMAND_ELAB_M: lean_types::lean::log::MonadLog<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadLogCommandElabM";
                /// `Lean.Elab.Command.instMonadEnvCommandElabM`
                pub static INST_MONAD_ENV_COMMAND_ELAB_M: lean_types::lean::environment::MonadEnv<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadEnvCommandElabM";
                /// `Lean.Elab.Command.commandElabAttribute`
                pub static COMMAND_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Command_commandElabAttribute";
                /// `Lean.Elab.Command.instMonadInfoTreeCommandElabM`
                pub static INST_MONAD_INFO_TREE_COMMAND_ELAB_M: lean_types::lean::elab::info_tree::types::MonadInfoTree<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadInfoTreeCommandElabM";
                /// `Lean.Elab.Command.instMonadCommandElabM`
                pub static INST_MONAD_COMMAND_ELAB_M: lean_types::init::prelude::Monad<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadCommandElabM";
                /// `Lean.Elab.Command.mkMetaContext`
                pub static MK_META_CONTEXT: lean_types::lean::meta::basic::Context = "l_Lean_Elab_Command_mkMetaContext";
                /// `Lean.Elab.Command.instMonadExceptOfExceptionCommandElabM`
                pub static INST_MONAD_EXCEPT_OF_EXCEPTION_COMMAND_ELAB_M: lean_types::init::prelude::MonadExceptOf<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadExceptOfExceptionCommandElabM";
                /// `Lean.Elab.Command.instMonadQuotationCommandElabM`
                pub static INST_MONAD_QUOTATION_COMMAND_ELAB_M: lean_types::init::prelude::MonadQuotation<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadQuotationCommandElabM";
                /// `Lean.Elab.Command.instAddErrorMessageContextCommandElabM`
                pub static INST_ADD_ERROR_MESSAGE_CONTEXT_COMMAND_ELAB_M: lean_types::lean::exception::AddErrorMessageContext<lean_obj::Obj> = "l_Lean_Elab_Command_instAddErrorMessageContextCommandElabM";
                /// `Lean.Elab.Command.instMonadOptionsCommandElabM`
                pub static INST_MONAD_OPTIONS_COMMAND_ELAB_M: lean_types::lean::data::options::MonadOptions<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadOptionsCommandElabM";
                /// `Lean.Elab.Command.statefulLintersRef`
                pub static STATEFUL_LINTERS_REF: lean_obj::Obj = "l_Lean_Elab_Command_statefulLintersRef";
                /// `Lean.Elab.Command.instMonadRefCommandElabM`
                pub static INST_MONAD_REF_COMMAND_ELAB_M: lean_types::init::prelude::MonadRef<lean_obj::Obj> = "l_Lean_Elab_Command_instMonadRefCommandElabM";
                /// `Lean.Elab.Command.instAddMessageContextCommandElabM`
                pub static INST_ADD_MESSAGE_CONTEXT_COMMAND_ELAB_M: lean_types::lean::message::AddMessageContext<lean_obj::Obj> = "l_Lean_Elab_Command_instAddMessageContextCommandElabM";
                /// `Lean.Elab.Command.instInhabitedLinterState`
                pub static INST_INHABITED_LINTER_STATE: lean_types::init::prelude::Inhabited<lean_obj::Obj> = "l_Lean_Elab_Command_instInhabitedLinterState";
                pub static SHOW_PARTIAL_SYNTAX_ERRORS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Command_showPartialSyntaxErrors";
            }
            pub mod scope {
                lean_obj::global! {
                    /// `Lean.Elab.Command.instInhabitedScope`
                    pub static INST_INHABITED_SCOPE: lean_types::init::prelude::Inhabited<lean_types::lean::elab::command::scope::Scope> = "l_Lean_Elab_Command_instInhabitedScope";
                }
            }
        }
        pub mod computed_fields {
            lean_obj::global! {
                /// `Lean.Elab.ComputedFields.computedFieldAttr`
                pub static COMPUTED_FIELD_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_Elab_ComputedFields_computedFieldAttr";
            }
        }
        pub mod decl_modifiers {
            lean_obj::global! {
                /// `Lean.Elab.instInhabitedModifiers.default`
                pub static INST_INHABITED_MODIFIERS_DEFAULT: lean_types::lean::elab::decl_modifiers::Modifiers = "l_Lean_Elab_instInhabitedModifiers_default";
                /// `Lean.Elab.instToFormatModifiers`
                pub static INST_TO_FORMAT_MODIFIERS: lean_types::init::data::format::basic::ToFormat<lean_types::lean::elab::decl_modifiers::Modifiers> = "l_Lean_Elab_instToFormatModifiers";
                pub static REDUNDANT_VISIBILITY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_linter_redundantVisibility";
                /// `Lean.Elab.instInhabitedModifiers`
                pub static INST_INHABITED_MODIFIERS: lean_types::init::prelude::Inhabited<lean_types::lean::elab::decl_modifiers::Modifiers> = "l_Lean_Elab_instInhabitedModifiers";
            }
        }
        pub mod def_view {
            lean_obj::global! {
                /// `Lean.Elab.instToSnapshotTreeBodyProcessedSnapshot`
                pub static INST_TO_SNAPSHOT_TREE_BODY_PROCESSED_SNAPSHOT: lean_types::lean::language::basic::ToSnapshotTree<lean_types::lean::elab::def_view::BodyProcessedSnapshot> = "l_Lean_Elab_instToSnapshotTreeBodyProcessedSnapshot";
                /// `Lean.Elab.instToSnapshotTreeDefsParsedSnapshot`
                pub static INST_TO_SNAPSHOT_TREE_DEFS_PARSED_SNAPSHOT: lean_types::lean::language::basic::ToSnapshotTree<lean_types::lean::elab::def_view::DefsParsedSnapshot> = "l_Lean_Elab_instToSnapshotTreeDefsParsedSnapshot";
            }
        }
        pub mod deprecated_arg {
            lean_obj::global! {
                /// `Lean.Elab.deprecatedArgExt`
                pub static DEPRECATED_ARG_EXT: lean_obj::Obj = "l_Lean_Elab_deprecatedArgExt";
                pub static LINTER_DEPRECATED_ARG: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_linter_deprecated_arg";
            }
        }
        pub mod deprecated_syntax {
            lean_obj::global! {
                pub static SYNTAX: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_deprecated_syntax";
                /// `Lean.Elab.deprecatedSyntaxExt`
                pub static DEPRECATED_SYNTAX_EXT: lean_obj::Obj = "l_Lean_Elab_deprecatedSyntaxExt";
            }
        }
        pub mod deriving {
            pub mod b_eq {
                lean_obj::global! {
                    pub static DERIVING_BEQ_LINEAR_CONSTRUCTION_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l___private_Lean_Elab_Deriving_BEq_0__Lean_Elab_Deriving_BEq_deriving_beq_linear__construction__threshold";
                }
            }
            pub mod dec_eq {
                lean_obj::global! {
                    pub static DERIVING_DEC_EQ_LINEAR_CONSTRUCTION_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l___private_Lean_Elab_Deriving_DecEq_0__Lean_Elab_Deriving_DecEq_deriving_decEq_linear__construction__threshold";
                }
            }
            pub mod ord {
                lean_obj::global! {
                    pub static DERIVING_ORD_LINEAR_CONSTRUCTION_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l___private_Lean_Elab_Deriving_Ord_0__deriving_ord_linear__construction__threshold";
                }
            }
        }
        pub mod doc_string {
            lean_obj::global! {
                /// `Lean.Doc.builtinDocCodeBlocks`
                pub static BUILTIN_DOC_CODE_BLOCKS: lean_obj::Obj = "l_Lean_Doc_builtinDocCodeBlocks";
                /// `Lean.Doc.builtinDocRoles`
                pub static BUILTIN_DOC_ROLES: lean_obj::Obj = "l_Lean_Doc_builtinDocRoles";
                /// `Lean.Doc.docCodeBlockExt`
                pub static DOC_CODE_BLOCK_EXT: lean_obj::Obj = "l_Lean_Doc_docCodeBlockExt";
                /// `Lean.Doc.codeSuggestionExt`
                pub static CODE_SUGGESTION_EXT: lean_obj::Obj = "l_Lean_Doc_codeSuggestionExt";
                /// `Lean.Doc.docDirectiveExt`
                pub static DOC_DIRECTIVE_EXT: lean_obj::Obj = "l_Lean_Doc_docDirectiveExt";
                pub static SUGGESTIONS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Elab_DocString_0__Lean_Doc_doc_verso_suggestions";
                /// `Lean.Doc.builtinCodeSuggestions`
                pub static BUILTIN_CODE_SUGGESTIONS: lean_obj::Obj = "l_Lean_Doc_builtinCodeSuggestions";
                /// `Lean.Doc.docCommandExt`
                pub static DOC_COMMAND_EXT: lean_obj::Obj = "l_Lean_Doc_docCommandExt";
                /// `Lean.Doc.docRoleExt`
                pub static DOC_ROLE_EXT: lean_obj::Obj = "l_Lean_Doc_docRoleExt";
                /// `Lean.Doc.builtinDocDirectives`
                pub static BUILTIN_DOC_DIRECTIVES: lean_obj::Obj = "l_Lean_Doc_builtinDocDirectives";
                /// `_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabImage`
                pub static INST_TYPE_NAME_ELAB_IMAGE: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::ElabImage> = "l___private_Lean_Elab_DocString_0__Lean_Doc_instTypeNameElabImage";
                /// `_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabLink`
                pub static INST_TYPE_NAME_ELAB_LINK: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::ElabLink> = "l___private_Lean_Elab_DocString_0__Lean_Doc_instTypeNameElabLink";
                /// `_private.Lean.Elab.DocString.0.Lean.Doc.instTypeNameElabFootnote`
                pub static INST_TYPE_NAME_ELAB_FOOTNOTE: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::ElabFootnote> = "l___private_Lean_Elab_DocString_0__Lean_Doc_instTypeNameElabFootnote";
                /// `Lean.Doc.codeBlockSuggestionExt`
                pub static CODE_BLOCK_SUGGESTION_EXT: lean_obj::Obj = "l_Lean_Doc_codeBlockSuggestionExt";
                /// `Lean.Doc.builtinDocCommands`
                pub static BUILTIN_DOC_COMMANDS: lean_obj::Obj = "l_Lean_Doc_builtinDocCommands";
                /// `Lean.Doc.builtinCodeBlockSuggestions`
                pub static BUILTIN_CODE_BLOCK_SUGGESTIONS: lean_obj::Obj = "l_Lean_Doc_builtinCodeBlockSuggestions";
            }
            pub mod builtin {
                lean_obj::global! {
                    /// `Lean.Doc.Data.instTypeNameConvTactic`
                    pub static INST_TYPE_NAME_CONV_TACTIC: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::ConvTactic> = "l_Lean_Doc_Data_instTypeNameConvTactic";
                    /// `Lean.Doc.Data.instTypeNameSyntax`
                    pub static INST_TYPE_NAME_SYNTAX: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::Syntax> = "l_Lean_Doc_Data_instTypeNameSyntax";
                    /// `Lean.Doc.Data.instTypeNameConst`
                    pub static INST_TYPE_NAME_CONST: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::Const> = "l_Lean_Doc_Data_instTypeNameConst";
                    /// `Lean.Doc.Data.instTypeNameSyntaxCat`
                    pub static INST_TYPE_NAME_SYNTAX_CAT: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::SyntaxCat> = "l_Lean_Doc_Data_instTypeNameSyntaxCat";
                    /// `Lean.Doc.Data.instTypeNameOption`
                    pub static INST_TYPE_NAME_OPTION: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::Option> = "l_Lean_Doc_Data_instTypeNameOption";
                    /// `Lean.Doc.Data.instTypeNameLeanTerm`
                    pub static INST_TYPE_NAME_LEAN_TERM: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::LeanTerm> = "l_Lean_Doc_Data_instTypeNameLeanTerm";
                    /// `Lean.Doc.Data.instTypeNameAttribute`
                    pub static INST_TYPE_NAME_ATTRIBUTE: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::Attribute> = "l_Lean_Doc_Data_instTypeNameAttribute";
                    /// `Lean.Doc.Data.instTypeNameModuleName`
                    pub static INST_TYPE_NAME_MODULE_NAME: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::ModuleName> = "l_Lean_Doc_Data_instTypeNameModuleName";
                    /// `Lean.Doc.Data.instTypeNameAttributes`
                    pub static INST_TYPE_NAME_ATTRIBUTES: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::Attributes> = "l_Lean_Doc_Data_instTypeNameAttributes";
                    /// `Lean.Doc.Data.instTypeNameTactic`
                    pub static INST_TYPE_NAME_TACTIC: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::Tactic> = "l_Lean_Doc_Data_instTypeNameTactic";
                    /// `_private.Lean.Elab.DocString.Builtin.0.Lean.Doc.leanOutputExt`
                    pub static LEAN_OUTPUT_EXT: lean_types::lean::environment::EnvExtension<lean_obj::Obj> = "l___private_Lean_Elab_DocString_Builtin_0__Lean_Doc_leanOutputExt";
                    /// `Lean.Doc.Data.instTypeNameSetOption`
                    pub static INST_TYPE_NAME_SET_OPTION: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::SetOption> = "l_Lean_Doc_Data_instTypeNameSetOption";
                    /// `Lean.Doc.Data.instTypeNameLocal`
                    pub static INST_TYPE_NAME_LOCAL: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::Local> = "l_Lean_Doc_Data_instTypeNameLocal";
                    /// `Lean.Doc.Data.instTypeNameLeanBlock`
                    pub static INST_TYPE_NAME_LEAN_BLOCK: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::LeanBlock> = "l_Lean_Doc_Data_instTypeNameLeanBlock";
                }
                pub mod keywords {
                    lean_obj::global! {
                        /// `Lean.Doc.Data.instTypeNameAtom`
                        pub static INST_TYPE_NAME_ATOM: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::keywords::Atom> = "l_Lean_Doc_Data_instTypeNameAtom";
                    }
                }
                pub mod postponed {
                    lean_obj::global! {
                        /// `Lean.Doc.DeferredCheck.builtinHandlers`
                        pub static BUILTIN_HANDLERS: lean_obj::Obj = "l_Lean_Doc_DeferredCheck_builtinHandlers";
                        pub static DEFERRED: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_linter_doc_deferred";
                        /// `Lean.Doc.instTypeNamePostponedKind`
                        pub static INST_TYPE_NAME_POSTPONED_KIND: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::postponed::PostponedKind> = "l_Lean_Doc_instTypeNamePostponedKind";
                        /// `Lean.Doc.DeferredCheck.handlerExt`
                        pub static HANDLER_EXT: lean_obj::Obj = "l_Lean_Doc_DeferredCheck_handlerExt";
                        /// `Lean.Doc.instTypeNamePostponedName`
                        pub static INST_TYPE_NAME_POSTPONED_NAME: lean_types::init::dynamic::TypeName<lean_types::lean::elab::doc_string::builtin::postponed::PostponedName> = "l_Lean_Doc_instTypeNamePostponedName";
                    }
                }
                pub mod scopes {
                    lean_obj::global! {
                        /// `Lean.Doc.instFromDocArgDocScope`
                        pub static INST_FROM_DOC_ARG_DOC_SCOPE: lean_types::lean::elab::doc_string::FromDocArg<lean_types::lean::elab::doc_string::builtin::scopes::DocScope> = "l_Lean_Doc_instFromDocArgDocScope";
                        /// `_private.Lean.Elab.DocString.Builtin.Scopes.0.Lean.Doc.importsM`
                        pub static IMPORTS_M: lean_types::lean::parser::types::Parser = "l___private_Lean_Elab_DocString_Builtin_Scopes_0__Lean_Doc_importsM";
                    }
                }
            }
        }
        pub mod exception {
            lean_obj::global! {
                /// `Lean.Elab.abortCommandExceptionId`
                pub static ABORT_COMMAND_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Elab_abortCommandExceptionId";
                /// `Lean.Elab.abortTermExceptionId`
                pub static ABORT_TERM_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Elab_abortTermExceptionId";
                /// `Lean.Elab.postponeExceptionId`
                pub static POSTPONE_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Elab_postponeExceptionId";
                /// `Lean.Elab.autoBoundImplicitExceptionId`
                pub static AUTO_BOUND_IMPLICIT_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Elab_autoBoundImplicitExceptionId";
                /// `Lean.Elab.unsupportedSyntaxExceptionId`
                pub static UNSUPPORTED_SYNTAX_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Elab_unsupportedSyntaxExceptionId";
                /// `Lean.Elab.abortTacticExceptionId`
                pub static ABORT_TACTIC_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Elab_abortTacticExceptionId";
            }
        }
        pub mod guard_msgs {
            lean_obj::global! {
                pub static GUARD_MSGS_DIFF: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_guard__msgs_diff";
            }
        }
        pub mod info_tree {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Elab.instTypeNameLinterInfoGroup`
                    pub static INST_TYPE_NAME_LINTER_INFO_GROUP: lean_types::init::dynamic::TypeName<lean_types::lean::elab::info_tree::basic::LinterInfoGroup> = "l_Lean_Elab_instTypeNameLinterInfoGroup";
                }
            }
            pub mod inlay_hints {
                lean_obj::global! {
                    /// `Lean.Elab.instTypeNameInlayHint`
                    pub static INST_TYPE_NAME_INLAY_HINT: lean_types::init::dynamic::TypeName<lean_types::lean::elab::info_tree::inlay_hints::InlayHint> = "l_Lean_Elab_instTypeNameInlayHint";
                }
            }
            pub mod types {
                lean_obj::global! {
                    /// `Lean.Elab.instInhabitedInfoTree.default`
                    pub static INST_INHABITED_INFO_TREE_DEFAULT: lean_types::lean::elab::info_tree::types::InfoTree = "l_Lean_Elab_instInhabitedInfoTree_default";
                    /// `Lean.Elab.instInhabitedInfoTree`
                    pub static INST_INHABITED_INFO_TREE: lean_types::init::prelude::Inhabited<lean_types::lean::elab::info_tree::types::InfoTree> = "l_Lean_Elab_instInhabitedInfoTree";
                    /// `Lean.Elab.instInhabitedInfoState.default`
                    pub static INST_INHABITED_INFO_STATE_DEFAULT: lean_types::lean::elab::info_tree::types::InfoState = "l_Lean_Elab_instInhabitedInfoState_default";
                }
            }
        }
        pub mod level {
            lean_obj::global! {
                pub static MAX_UNIVERSE_OFFSET: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Elab_Level_maxUniverseOffset";
            }
        }
        pub mod mutual_def {
            lean_obj::global! {
                pub static UNUSED_SECTION_VARS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_linter_unusedSectionVars";
                pub static REDUNDANT_EXPOSE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_warn_redundantExpose";
                pub static OLD_SECTION_VARS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_deprecated_oldSectionVars";
                /// `Lean.Elab.instInhabitedDefViewElabHeader.default`
                pub static DEFAULT: lean_types::lean::elab::mutual_def::DefViewElabHeader = "l_Lean_Elab_instInhabitedDefViewElabHeader_default";
                pub static CLASS_DEF_REDUCIBILITY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_warn_classDefReducibility";
                /// `Lean.Elab.Term.instTypeNameAsyncBodyInfo`
                pub static INST_TYPE_NAME_ASYNC_BODY_INFO: lean_types::init::dynamic::TypeName<lean_types::lean::elab::mutual_def::AsyncBodyInfo> = "l_Lean_Elab_Term_instTypeNameAsyncBodyInfo";
                /// `Lean.Elab.instInhabitedDefViewElabHeader`
                pub static INST_INHABITED_DEF_VIEW_ELAB_HEADER: lean_types::init::prelude::Inhabited<lean_types::lean::elab::mutual_def::DefViewElabHeader> = "l_Lean_Elab_instInhabitedDefViewElabHeader";
                pub static EXPOSE_ON_PRIVATE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_warn_exposeOnPrivate";
                pub static PROOF_AS_SORRY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_debug_proofAsSorry";
            }
        }
        pub mod mutual_inductive {
            lean_obj::global! {
                /// `Lean.Elab.Command.instInhabitedInductiveElabStep2.default`
                pub static INST_INHABITED_INDUCTIVE_ELAB_STEP2_DEFAULT: lean_types::lean::elab::mutual_inductive::InductiveElabStep2 = "l_Lean_Elab_Command_instInhabitedInductiveElabStep2_default";
                /// `Lean.Elab.Command.instInhabitedInductiveView.default`
                pub static INST_INHABITED_INDUCTIVE_VIEW_DEFAULT: lean_types::lean::elab::mutual_inductive::InductiveView = "l_Lean_Elab_Command_instInhabitedInductiveView_default";
                /// `Lean.Elab.Command.inductiveElabAttr`
                pub static INDUCTIVE_ELAB_ATTR: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_types::lean::elab::mutual_inductive::InductiveElabDescr> = "l_Lean_Elab_Command_inductiveElabAttr";
                /// `Lean.Elab.Command.instInhabitedCtorView.default`
                pub static INST_INHABITED_CTOR_VIEW_DEFAULT: lean_types::lean::elab::mutual_inductive::CtorView = "l_Lean_Elab_Command_instInhabitedCtorView_default";
                /// `Lean.Elab.Command.instInhabitedPreElabHeaderResult.default`
                pub static INST_INHABITED_PRE_ELAB_HEADER_RESULT_DEFAULT: lean_types::lean::elab::mutual_inductive::PreElabHeaderResult = "l_Lean_Elab_Command_instInhabitedPreElabHeaderResult_default";
                /// `Lean.Elab.Command.instInhabitedInductiveElabStep1.default`
                pub static INST_INHABITED_INDUCTIVE_ELAB_STEP1_DEFAULT: lean_types::lean::elab::mutual_inductive::InductiveElabStep1 = "l_Lean_Elab_Command_instInhabitedInductiveElabStep1_default";
                /// `Lean.Elab.Command.instInhabitedElabHeaderResult.default`
                pub static INST_INHABITED_ELAB_HEADER_RESULT_DEFAULT: lean_types::lean::elab::mutual_inductive::ElabHeaderResult = "l_Lean_Elab_Command_instInhabitedElabHeaderResult_default";
                /// `Lean.Elab.Command.instInhabitedInductiveView`
                pub static INST_INHABITED_INDUCTIVE_VIEW: lean_types::init::prelude::Inhabited<lean_types::lean::elab::mutual_inductive::InductiveView> = "l_Lean_Elab_Command_instInhabitedInductiveView";
                pub static AUTO_PROMOTE_INDICES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Command_inductive_autoPromoteIndices";
                pub static INDUCTIVE_CHECK_RESULTING_UNIVERSE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Command_bootstrap_inductiveCheckResultingUniverse";
            }
        }
        pub mod pre_definition {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Elab.instInhabitedPreDefinition`
                    pub static INST_INHABITED_PRE_DEFINITION: lean_types::init::prelude::Inhabited<lean_types::lean::elab::pre_definition::basic::PreDefinition> = "l_Lean_Elab_instInhabitedPreDefinition";
                    /// `Lean.Elab.instInhabitedPreDefinition.default`
                    pub static DEFAULT: lean_types::lean::elab::pre_definition::basic::PreDefinition = "l_Lean_Elab_instInhabitedPreDefinition_default";
                    pub static PROOF_SIZE: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Elab_diagnostics_threshold_proofSize";
                    pub static LET_TO_HAVE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_cleanup_letToHave";
                }
            }
            pub mod partial_fixpoint {
                pub mod eqns {
                    lean_obj::global! {
                        /// `Lean.Elab.PartialFixpoint.eqnInfoExt`
                        pub static EQN_INFO_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo> = "l_Lean_Elab_PartialFixpoint_eqnInfoExt";
                        /// `Lean.Elab.PartialFixpoint.instInhabitedEqnInfo`
                        pub static INST_INHABITED_EQN_INFO: lean_types::init::prelude::Inhabited<lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo> = "l_Lean_Elab_PartialFixpoint_instInhabitedEqnInfo";
                    }
                }
            }
            pub mod structural {
                pub mod eqns {
                    lean_obj::global! {
                        /// `Lean.Elab.Structural.instInhabitedEqnInfo`
                        pub static INST_INHABITED_EQN_INFO: lean_types::init::prelude::Inhabited<lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo> = "l_Lean_Elab_Structural_instInhabitedEqnInfo";
                        /// `Lean.Elab.Structural.eqnInfoExt`
                        pub static EQN_INFO_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo> = "l_Lean_Elab_Structural_eqnInfoExt";
                    }
                }
                pub mod rec_arg_info {
                    lean_obj::global! {
                        /// `Lean.Elab.Structural.instInhabitedRecArgInfo`
                        pub static INST_INHABITED_REC_ARG_INFO: lean_types::init::prelude::Inhabited<lean_types::lean::elab::pre_definition::structural::rec_arg_info::RecArgInfo> = "l_Lean_Elab_Structural_instInhabitedRecArgInfo";
                    }
                }
            }
            pub mod termination_measure {
                lean_obj::global! {
                    /// `Lean.Elab.instInhabitedTerminationMeasure`
                    pub static INST_INHABITED_TERMINATION_MEASURE: lean_types::init::prelude::Inhabited<lean_types::lean::elab::pre_definition::termination_measure::TerminationMeasure> = "l_Lean_Elab_instInhabitedTerminationMeasure";
                }
            }
            pub mod wf {
                pub mod basic {
                    lean_obj::global! {
                        pub static DEBUG_RAW_DECREASING_BY_GOAL: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_WF_debug_rawDecreasingByGoal";
                    }
                }
                pub mod eqns {
                    lean_obj::global! {
                        /// `Lean.Elab.WF.instInhabitedEqnInfo`
                        pub static INST_INHABITED_EQN_INFO: lean_types::init::prelude::Inhabited<lean_types::lean::elab::pre_definition::wf::eqns::EqnInfo> = "l_Lean_Elab_WF_instInhabitedEqnInfo";
                        /// `Lean.Elab.WF.eqnInfoExt`
                        pub static EQN_INFO_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::elab::pre_definition::wf::eqns::EqnInfo> = "l_Lean_Elab_WF_eqnInfoExt";
                    }
                }
                pub mod fix {
                    lean_obj::global! {
                        pub static DEBUG_DEFINITION_WF_REPLACE_REC_APPS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_WF_debug_definition_wf_replaceRecApps";
                    }
                }
                pub mod guess_lex {
                    lean_obj::global! {
                        /// `Lean.Elab.WF.GuessLex.instInhabitedBasicMeasure`
                        pub static INST_INHABITED_BASIC_MEASURE: lean_types::init::prelude::Inhabited<lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure> = "l_Lean_Elab_WF_GuessLex_instInhabitedBasicMeasure";
                        /// `Lean.Elab.WF.GuessLex.instInhabitedBasicMeasure.default`
                        pub static DEFAULT: lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure = "l_Lean_Elab_WF_GuessLex_instInhabitedBasicMeasure_default";
                        pub static SHOW_INFERRED_TERMINATION_BY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_WF_GuessLex_showInferredTerminationBy";
                    }
                }
                pub mod preprocess {
                    lean_obj::global! {
                        /// `Lean.Elab.WF.wfPreprocessSimpExtension`
                        pub static WF_PREPROCESS_SIMP_EXTENSION: lean_obj::Obj = "l_Lean_Elab_WF_wfPreprocessSimpExtension";
                        pub static WF_PREPROCESS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_wf_preprocess";
                    }
                }
            }
        }
        pub mod quotation {
            pub mod precheck {
                lean_obj::global! {
                    /// `Lean.Elab.Term.Quotation.precheckAttribute`
                    pub static PRECHECK_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Term_Quotation_precheckAttribute";
                    pub static QUOT_PRECHECK: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_Quotation_quotPrecheck";
                    pub static QUOT_PRECHECK_ALLOW_SECTION_VARS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_Quotation_quotPrecheck_allowSectionVars";
                }
            }
            pub mod util {
                lean_obj::global! {
                    pub static HYGIENE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_Quotation_hygiene";
                }
            }
        }
        pub mod r#do {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Elab.Do.instToMessageDataMutVar`
                    pub static INST_TO_MESSAGE_DATA_MUT_VAR: lean_types::lean::message::ToMessageData<lean_types::lean::elab::r#do::basic::MutVar> = "l_Lean_Elab_Do_instToMessageDataMutVar";
                    /// `Lean.Elab.Do.doElemElabAttribute`
                    pub static DO_ELEM_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Do_doElemElabAttribute";
                    /// `Lean.Elab.Do.instInhabitedMutVar.default`
                    pub static INST_INHABITED_MUT_VAR_DEFAULT: lean_types::lean::elab::r#do::basic::MutVar = "l_Lean_Elab_Do_instInhabitedMutVar_default";
                    /// `Lean.Elab.Do.DoOps.default`
                    pub static DO_OPS_DEFAULT: lean_types::lean::elab::r#do::basic::DoOps = "l_Lean_Elab_Do_DoOps_default";
                    pub static INTRINSIC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Do_experimental_intrinsic";
                }
            }
            pub mod infer_control_info {
                lean_obj::global! {
                    /// `Lean.Elab.Do.controlInfoElemAttribute`
                    pub static CONTROL_INFO_ELEM_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Do_controlInfoElemAttribute";
                    /// `Lean.Elab.Do.instInhabitedControlInfo`
                    pub static INST_INHABITED_CONTROL_INFO: lean_types::init::prelude::Inhabited<lean_types::lean::elab::r#do::infer_control_info::ControlInfo> = "l_Lean_Elab_Do_instInhabitedControlInfo";
                }
            }
            pub mod switch {
                lean_obj::global! {
                    pub static LEGACY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_backward_do_legacy";
                }
            }
        }
        pub mod r#match {
            lean_obj::global! {
                pub static IGNORE_UNUSED_ALTS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_match_ignoreUnusedAlts";
                /// `Lean.Elab.Term.instInhabitedDiscr`
                pub static INST_INHABITED_DISCR: lean_types::init::prelude::Inhabited<lean_types::lean::elab::r#match::Discr> = "l_Lean_Elab_Term_instInhabitedDiscr";
            }
        }
        pub mod set_option {
            lean_obj::global! {
                pub static LINTER_DEPRECATED_OPTIONS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_linter_deprecated_options";
            }
        }
        pub mod struct_inst {
            lean_obj::global! {
                /// `_private.Lean.Elab.StructInst.0.Lean.Elab.Term.StructInst.instToMessageDataExpandedField`
                pub static INST_TO_MESSAGE_DATA_EXPANDED_FIELD: lean_types::lean::message::ToMessageData<lean_types::lean::elab::struct_inst::ExpandedField> = "l___private_Lean_Elab_StructInst_0__Lean_Elab_Term_StructInst_instToMessageDataExpandedField";
            }
        }
        pub mod structure {
            lean_obj::global! {
                /// `Lean.Elab.Command.Structure.instInhabitedStructFieldInfo.default`
                pub static INST_INHABITED_STRUCT_FIELD_INFO_DEFAULT: lean_types::lean::elab::structure::StructFieldInfo = "l_Lean_Elab_Command_Structure_instInhabitedStructFieldInfo_default";
                pub static STRUCTURE_DIAMOND_WARNING: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Command_structureDiamondWarning";
                /// `Lean.Elab.Command.Structure.instReprStructFieldDefault`
                pub static INST_REPR_STRUCT_FIELD_DEFAULT: lean_types::init::data::repr::Repr<lean_types::lean::elab::structure::StructFieldDefault> = "l_Lean_Elab_Command_Structure_instReprStructFieldDefault";
                pub static STRICT_RESOLUTION_ORDER: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Command_structure_strictResolutionOrder";
            }
        }
        pub mod synthetic_m_vars {
            lean_obj::global! {
                pub static PROOFS_IN_PUBLIC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_backward_proofsInPublic";
            }
        }
        pub mod tactic {
            pub mod auto_try {
                lean_obj::global! {
                    pub static AUTO_TRY_ON_EMPTY_PROOF: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onEmptyProof";
                    pub static AUTO_TRY_ON_SORRY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onSorry";
                    pub static AUTO_TRY_ON_UNSOLVED_GOAL: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_autoTry_onUnsolvedGoal";
                    pub static DEBUG_AUTO_TRY_SHOW_EDITS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_debug_autoTry_showEdits";
                    pub static TACTIC_TRY_ON_EMPTY_BY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Elab_Tactic_AutoTry_0__Lean_Elab_Tactic_AutoTry_tactic_tryOnEmptyBy";
                }
            }
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Elab.Tactic.tacticElabAttribute`
                    pub static TACTIC_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Tactic_tacticElabAttribute";
                    /// `Lean.Elab.Tactic.noFallbackAttr`
                    pub static NO_FALLBACK_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_Elab_Tactic_noFallbackAttr";
                }
            }
            pub mod grind {
                pub mod annotated {
                    lean_obj::global! {
                        /// `_private.Lean.Elab.Tactic.Grind.Annotated.0.Lean.Elab.Tactic.Grind.grindAnnotatedExt`
                        pub static GRIND_ANNOTATED_EXT: lean_obj::Obj = "l___private_Lean_Elab_Tactic_Grind_Annotated_0__Lean_Elab_Tactic_Grind_grindAnnotatedExt";
                    }
                }
                pub mod basic {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.Grind.grindTacElabAttribute`
                        pub static GRIND_TAC_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Tactic_Grind_grindTacElabAttribute";
                    }
                }
                pub mod d_simproc_dsl {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.Grind.symDSimprocElabAttribute`
                        pub static SYM_D_SIMPROC_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Tactic_Grind_symDSimprocElabAttribute";
                    }
                }
                pub mod lint {
                    lean_obj::global! {
                        /// `_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.skipSuffixExt`
                        pub static SKIP_SUFFIX_EXT: lean_obj::Obj = "l___private_Lean_Elab_Tactic_Grind_Lint_0__Lean_Elab_Tactic_Grind_skipSuffixExt";
                        /// `_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.skipExt`
                        pub static SKIP_EXT: lean_obj::Obj = "l___private_Lean_Elab_Tactic_Grind_Lint_0__Lean_Elab_Tactic_Grind_skipExt";
                        /// `_private.Lean.Elab.Tactic.Grind.Lint.0.Lean.Elab.Tactic.Grind.muteExt`
                        pub static MUTE_EXT: lean_obj::Obj = "l___private_Lean_Elab_Tactic_Grind_Lint_0__Lean_Elab_Tactic_Grind_muteExt";
                    }
                }
                pub mod simproc_dsl {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.Grind.symSimprocElabAttribute`
                        pub static SYM_SIMPROC_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Tactic_Grind_symSimprocElabAttribute";
                        /// `Lean.Elab.Tactic.Grind.symDischargerElabAttribute`
                        pub static SYM_DISCHARGER_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Tactic_Grind_symDischargerElabAttribute";
                    }
                }
            }
            pub mod induction {
                lean_obj::global! {
                    pub static TACTIC_CUSTOM_ELIMINATORS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_tactic_customEliminators";
                    pub static TACTIC_FUN_INDUCTION_UNFOLDING: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Elab_Tactic_Induction_0__Lean_Elab_Tactic_tactic_fun__induction_unfolding";
                }
            }
            pub mod monotonicity {
                lean_obj::global! {
                    /// `Lean.Meta.Monotonicity.monotoneExt`
                    pub static MONOTONE_EXT: lean_obj::Obj = "l_Lean_Meta_Monotonicity_monotoneExt";
                }
            }
            pub mod omega {
                pub mod core {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.Omega.Problem.instInhabitedFourierMotzkinData`
                        pub static INST_INHABITED_FOURIER_MOTZKIN_DATA: lean_types::init::prelude::Inhabited<lean_types::lean::elab::tactic::omega::core::FourierMotzkinData> = "l_Lean_Elab_Tactic_Omega_Problem_instInhabitedFourierMotzkinData";
                    }
                }
            }
            pub mod r#do {
                pub mod attr {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.Do.SpecAttr.instInhabitedSpecTheorems`
                        pub static SPEC_ATTR_INST_INHABITED_SPEC_THEOREMS: lean_types::init::prelude::Inhabited<lean_types::lean::elab::tactic::r#do::attr::DoSpecAttrSpecTheorems> = "l_Lean_Elab_Tactic_Do_SpecAttr_instInhabitedSpecTheorems";
                        /// `Lean.Elab.Tactic.Do.SpecAttr.mvcgenSimpExt`
                        pub static MVCGEN_SIMP_EXT: lean_obj::Obj = "l_Lean_Elab_Tactic_Do_SpecAttr_mvcgenSimpExt";
                        /// `Lean.Elab.Tactic.VCGen.SpecAttr.instInhabitedSpecTheorems`
                        pub static SPEC_ATTR_INST_INHABITED_SPEC_THEOREMS_: lean_types::init::prelude::Inhabited<lean_types::lean::elab::tactic::r#do::attr::VCGenSpecAttrSpecTheorems> = "l_Lean_Elab_Tactic_VCGen_SpecAttr_instInhabitedSpecTheorems";
                        /// `Lean.Elab.Tactic.Do.SpecAttr.specAttr`
                        pub static SPEC_ATTR_SPEC_ATTR: lean_obj::Obj = "l_Lean_Elab_Tactic_Do_SpecAttr_specAttr";
                        /// `Lean.Elab.Tactic.Do.SpecAttr.specInvariantAttr`
                        pub static SPEC_INVARIANT_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_Elab_Tactic_Do_SpecAttr_specInvariantAttr";
                        /// `Lean.Elab.Tactic.VCGen.SpecAttr.specAttr`
                        pub static SPEC_ATTR_SPEC_ATTR_: lean_obj::Obj = "l_Lean_Elab_Tactic_VCGen_SpecAttr_specAttr";
                    }
                }
            }
            pub mod r#try {
                lean_obj::global! {
                    /// `Lean.Elab.Tactic.Try.trySuggestionExtension`
                    pub static TRY_SUGGESTION_EXTENSION: lean_obj::Obj = "l_Lean_Elab_Tactic_Try_trySuggestionExtension";
                    /// `Lean.Elab.Tactic.Try.tryTacticElabAttribute`
                    pub static TRY_TACTIC_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Tactic_Try_tryTacticElabAttribute";
                    pub static DEBUG_TACTIC_TRY_ONLY_USER_SUGGESTIONS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Tactic_debug_tactic_try_onlyUserSuggestions";
                }
            }
            pub mod r_cases {
                lean_obj::global! {
                    pub static UNUSED_R_CASES_PATTERN: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Tactic_RCases_linter_unusedRCasesPattern";
                }
            }
            pub mod rwa {
                lean_obj::global! {
                    pub static UNNECESSARY_RWA: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Tactic_linter_unnecessaryRwa";
                }
            }
            pub mod simp {
                lean_obj::global! {
                    pub static UNUSED_SIMP_ARGS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Tactic_linter_unusedSimpArgs";
                    pub static TACTIC_SIMP_TRACE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Tactic_tactic_simp_trace";
                }
            }
            pub mod simpa {
                lean_obj::global! {
                    pub static UNNECESSARY_SIMPA: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_linter_unnecessarySimpa";
                }
            }
            pub mod vc_gen {
                pub mod frame_proc {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.VCGen.instInhabitedFrameProcs`
                        pub static INST_INHABITED_FRAME_PROCS: lean_types::init::prelude::Inhabited<lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcs> = "l_Lean_Elab_Tactic_VCGen_instInhabitedFrameProcs";
                    }
                }
                pub mod frame_proc_attr {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.VCGen.frameProcExt`
                        pub static FRAME_PROC_EXT: lean_types::lean::scoped_env_extension::ScopedEnvExtension<lean_types::init::prelude::Name, lean_types::Prod<lean_types::init::prelude::Name, lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProc>, lean_types::lean::elab::tactic::vc_gen::frame_proc::FrameProcs> = "l_Lean_Elab_Tactic_VCGen_frameProcExt";
                    }
                }
                pub mod r_intro_attr {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.VCGen.rintroExt`
                        pub static RINTRO_EXT: lean_obj::Obj = "l_Lean_Elab_Tactic_VCGen_rintroExt";
                        /// `Lean.Elab.Tactic.VCGen.builtinRIntroEntries`
                        pub static BUILTIN_RINTRO_ENTRIES: lean_obj::Obj = "l_Lean_Elab_Tactic_VCGen_builtinRIntroEntries";
                    }
                }
                pub mod simp_attr {
                    lean_obj::global! {
                        /// `Lean.Elab.Tactic.VCGen.vcgenSimpExt`
                        pub static VCGEN_SIMP_EXT: lean_obj::Obj = "l_Lean_Elab_Tactic_VCGen_vcgenSimpExt";
                    }
                }
                pub mod frontend {
                    lean_obj::global! {
                        pub static EXPERIMENTAL_VCGEN: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Elab_Tactic_VCGen_Frontend_0__experimental_vcgen";
                    }
                }
            }
        }
        pub mod term {
            lean_obj::global! {
                /// `Lean.Elab.builtinIncrementalElabs`
                pub static BUILTIN_INCREMENTAL_ELABS: lean_obj::Obj = "l_Lean_Elab_builtinIncrementalElabs";
                /// `Lean.Elab.incrementalAttr`
                pub static INCREMENTAL_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_Elab_incrementalAttr";
            }
            pub mod term_elab_m {
                lean_obj::global! {
                    /// `Lean.Elab.Term.instAddErrorMessageContextTermElabM`
                    pub static INST_ADD_ERROR_MESSAGE_CONTEXT_TERM_ELAB_M: lean_types::lean::exception::AddErrorMessageContext<lean_obj::Obj> = "l_Lean_Elab_Term_instAddErrorMessageContextTermElabM";
                    /// `Lean.Elab.Term.instMonadTermElabM`
                    pub static INST_MONAD_TERM_ELAB_M: lean_types::init::prelude::Monad<lean_obj::Obj> = "l_Lean_Elab_Term_instMonadTermElabM";
                    /// `Lean.Elab.Tactic.instInhabitedTacticParsedSnapshot.default`
                    pub static INST_INHABITED_TACTIC_PARSED_SNAPSHOT_DEFAULT: lean_types::lean::elab::term::term_elab_m::TacticParsedSnapshot = "l_Lean_Elab_Tactic_instInhabitedTacticParsedSnapshot_default";
                    /// `Lean.Elab.Term.useTraceSynthMsg`
                    pub static USE_TRACE_SYNTH_MSG: lean_types::lean::message::MessageData = "l_Lean_Elab_Term_useTraceSynthMsg";
                    /// `Lean.Elab.Term.instInhabitedState.default`
                    pub static INST_INHABITED_STATE_DEFAULT: lean_types::lean::elab::term::term_elab_m::TermState = "l_Lean_Elab_Term_instInhabitedState_default";
                    /// `Lean.Elab.Term.termElabAttribute`
                    pub static TERM_ELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_Term_termElabAttribute";
                    /// `Lean.Elab.Tactic.instInhabitedTacticFinishedSnapshot`
                    pub static INST_INHABITED_TACTIC_FINISHED_SNAPSHOT: lean_types::init::prelude::Inhabited<lean_types::lean::elab::term::term_elab_m::TacticFinishedSnapshot> = "l_Lean_Elab_Tactic_instInhabitedTacticFinishedSnapshot";
                    /// `Lean.Elab.Term.derivableRef`
                    pub static DERIVABLE_REF: lean_obj::Obj = "l_Lean_Elab_Term_derivableRef";
                    pub static DEBUG_BY_AS_SORRY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_Term_debug_byAsSorry";
                }
            }
        }
        pub mod util {
            lean_obj::global! {
                /// `Lean.Elab.macroAttribute`
                pub static MACRO_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_Elab_macroAttribute";
                pub static MACRO_STACK: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Elab_pp_macroStack";
            }
        }
    }
    pub mod environment {
        lean_obj::global! {
            /// `Lean.instInhabitedModuleData`
            pub static INST_INHABITED_MODULE_DATA: lean_types::init::prelude::Inhabited<lean_types::lean::environment::ModuleData> = "l_Lean_instInhabitedModuleData";
            /// `_private.Lean.Environment.0.Lean.instInhabitedAsyncConsts`
            pub static INST_INHABITED_ASYNC_CONSTS: lean_types::init::prelude::Inhabited<lean_types::lean::environment::AsyncConsts> = "l___private_Lean_Environment_0__Lean_instInhabitedAsyncConsts";
            /// `Lean.instInhabitedEnvExtensionState`
            pub static INST_INHABITED_ENV_EXTENSION_STATE: lean_types::init::prelude::Inhabited<lean_obj::Obj> = "l_Lean_instInhabitedEnvExtensionState";
            /// `Lean.instInhabitedModuleData.default`
            pub static INST_INHABITED_MODULE_DATA_DEFAULT: lean_types::lean::environment::ModuleData = "l_Lean_instInhabitedModuleData_default";
            /// `Lean.instInhabitedEffectiveImport.default`
            pub static INST_INHABITED_EFFECTIVE_IMPORT_DEFAULT: lean_types::lean::environment::EffectiveImport = "l_Lean_instInhabitedEffectiveImport_default";
            /// `_private.Lean.Environment.0.Lean.EnvExtension.numTrackedExtsRef`
            pub static NUM_TRACKED_EXTS_REF: lean_obj::Obj = "l___private_Lean_Environment_0__Lean_EnvExtension_numTrackedExtsRef";
            /// `_private.Lean.Environment.0.Lean.EnvExtension.envExtensionsRef`
            pub static ENV_EXTENSIONS_REF: lean_obj::Obj = "l___private_Lean_Environment_0__Lean_EnvExtension_envExtensionsRef";
            /// `Lean.instInhabitedAsyncConsts.default`
            pub static INST_INHABITED_ASYNC_CONSTS_DEFAULT: lean_types::lean::environment::AsyncConsts = "l_Lean_instInhabitedAsyncConsts_default";
            pub static SKIP_KERNEL_TC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_debug_skipKernelTC";
            /// `Lean.instInhabitedImportState`
            pub static INST_INHABITED_IMPORT_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::environment::ImportState> = "l_Lean_instInhabitedImportState";
            /// `Lean.instInhabitedImportState.default`
            pub static INST_INHABITED_IMPORT_STATE_DEFAULT: lean_types::lean::environment::ImportState = "l_Lean_instInhabitedImportState_default";
            /// `Lean.instInhabitedDeclChangeLog.default`
            pub static INST_INHABITED_DECL_CHANGE_LOG_DEFAULT: lean_types::lean::environment::DeclChangeLog = "l_Lean_instInhabitedDeclChangeLog_default";
            /// `Lean.defHeightOverrideExt`
            pub static DEF_HEIGHT_OVERRIDE_EXT: lean_types::lean::environment::EnvExtension<lean_obj::Obj> = "l_Lean_defHeightOverrideExt";
            /// `Lean.persistentEnvExtensionsRef`
            pub static PERSISTENT_ENV_EXTENSIONS_REF: lean_obj::Obj = "l_Lean_persistentEnvExtensionsRef";
            /// `_private.Lean.Environment.0.Lean.instTypeNameAsyncConsts`
            pub static INST_TYPE_NAME_ASYNC_CONSTS: lean_types::init::dynamic::TypeName<lean_types::lean::environment::AsyncConsts> = "l___private_Lean_Environment_0__Lean_instTypeNameAsyncConsts";
        }
    }
    pub mod error_explanation {
        lean_obj::global! {
            /// `Lean.errorExplanationExt`
            pub static ERROR_EXPLANATION_EXT: lean_obj::Obj = "l_Lean_errorExplanationExt";
        }
    }
    pub mod exception {
        lean_obj::global! {
            /// `Lean.unknownIdentifierMessageTag`
            pub static UNKNOWN_IDENTIFIER_MESSAGE_TAG: lean_types::init::prelude::Name = "l_Lean_unknownIdentifierMessageTag";
            /// `Lean.instInhabitedException`
            pub static INST_INHABITED_EXCEPTION: lean_types::init::prelude::Inhabited<lean_types::lean::exception::Exception> = "l_Lean_instInhabitedException";
            /// `Lean.interruptExceptionId`
            pub static INTERRUPT_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_interruptExceptionId";
        }
    }
    pub mod expr {
        lean_obj::global! {
            /// `Lean.Nat.mkInstLT`
            pub static NAT_MK_INST_LT: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstLT";
            /// `Lean.Int.mkInstPow`
            pub static INT_MK_INST_POW: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstPow";
            /// `Lean.Nat.mkInstAdd`
            pub static NAT_MK_INST_ADD: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstAdd";
            /// `Lean.Nat.mkInstHPow`
            pub static NAT_MK_INST_H_POW: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstHPow";
            /// `Lean.instBEqMVarId`
            pub static INST_B_EQ_M_VAR_ID: lean_types::init::prelude::BEq<lean_types::lean::expr::MVarId> = "l_Lean_instBEqMVarId";
            /// `Lean.Nat.mkInstHDiv`
            pub static NAT_MK_INST_H_DIV: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstHDiv";
            /// `Lean.Expr.instBEq`
            pub static EXPR_INST_B_EQ: lean_types::init::prelude::BEq<lean_types::lean::expr::Expr> = "l_Lean_Expr_instBEq";
            /// `Lean.Int.mkInstHDiv`
            pub static INT_MK_INST_H_DIV: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstHDiv";
            /// `Lean.Nat.mkInstDiv`
            pub static NAT_MK_INST_DIV: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstDiv";
            /// `Lean.Int.mkInstNatCast`
            pub static MK_INST_NAT_CAST: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstNatCast";
            /// `Lean.Nat.mkInstMul`
            pub static NAT_MK_INST_MUL: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstMul";
            /// `Lean.Int.mkInstPowNat`
            pub static MK_INST_POW_NAT: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstPowNat";
            /// `Lean.Int.mkInstLE`
            pub static INT_MK_INST_LE: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstLE";
            /// `Lean.Int.mkInstDiv`
            pub static INT_MK_INST_DIV: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstDiv";
            /// `Lean.Nat.mkInstMod`
            pub static NAT_MK_INST_MOD: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstMod";
            /// `Lean.Nat.mkInstPow`
            pub static NAT_MK_INST_POW: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstPow";
            /// `Lean.eagerReflBoolFalse`
            pub static EAGER_REFL_BOOL_FALSE: lean_types::lean::expr::Expr = "l_Lean_eagerReflBoolFalse";
            /// `Lean.Int.mkInstSub`
            pub static INT_MK_INST_SUB: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstSub";
            /// `Lean.Nat.mkInstSub`
            pub static NAT_MK_INST_SUB: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstSub";
            /// `Lean.Nat.mkInstHSub`
            pub static NAT_MK_INST_H_SUB: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstHSub";
            /// `Lean.instInhabitedExpr`
            pub static INST_INHABITED_EXPR: lean_types::init::prelude::Inhabited<lean_types::lean::expr::Expr> = "l_Lean_instInhabitedExpr";
            /// `Lean.instEmptyCollectionFVarIdSet`
            pub static INST_EMPTY_COLLECTION_F_VAR_ID_SET: lean_types::init::core::EmptyCollection<lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::lean::expr::FVarId>> = "l_Lean_instEmptyCollectionFVarIdSet";
            /// `Lean.Int.mkInstMul`
            pub static INT_MK_INST_MUL: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstMul";
            /// `Lean.Nat.mkInstLE`
            pub static NAT_MK_INST_LE: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstLE";
            /// `Lean.Int.mkInstHMul`
            pub static INT_MK_INST_H_MUL: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstHMul";
            /// `Lean.Nat.mkInstHAdd`
            pub static NAT_MK_INST_H_ADD: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstHAdd";
            /// `Lean.instHashableMVarId`
            pub static INST_HASHABLE_M_VAR_ID: lean_types::init::prelude::Hashable<lean_types::lean::expr::MVarId> = "l_Lean_instHashableMVarId";
            /// `Lean.Nat.mkInstHMul`
            pub static NAT_MK_INST_H_MUL: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstHMul";
            /// `Lean.Int.mkType`
            pub static INT_MK_TYPE: lean_types::lean::expr::Expr = "l_Lean_Int_mkType";
            /// `Lean.Int.mkInstLT`
            pub static INT_MK_INST_LT: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstLT";
            /// `Lean.Nat.mkInstNatPow`
            pub static MK_INST_NAT_POW: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstNatPow";
            /// `Lean.Expr.instHashable`
            pub static EXPR_INST_HASHABLE: lean_types::init::prelude::Hashable<lean_types::lean::expr::Expr> = "l_Lean_Expr_instHashable";
            /// `Lean.Int.mkInstHPow`
            pub static INT_MK_INST_H_POW: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstHPow";
            /// `Lean.reflBoolTrue`
            pub static REFL_BOOL_TRUE: lean_types::lean::expr::Expr = "l_Lean_reflBoolTrue";
            /// `Lean.Nat.mkType`
            pub static NAT_MK_TYPE: lean_types::lean::expr::Expr = "l_Lean_Nat_mkType";
            /// `Lean.Int.mkInstHAdd`
            pub static INT_MK_INST_H_ADD: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstHAdd";
            /// `Lean.Nat.mkInstHMod`
            pub static NAT_MK_INST_H_MOD: lean_types::lean::expr::Expr = "l_Lean_Nat_mkInstHMod";
            /// `Lean.Int.mkInstAdd`
            pub static INT_MK_INST_ADD: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstAdd";
            /// `Lean.Int.mkInstHSub`
            pub static INT_MK_INST_H_SUB: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstHSub";
            /// `Lean.Int.mkInstNeg`
            pub static MK_INST_NEG: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstNeg";
            /// `Lean.Int.mkInstHMod`
            pub static INT_MK_INST_H_MOD: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstHMod";
            /// `Lean.Int.mkInstMod`
            pub static INT_MK_INST_MOD: lean_types::lean::expr::Expr = "l_Lean_Int_mkInstMod";
            /// `Lean.eagerReflBoolTrue`
            pub static EAGER_REFL_BOOL_TRUE: lean_types::lean::expr::Expr = "l_Lean_eagerReflBoolTrue";
        }
    }
    pub mod extra_mod_uses {
        lean_obj::global! {
            /// `Lean.instHashableExtraModUse`
            pub static INST_HASHABLE_EXTRA_MOD_USE: lean_types::init::prelude::Hashable<lean_types::lean::extra_mod_uses::ExtraModUse> = "l_Lean_instHashableExtraModUse";
            /// `Lean.indirectModUseExt`
            pub static INDIRECT_MOD_USE_EXT: lean_obj::Obj = "l_Lean_indirectModUseExt";
            /// `_private.Lean.ExtraModUses.0.Lean.extraModUses`
            pub static EXTRA_MOD_USES: lean_obj::Obj = "l___private_Lean_ExtraModUses_0__Lean_extraModUses";
            /// `_private.Lean.ExtraModUses.0.Lean.isExtraRevModUseExt`
            pub static IS_EXTRA_REV_MOD_USE_EXT: lean_obj::Obj = "l___private_Lean_ExtraModUses_0__Lean_isExtraRevModUseExt";
        }
    }
    pub mod head_index {
        lean_obj::global! {
            /// `Lean.instReprHeadIndex`
            pub static INST_REPR_HEAD_INDEX: lean_types::init::data::repr::Repr<lean_types::lean::head_index::HeadIndex> = "l_Lean_instReprHeadIndex";
            /// `Lean.instInhabitedHeadIndex.default`
            pub static DEFAULT: lean_types::lean::head_index::HeadIndex = "l_Lean_instInhabitedHeadIndex_default";
        }
    }
    pub mod hygiene {
        lean_obj::global! {
            pub static PP_SANITIZE_NAMES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_sanitizeNames";
        }
    }
    pub mod importing_flag {
        lean_obj::global! {
            /// `_private.Lean.ImportingFlag.0.Lean.runInitializersRef`
            pub static RUN_INITIALIZERS_REF: lean_obj::Obj = "l___private_Lean_ImportingFlag_0__Lean_runInitializersRef";
            /// `_private.Lean.ImportingFlag.0.Lean.importingRef`
            pub static IMPORTING_REF: lean_obj::Obj = "l___private_Lean_ImportingFlag_0__Lean_importingRef";
        }
    }
    pub mod label_attribute {
        lean_obj::global! {
            /// `Lean.labelExtensionMapRef`
            pub static LABEL_EXTENSION_MAP_REF: lean_obj::Obj = "l_Lean_labelExtensionMapRef";
        }
    }
    pub mod language {
        pub mod basic {
            lean_obj::global! {
                pub static PRINT_MESSAGE_END_POS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Language_printMessageEndPos";
                /// `Lean.Language.instInhabitedDynamicSnapshot`
                pub static INST_INHABITED_DYNAMIC_SNAPSHOT: lean_types::init::prelude::Inhabited<lean_types::lean::language::basic::DynamicSnapshot> = "l_Lean_Language_instInhabitedDynamicSnapshot";
                /// `Lean.Language.instInhabitedSnapshotTreeTransform.default`
                pub static INST_INHABITED_SNAPSHOT_TREE_TRANSFORM_DEFAULT: lean_types::lean::language::basic::SnapshotTreeTransform = "l_Lean_Language_instInhabitedSnapshotTreeTransform_default";
                /// `Lean.Language.instToSnapshotTreeDynamicSnapshot`
                pub static INST_TO_SNAPSHOT_TREE_DYNAMIC_SNAPSHOT: lean_types::lean::language::basic::ToSnapshotTree<lean_types::lean::language::basic::DynamicSnapshot> = "l_Lean_Language_instToSnapshotTreeDynamicSnapshot";
                /// `Lean.Language.instInhabitedSnapshotTree`
                pub static INST_INHABITED_SNAPSHOT_TREE: lean_types::init::prelude::Inhabited<lean_types::lean::language::basic::SnapshotTree> = "l_Lean_Language_instInhabitedSnapshotTree";
                /// `Lean.Language.instInhabitedSnapshotTree.default`
                pub static INST_INHABITED_SNAPSHOT_TREE_DEFAULT: lean_types::lean::language::basic::SnapshotTree = "l_Lean_Language_instInhabitedSnapshotTree_default";
                pub static MAX_ERRORS: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Language_maxErrors";
                /// `Lean.Language.Snapshot.Diagnostics.empty`
                pub static EMPTY: lean_types::lean::language::basic::Diagnostics = "l_Lean_Language_Snapshot_Diagnostics_empty";
                /// `Lean.Language.instInhabitedSnapshotLeaf`
                pub static INST_INHABITED_SNAPSHOT_LEAF: lean_types::init::prelude::Inhabited<lean_types::lean::language::basic::SnapshotLeaf> = "l_Lean_Language_instInhabitedSnapshotLeaf";
                /// `Lean.Language.instToSnapshotTreeSnapshotLeaf`
                pub static INST_TO_SNAPSHOT_TREE_SNAPSHOT_LEAF: lean_types::lean::language::basic::ToSnapshotTree<lean_types::lean::language::basic::SnapshotLeaf> = "l_Lean_Language_instToSnapshotTreeSnapshotLeaf";
                /// `Lean.Language.instTypeNameSnapshotLeaf`
                pub static INST_TYPE_NAME_SNAPSHOT_LEAF: lean_types::init::dynamic::TypeName<lean_types::lean::language::basic::SnapshotLeaf> = "l_Lean_Language_instTypeNameSnapshotLeaf";
            }
        }
        pub mod lean {
            pub mod types {
                lean_obj::global! {
                    /// `Lean.Language.Lean.instToSnapshotTreeCommandElaboratingSnapshot`
                    pub static INST_TO_SNAPSHOT_TREE_COMMAND_ELABORATING_SNAPSHOT: lean_types::lean::language::basic::ToSnapshotTree<lean_types::lean::language::lean::types::CommandElaboratingSnapshot> = "l_Lean_Language_Lean_instToSnapshotTreeCommandElaboratingSnapshot";
                    /// `Lean.Language.Lean.instToSnapshotTreeHeaderParsedSnapshot`
                    pub static INST_TO_SNAPSHOT_TREE_HEADER_PARSED_SNAPSHOT: lean_types::lean::language::basic::ToSnapshotTree<lean_types::lean::language::lean::types::HeaderParsedSnapshot> = "l_Lean_Language_Lean_instToSnapshotTreeHeaderParsedSnapshot";
                }
            }
        }
    }
    pub mod level {
        lean_obj::global! {
            /// `Lean.instInhabitedLevel`
            pub static INST_INHABITED_LEVEL: lean_types::init::prelude::Inhabited<lean_types::lean::level::Level> = "l_Lean_instInhabitedLevel";
            /// `Lean.levelZero`
            pub static LEVEL_ZERO: lean_types::lean::level::Level = "l_Lean_levelZero";
            /// `Lean.Level.instToString`
            pub static INST_TO_STRING: lean_types::init::data::to_string::basic::ToString<lean_types::lean::level::Level> = "l_Lean_Level_instToString";
            /// `Lean.levelOne`
            pub static LEVEL_ONE: lean_types::lean::level::Level = "l_Lean_levelOne";
            /// `Lean.Level.instHashable`
            pub static INST_HASHABLE: lean_types::init::prelude::Hashable<lean_types::lean::level::Level> = "l_Lean_Level_instHashable";
            /// `Lean.Level.instBEq`
            pub static INST_B_EQ: lean_types::init::prelude::BEq<lean_types::lean::level::Level> = "l_Lean_Level_instBEq";
        }
    }
    pub mod library_suggestions {
        pub mod basic {
            lean_obj::global! {
                /// `Lean.LibrarySuggestions.nameDenyListExt`
                pub static NAME_DENY_LIST_EXT: lean_obj::Obj = "l_Lean_LibrarySuggestions_nameDenyListExt";
                /// `Lean.LibrarySuggestions.librarySuggestionsExt`
                pub static LIBRARY_SUGGESTIONS_EXT: lean_obj::Obj = "l_Lean_LibrarySuggestions_librarySuggestionsExt";
                /// `Lean.LibrarySuggestions.moduleDenyListExt`
                pub static MODULE_DENY_LIST_EXT: lean_obj::Obj = "l_Lean_LibrarySuggestions_moduleDenyListExt";
                /// `Lean.LibrarySuggestions.typePrefixDenyListExt`
                pub static TYPE_PREFIX_DENY_LIST_EXT: lean_obj::Obj = "l_Lean_LibrarySuggestions_typePrefixDenyListExt";
            }
        }
        pub mod sine_qua_non {
            lean_obj::global! {
                /// `_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.sineQuaNonTriggersRef`
                pub static SINE_QUA_NON_TRIGGERS_REF: lean_obj::Obj = "l___private_Lean_LibrarySuggestions_SineQuaNon_0__Lean_LibrarySuggestions_SineQuaNon_sineQuaNonTriggersRef";
                /// `_private.Lean.LibrarySuggestions.SineQuaNon.0.Lean.LibrarySuggestions.SineQuaNon.triggerDenyListExt`
                pub static TRIGGER_DENY_LIST_EXT: lean_obj::Obj = "l___private_Lean_LibrarySuggestions_SineQuaNon_0__Lean_LibrarySuggestions_SineQuaNon_triggerDenyListExt";
            }
        }
        pub mod symbol_frequency {
            lean_obj::global! {
                /// `_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.importedRelevantConstantsRef`
                pub static IMPORTED_RELEVANT_CONSTANTS_REF: lean_obj::Obj = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_importedRelevantConstantsRef";
                /// `_private.Lean.LibrarySuggestions.SymbolFrequency.0.Lean.LibrarySuggestions.symbolFrequencyMapRef`
                pub static SYMBOL_FREQUENCY_MAP_REF: lean_obj::Obj = "l___private_Lean_LibrarySuggestions_SymbolFrequency_0__Lean_LibrarySuggestions_symbolFrequencyMapRef";
            }
        }
    }
    pub mod linter {
        pub mod ambiguous_open {
            lean_obj::global! {
                pub static LINTER_AMBIGUOUS_OPEN: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_ambiguousOpen";
            }
        }
        pub mod builtin {
            lean_obj::global! {
                pub static LINTER_SUSPICIOUS_UNEXPANDER_PATTERNS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_suspiciousUnexpanderPatterns";
            }
        }
        pub mod check_univs {
            lean_obj::global! {
                pub static LINTER_CHECK_UNIVS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_checkUnivs";
            }
        }
        pub mod coe {
            lean_obj::global! {
                pub static LINTER_DEPRECATED_COERCIONS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_Coe_linter_deprecatedCoercions";
            }
        }
        pub mod constructor_as_variable {
            lean_obj::global! {
                pub static LINTER_CONSTRUCTOR_NAME_AS_VARIABLE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_constructorNameAsVariable";
            }
        }
        pub mod def_prop {
            lean_obj::global! {
                pub static LINTER_DEF_PROP: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_defProp";
            }
        }
        pub mod deprecated {
            lean_obj::global! {
                /// `Lean.Linter.deprecatedAttr`
                pub static DEPRECATED_ATTR: lean_types::lean::attributes::ParametricAttribute<lean_types::lean::linter::deprecated::DeprecationEntry> = "l_Lean_Linter_deprecatedAttr";
                pub static DEPRECATED: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_deprecated";
                pub static LINTER_DEPRECATED_DEPRECATED_TARGET: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_deprecated_deprecatedTarget";
                pub static LINTER_DEPRECATED_AUTOMATION_ATTR: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_deprecated_automationAttr";
            }
        }
        pub mod docs_on_alt {
            lean_obj::global! {
                pub static LINTER_TACTIC_DOCS_ON_ALT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_tactic_docsOnAlt";
            }
        }
        pub mod env_linter {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Linter.EnvLinter.envLinterExt`
                    pub static ENV_LINTER_EXT: lean_obj::Obj = "l_Lean_Linter_EnvLinter_envLinterExt";
                }
            }
        }
        pub mod extra {
            pub mod dup_namespace {
                lean_obj::global! {
                    pub static LINTER_EXTRA_DUP_NAMESPACE_CONSECUTIVE_ONLY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_Extra_linter_extra_dupNamespace_consecutiveOnly";
                    pub static LINTER_EXTRA_DUP_NAMESPACE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_Extra_linter_extra_dupNamespace";
                }
            }
            pub mod unnecessary_seq_focus {
                lean_obj::global! {
                    pub static LINTER_EXTRA_UNNECESSARY_SEQ_FOCUS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_Extra_linter_extra_unnecessarySeqFocus";
                }
            }
            pub mod unreachable_tactic {
                lean_obj::global! {
                    pub static LINTER_EXTRA_UNREACHABLE_TACTIC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_Extra_linter_extra_unreachableTactic";
                }
            }
            pub mod unused_decidable_in_type {
                lean_obj::global! {
                    pub static LINTER_EXTRA_UNUSED_DECIDABLE_IN_TYPE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_Extra_linter_extra_unusedDecidableInType";
                }
            }
        }
        pub mod init {
            lean_obj::global! {
                /// `Lean.Linter.linterSetsExt`
                pub static LINTER_SETS_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name>>, lean_types::Prod<lean_types::init::prelude::Name, lean_types::lean_std::data::tree_set::basic::TreeSet<lean_types::init::prelude::Name>>, lean_types::lean::linter::init::LinterSetsState> = "l_Lean_Linter_linterSetsExt";
                /// `Lean.Linter.envLinterOptionsRef`
                pub static ENV_LINTER_OPTIONS_REF: lean_obj::Obj = "l_Lean_Linter_envLinterOptionsRef";
                /// `Lean.Linter.linterMessageTag`
                pub static LINTER_MESSAGE_TAG: lean_types::init::prelude::Name = "l_Lean_Linter_linterMessageTag";
                /// `Lean.Linter.instInhabitedLinterSetsState`
                pub static INST_INHABITED_LINTER_SETS_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::linter::init::LinterSetsState> = "l_Lean_Linter_instInhabitedLinterSetsState";
                pub static LINTER_ALL: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_all";
                pub static LINTER_CORE_INTERNAL: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_coreInternal";
                pub static LINTER_EXTRA: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_extra";
            }
        }
        pub mod internal_module {
            lean_obj::global! {
                pub static LINTER_CORE_INTERNAL_INTERNAL_MODULE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_coreInternal_internalModule";
            }
        }
        pub mod list {
            lean_obj::global! {
                pub static LINTER_INDEX_VARIABLES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_List_linter_indexVariables";
                pub static LINTER_LIST_VARIABLES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_List_linter_listVariables";
            }
        }
        pub mod missing_docs {
            lean_obj::global! {
                pub static LINTER_MISSING_DOCS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_missingDocs";
            }
        }
        pub mod omit {
            lean_obj::global! {
                pub static LINTER_OMIT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_omit";
            }
        }
        pub mod tactic_type_check {
            lean_obj::global! {
                pub static LINTER_TACTIC_CHECK_INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Linter_TacticTypeCheck_0__Lean_Linter_linter_tacticCheckInstances";
            }
        }
        pub mod unused_variables {
            lean_obj::global! {
                pub static LINTER_UNUSED_VARIABLES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_unusedVariables";
                pub static LINTER_UNUSED_VARIABLES_ANALYZE_TACTICS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_unusedVariables_analyzeTactics";
                pub static LINTER_UNUSED_VARIABLES_FUN_ARGS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_unusedVariables_funArgs";
                pub static LINTER_UNUSED_VARIABLES_PATTERN_VARS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Linter_linter_unusedVariables_patternVars";
            }
        }
    }
    pub mod local_context {
        lean_obj::global! {
            /// `Lean.LocalContext.empty`
            pub static EMPTY: lean_types::lean::local_context::LocalContext = "l_Lean_LocalContext_empty";
            /// `Lean.instInhabitedLocalDecl`
            pub static INST_INHABITED_LOCAL_DECL: lean_types::init::prelude::Inhabited<lean_types::lean::local_context::LocalDecl> = "l_Lean_instInhabitedLocalDecl";
            /// `Lean.instInhabitedLocalContext.default`
            pub static INST_INHABITED_LOCAL_CONTEXT_DEFAULT: lean_types::lean::local_context::LocalContext = "l_Lean_instInhabitedLocalContext_default";
        }
    }
    pub mod log {
        lean_obj::global! {
            pub static WARNING_AS_ERROR: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_warningAsError";
        }
    }
    pub mod message {
        lean_obj::global! {
            /// `Lean.instInhabitedMessageData.default`
            pub static INST_INHABITED_MESSAGE_DATA_DEFAULT: lean_types::lean::message::MessageData = "l_Lean_instInhabitedMessageData_default";
            /// `Lean.instTypeNameMessageData`
            pub static INST_TYPE_NAME_MESSAGE_DATA: lean_types::init::dynamic::TypeName<lean_types::lean::message::MessageData> = "l_Lean_instTypeNameMessageData";
            /// `Lean.MessageData.nil`
            pub static NIL: lean_types::lean::message::MessageData = "l_Lean_MessageData_nil";
            /// `Lean.MessageLog.empty`
            pub static EMPTY: lean_types::lean::message::MessageLog = "l_Lean_MessageLog_empty";
            pub static MAX_TRACE_CHILDREN: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_MessageData_maxTraceChildren";
        }
    }
    pub mod meta {
        pub mod ac_lt {
            lean_obj::global! {
                /// `_private.Lean.Meta.ACLt.0.Lean.Meta.ACLt.config`
                pub static CONFIG: lean_types::lean::meta::basic::ConfigWithKey = "l___private_Lean_Meta_ACLt_0__Lean_Meta_ACLt_config";
            }
        }
        pub mod basic {
            lean_obj::global! {
                /// `Lean.Meta.isDefEqStuckExceptionId`
                pub static IS_DEF_EQ_STUCK_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Meta_isDefEqStuckExceptionId";
                /// `Lean.Meta.stringLitToCtorExceptionId`
                pub static STRING_LIT_TO_CTOR_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Meta_stringLitToCtorExceptionId";
                /// `Lean.Meta.instInhabitedState.default`
                pub static INST_INHABITED_STATE_DEFAULT: lean_types::lean::meta::basic::State = "l_Lean_Meta_instInhabitedState_default";
                /// `Lean.Meta.instInhabitedState`
                pub static INST_INHABITED_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::basic::State> = "l_Lean_Meta_instInhabitedState";
                /// `Lean.Meta.instInhabitedCache.default`
                pub static INST_INHABITED_CACHE_DEFAULT: lean_types::lean::meta::basic::Cache = "l_Lean_Meta_instInhabitedCache_default";
                /// `_private.Lean.Meta.Basic.0.Lean.Meta.instTypeNameRealizeValueResult`
                pub static INST_TYPE_NAME_REALIZE_VALUE_RESULT: lean_types::init::dynamic::TypeName<lean_types::lean::meta::basic::RealizeValueResult> = "l___private_Lean_Meta_Basic_0__Lean_Meta_instTypeNameRealizeValueResult";
                /// `_private.Lean.Meta.Basic.0.Lean.Meta.instTypeNameRealizeConstantResult`
                pub static INST_TYPE_NAME_REALIZE_CONSTANT_RESULT: lean_types::init::dynamic::TypeName<lean_types::lean::meta::basic::RealizeConstantResult> = "l___private_Lean_Meta_Basic_0__Lean_Meta_instTypeNameRealizeConstantResult";
                /// `Lean.Meta.instInhabitedConfig.default`
                pub static INST_INHABITED_CONFIG_DEFAULT: lean_types::lean::meta::basic::Config = "l_Lean_Meta_instInhabitedConfig_default";
                /// `Lean.Meta.instMonadMetaM`
                pub static INST_MONAD_META_M: lean_types::init::prelude::Monad<lean_obj::Obj> = "l_Lean_Meta_instMonadMetaM";
                pub static MAX_SYNTH_PENDING_DEPTH: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_maxSynthPendingDepth";
                /// `Lean.Meta.instInhabitedContext.default`
                pub static INST_INHABITED_CONTEXT_DEFAULT: lean_types::lean::meta::basic::Context = "l_Lean_Meta_instInhabitedContext_default";
                /// `Lean.Meta.instInhabitedDiagnostics.default`
                pub static INST_INHABITED_DIAGNOSTICS_DEFAULT: lean_types::lean::meta::basic::Diagnostics = "l_Lean_Meta_instInhabitedDiagnostics_default";
                /// `Lean.Meta.instInhabitedPostponedEntry.default`
                pub static INST_INHABITED_POSTPONED_ENTRY_DEFAULT: lean_types::lean::meta::basic::PostponedEntry = "l_Lean_Meta_instInhabitedPostponedEntry_default";
                /// `Lean.Meta.instMonadMCtxMetaM`
                pub static INST_MONAD_M_CTX_META_M: lean_types::lean::metavar_context::MonadMCtx<lean_obj::Obj> = "l_Lean_Meta_instMonadMCtxMetaM";
            }
        }
        pub mod canonicalizer {
            lean_obj::global! {
                /// `Lean.Meta.Canonicalizer.instInhabitedState`
                pub static INST_INHABITED_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::canonicalizer::State> = "l_Lean_Meta_Canonicalizer_instInhabitedState";
            }
        }
        pub mod coe {
            lean_obj::global! {
                /// `Lean.Meta.coeDeclAttr`
                pub static COE_DECL_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_Meta_coeDeclAttr";
                pub static AUTO_LIFT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_autoLift";
            }
        }
        pub mod coe_attr {
            lean_obj::global! {
                /// `Lean.Meta.coeExt`
                pub static COE_EXT: lean_obj::Obj = "l_Lean_Meta_coeExt";
            }
        }
        pub mod completion_name {
            lean_obj::global! {
                /// `Lean.Meta.completionBlackListExt`
                pub static COMPLETION_BLACK_LIST_EXT: lean_obj::Obj = "l_Lean_Meta_completionBlackListExt";
            }
        }
        pub mod congr_theorems {
            lean_obj::global! {
                /// `Lean.Meta.congrKindsExt`
                pub static CONGR_KINDS_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_obj::LArray<lean_types::Boxed<lean_types::lean::meta::congr_theorems::CongrArgKind>>> = "l_Lean_Meta_congrKindsExt";
            }
        }
        pub mod constructions {
            pub mod ctor_idx {
                lean_obj::global! {
                    pub static GEN_CTOR_IDX: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Meta_Constructions_CtorIdx_0__Lean_genCtorIdx";
                }
            }
            pub mod no_confusion {
                lean_obj::global! {
                    pub static LINEAR_NO_CONFUSION_TYPE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Meta_Constructions_NoConfusion_0__Lean_backward_linearNoConfusionType";
                }
            }
            pub mod sparse_cases_on {
                lean_obj::global! {
                    /// `Lean.Meta.instInhabitedSparseCasesOnInfo`
                    pub static INST_INHABITED_SPARSE_CASES_ON_INFO: lean_types::init::prelude::Inhabited<lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfo> = "l_Lean_Meta_instInhabitedSparseCasesOnInfo";
                    /// `_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnCacheExt`
                    pub static SPARSE_CASES_ON_CACHE_EXT: lean_types::lean::environment::EnvExtension<lean_obj::Obj> = "l___private_Lean_Meta_Constructions_SparseCasesOn_0__Lean_Meta_sparseCasesOnCacheExt";
                    /// `_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.sparseCasesOnInfoExt`
                    pub static SPARSE_CASES_ON_INFO_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnInfo> = "l___private_Lean_Meta_Constructions_SparseCasesOn_0__Lean_Meta_sparseCasesOnInfoExt";
                    /// `_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.instBEqSparseCasesOnKey`
                    pub static INST_B_EQ_SPARSE_CASES_ON_KEY: lean_types::init::prelude::BEq<lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnKey> = "l___private_Lean_Meta_Constructions_SparseCasesOn_0__Lean_Meta_instBEqSparseCasesOnKey";
                    /// `_private.Lean.Meta.Constructions.SparseCasesOn.0.Lean.Meta.instHashableSparseCasesOnKey`
                    pub static INST_HASHABLE_SPARSE_CASES_ON_KEY: lean_types::init::prelude::Hashable<lean_types::lean::meta::constructions::sparse_cases_on::SparseCasesOnKey> = "l___private_Lean_Meta_Constructions_SparseCasesOn_0__Lean_Meta_instHashableSparseCasesOnKey";
                }
            }
        }
        pub mod diagnostics {
            lean_obj::global! {
                /// `Lean.Meta.instInhabitedDiagSummary.default`
                pub static DEFAULT: lean_types::lean::meta::diagnostics::DiagSummary = "l_Lean_Meta_instInhabitedDiagSummary_default";
            }
        }
        pub mod discr_tree {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Meta.DiscrTree.instToExprKey`
                    pub static INST_TO_EXPR_KEY: lean_types::lean::to_expr::ToExpr<lean_types::lean::meta::discr_tree::types::Key> = "l_Lean_Meta_DiscrTree_instToExprKey";
                }
            }
        }
        pub mod eqns {
            lean_obj::global! {
                /// `Lean.Meta.eqnThmSuffixBasePrefix`
                pub static EQN_THM_SUFFIX_BASE_PREFIX: lean_obj::LString = "l_Lean_Meta_eqnThmSuffixBasePrefix";
                pub static DEEP_RECURSIVE_SPLIT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_eqns_deepRecursiveSplit";
                /// `Lean.Meta.instInhabitedEqnsExtState`
                pub static INST_INHABITED_EQNS_EXT_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::eqns::EqnsExtState> = "l_Lean_Meta_instInhabitedEqnsExtState";
                /// `_private.Lean.Meta.Eqns.0.Lean.Meta.getEqnsFnsRef`
                pub static GET_EQNS_FNS_REF: lean_obj::Obj = "l___private_Lean_Meta_Eqns_0__Lean_Meta_getEqnsFnsRef";
                /// `Lean.Meta.eqnOptionsExt`
                pub static EQN_OPTIONS_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_obj::LArray<lean_types::Prod<lean_types::init::prelude::Name, lean_types::lean::data::kv_map::DataValue>>> = "l_Lean_Meta_eqnOptionsExt";
                /// `Lean.Meta.eqn1ThmSuffix`
                pub static EQN1_THM_SUFFIX: lean_obj::LString = "l_Lean_Meta_eqn1ThmSuffix";
                /// `Lean.Meta.eqUnfoldThmSuffix`
                pub static EQ_UNFOLD_THM_SUFFIX: lean_obj::LString = "l_Lean_Meta_eqUnfoldThmSuffix";
                pub static NONRECURSIVE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_eqns_nonrecursive";
                /// `_private.Lean.Meta.Eqns.0.Lean.Meta.getUnfoldEqnFnsRef`
                pub static GET_UNFOLD_EQN_FNS_REF: lean_obj::Obj = "l___private_Lean_Meta_Eqns_0__Lean_Meta_getUnfoldEqnFnsRef";
                /// `Lean.Meta.eqnsExt`
                pub static EQNS_EXT: lean_types::lean::environment::EnvExtension<lean_types::lean::meta::eqns::EqnsExtState> = "l_Lean_Meta_eqnsExt";
                /// `Lean.Meta.unfoldThmSuffix`
                pub static UNFOLD_THM_SUFFIX: lean_obj::LString = "l_Lean_Meta_unfoldThmSuffix";
                /// `Lean.Meta.eqnAffectingOptions`
                pub static EQN_AFFECTING_OPTIONS: lean_obj::LArray<lean_types::lean::data::options::Option<lean_types::Boxed<bool>>> = "l_Lean_Meta_eqnAffectingOptions";
            }
        }
        pub mod expr_def_eq {
            lean_obj::global! {
                pub static TRACE_META_IS_DEF_EQ_PRINT_TRANSPARENCY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_trace_Meta_isDefEq_printTransparency";
                pub static BACKWARD_IS_DEF_EQ_IMPLICIT_BUMP: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_isDefEq_implicitBump";
                pub static BACKWARD_IS_DEF_EQ_LAZY_PROJ_DELTA: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_isDefEq_lazyProjDelta";
                pub static BACKWARD_IS_DEF_EQ_LAZY_WHNF_CORE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_isDefEq_lazyWhnfCore";
                pub static BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_isDefEq_respectTransparency";
                pub static BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY_INSTANCE_SEARCH_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_isDefEq_respectTransparency_instanceSearchTypes";
                pub static BACKWARD_IS_DEF_EQ_RESPECT_TRANSPARENCY_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_isDefEq_respectTransparency_types";
                pub static BACKWARD_IS_DEF_EQ_THROW_ON_STUCK_AFTER_APP: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_isDefEq_throwOnStuckAfterApp";
            }
        }
        pub mod injective {
            lean_obj::global! {
                pub static GEN_INJECTIVITY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_genInjectivity";
            }
        }
        pub mod instances {
            lean_obj::global! {
                /// `Lean.Meta.instanceExtension`
                pub static INSTANCE_EXTENSION: lean_obj::Obj = "l_Lean_Meta_instanceExtension";
                /// `Lean.Meta.instInhabitedInstances`
                pub static INST_INHABITED_INSTANCES: lean_types::init::prelude::Inhabited<lean_types::lean::meta::instances::Instances> = "l_Lean_Meta_instInhabitedInstances";
                /// `Lean.Meta.instInhabitedDefaultInstances`
                pub static INST_INHABITED_DEFAULT_INSTANCES: lean_types::init::prelude::Inhabited<lean_types::lean::meta::instances::DefaultInstances> = "l_Lean_Meta_instInhabitedDefaultInstances";
                /// `Lean.Meta.defaultInstanceExtension`
                pub static DEFAULT_INSTANCE_EXTENSION: lean_obj::Obj = "l_Lean_Meta_defaultInstanceExtension";
                pub static CHECK_SYNTH_ORDER: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_synthInstance_checkSynthOrder";
            }
        }
        pub mod method_specs {
            lean_obj::global! {
                /// `_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsAttr`
                pub static METHOD_SPECS_ATTR: lean_types::lean::attributes::ParametricAttribute<lean_types::lean::meta::method_specs::MethodSpecsAttrData> = "l___private_Lean_Meta_MethodSpecs_0__Lean_methodSpecsAttr";
                /// `_private.Lean.Meta.MethodSpecs.0.Lean.methodSpecsSimpExtension`
                pub static METHOD_SPECS_SIMP_EXTENSION: lean_obj::Obj = "l___private_Lean_Meta_MethodSpecs_0__Lean_methodSpecsSimpExtension";
                /// `Lean.instInhabitedMethodSpecsAttrData`
                pub static INST_INHABITED_METHOD_SPECS_ATTR_DATA: lean_types::init::prelude::Inhabited<lean_types::lean::meta::method_specs::MethodSpecsAttrData> = "l_Lean_instInhabitedMethodSpecsAttrData";
            }
        }
        pub mod r#match {
            pub mod match_eqs_ext {
                lean_obj::global! {
                    /// `Lean.Meta.Match.matchEqnsExt`
                    pub static MATCH_EQNS_EXT: lean_types::lean::environment::EnvExtension<lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsExtState> = "l_Lean_Meta_Match_matchEqnsExt";
                    /// `Lean.Meta.Match.instInhabitedMatchEqnsExtState`
                    pub static INST_INHABITED_MATCH_EQNS_EXT_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::r#match::match_eqs_ext::MatchEqnsExtState> = "l_Lean_Meta_Match_instInhabitedMatchEqnsExtState";
                }
            }
            pub mod match_pattern_attr {
                lean_obj::global! {
                    /// `Lean.matchPatternAttr`
                    pub static MATCH_PATTERN_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_matchPatternAttr";
                }
            }
            pub mod matcher_info {
                lean_obj::global! {
                    /// `Lean.Meta.matcherLikeExt`
                    pub static MATCHER_LIKE_EXT: lean_obj::Obj = "l_Lean_Meta_matcherLikeExt";
                    /// `Lean.Meta.Match.Extension.instInhabitedState`
                    pub static INST_INHABITED_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::r#match::matcher_info::State> = "l_Lean_Meta_Match_Extension_instInhabitedState";
                    /// `Lean.Meta.Match.Extension.extension`
                    pub static EXTENSION: lean_obj::Obj = "l_Lean_Meta_Match_Extension_extension";
                }
            }
            pub mod r#match {
                lean_obj::global! {
                    pub static GEN_MATCHER_CODE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Match_bootstrap_genMatcherCode";
                    /// `_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.instBEqMatcherKey`
                    pub static INST_B_EQ_MATCHER_KEY: lean_types::init::prelude::BEq<lean_types::lean::meta::r#match::r#match::MatcherKey> = "l___private_Lean_Meta_Match_Match_0__Lean_Meta_Match_instBEqMatcherKey";
                    /// `_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.instHashableMatcherKey`
                    pub static INST_HASHABLE_MATCHER_KEY: lean_types::init::prelude::Hashable<lean_types::lean::meta::r#match::r#match::MatcherKey> = "l___private_Lean_Meta_Match_Match_0__Lean_Meta_Match_instHashableMatcherKey";
                    pub static MAX_COUNTER_EXAMPLES: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_Match_match_maxCounterExamples";
                    /// `_private.Lean.Meta.Match.Match.0.Lean.Meta.Match.matcherExt`
                    pub static MATCHER_EXT: lean_types::lean::environment::EnvExtension<lean_obj::Obj> = "l___private_Lean_Meta_Match_Match_0__Lean_Meta_Match_matcherExt";
                    pub static SPARSE_CASES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Match_backward_match_sparseCases";
                    pub static ROW_MAJOR: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Match_backward_match_rowMajor";
                }
            }
        }
        pub mod pp_goal {
            lean_obj::global! {
                pub static PP_AUX_DECLS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_pp_auxDecls";
                pub static PP_IMPLEMENTATION_DETAIL_HYPS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_pp_implementationDetailHyps";
                pub static PP_SHOW_LET_VALUES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_pp_showLetValues";
                pub static PP_SHOW_LET_VALUES_TACTIC_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_pp_showLetValues_tactic_threshold";
                pub static PP_SHOW_LET_VALUES_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_pp_showLetValues_threshold";
            }
        }
        pub mod rec_ext {
            lean_obj::global! {
                /// `Lean.Meta.recExt`
                pub static REC_EXT: lean_obj::Obj = "l_Lean_Meta_recExt";
            }
        }
        pub mod recursor_info {
            lean_obj::global! {
                /// `Lean.Meta.recursorAttribute`
                pub static RECURSOR_ATTRIBUTE: lean_types::lean::attributes::ParametricAttribute<lean_obj::Nat> = "l_Lean_Meta_recursorAttribute";
            }
        }
        pub mod size_of {
            lean_obj::global! {
                pub static GEN_SIZE_OF: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_genSizeOf";
                pub static GEN_SIZE_OF_SPEC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_genSizeOfSpec";
            }
        }
        pub mod sym {
            pub mod arith {
                pub mod functions {
                    lean_obj::global! {
                        /// `Lean.Meta.Sym.Arith.checkedInstsExt`
                        pub static CHECKED_INSTS_EXT: lean_types::lean::environment::EnvExtension<lean_obj::Obj> = "l_Lean_Meta_Sym_Arith_checkedInstsExt";
                    }
                }
                pub mod norm {
                    lean_obj::global! {
                        pub static SYM_ARITH_MAX_DEGREE: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_Sym_Arith_sym_arith_maxDegree";
                        pub static SYM_ARITH_MAX_TERMS: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_Sym_Arith_sym_arith_maxTerms";
                    }
                }
                pub mod types {
                    lean_obj::global! {
                        /// `Lean.Meta.Sym.Arith.instInhabitedOrder.default`
                        pub static INST_INHABITED_ORDER_DEFAULT: lean_types::lean::meta::sym::arith::types::Order = "l_Lean_Meta_Sym_Arith_instInhabitedOrder_default";
                        /// `Lean.Meta.Sym.Arith.instInhabitedCommRing.default`
                        pub static INST_INHABITED_COMM_RING_DEFAULT: lean_types::lean::meta::sym::arith::types::CommRing = "l_Lean_Meta_Sym_Arith_instInhabitedCommRing_default";
                        /// `Lean.Meta.Sym.Arith.instInhabitedSemiring.default`
                        pub static INST_INHABITED_SEMIRING_DEFAULT: lean_types::lean::meta::sym::arith::types::Semiring = "l_Lean_Meta_Sym_Arith_instInhabitedSemiring_default";
                        /// `Lean.Meta.Sym.Arith.instInhabitedCommSemiring.default`
                        pub static INST_INHABITED_COMM_SEMIRING_DEFAULT: lean_types::lean::meta::sym::arith::types::CommSemiring = "l_Lean_Meta_Sym_Arith_instInhabitedCommSemiring_default";
                        /// `Lean.Meta.Sym.Arith.arithExt`
                        pub static ARITH_EXT: lean_types::lean::meta::sym::sym_m::SymExtension<lean_types::lean::meta::sym::arith::types::State> = "l_Lean_Meta_Sym_Arith_arithExt";
                        /// `Lean.Meta.Sym.Arith.instInhabitedRing.default`
                        pub static INST_INHABITED_RING_DEFAULT: lean_types::lean::meta::sym::arith::types::Ring = "l_Lean_Meta_Sym_Arith_instInhabitedRing_default";
                    }
                }
            }
            pub mod d_simp {
                pub mod variant {
                    lean_obj::global! {
                        /// `Lean.Meta.Sym.DSimp.symDSimpVariantExtension`
                        pub static SYM_D_SIMP_VARIANT_EXTENSION: lean_obj::Obj = "l_Lean_Meta_Sym_DSimp_symDSimpVariantExtension";
                    }
                }
            }
            pub mod expr_ptr {
                lean_obj::global! {
                    /// `Lean.Meta.Sym.instHashableExprPtr`
                    pub static INST_HASHABLE_EXPR_PTR: lean_types::init::prelude::Hashable<lean_types::lean::meta::sym::expr_ptr::ExprPtr> = "l_Lean_Meta_Sym_instHashableExprPtr";
                    /// `Lean.Meta.Sym.instBEqExprPtr`
                    pub static INST_B_EQ_EXPR_PTR: lean_types::init::prelude::BEq<lean_types::lean::meta::sym::expr_ptr::ExprPtr> = "l_Lean_Meta_Sym_instBEqExprPtr";
                }
            }
            pub mod simp {
                pub mod attr {
                    lean_obj::global! {
                        /// `Lean.Meta.Sym.Simp.symSimpExtension`
                        pub static SYM_SIMP_EXTENSION: lean_obj::Obj = "l_Lean_Meta_Sym_Simp_symSimpExtension";
                    }
                }
                pub mod simp_m {
                    lean_obj::global! {
                        /// `Lean.Meta.Sym.Simp.instInhabitedConfig.default`
                        pub static INST_INHABITED_CONFIG_DEFAULT: lean_types::lean::meta::sym::simp::simp_m::Config = "l_Lean_Meta_Sym_Simp_instInhabitedConfig_default";
                    }
                }
                pub mod theorems {
                    lean_obj::global! {
                        /// `Lean.Meta.Sym.Simp.instInhabitedTheorems`
                        pub static INST_INHABITED_THEOREMS: lean_types::init::prelude::Inhabited<lean_types::lean::meta::sym::simp::theorems::Theorems> = "l_Lean_Meta_Sym_Simp_instInhabitedTheorems";
                        /// `Lean.Meta.Sym.Simp.instInhabitedTheorems.default`
                        pub static INST_INHABITED_THEOREMS_DEFAULT: lean_types::lean::meta::sym::simp::theorems::Theorems = "l_Lean_Meta_Sym_Simp_instInhabitedTheorems_default";
                        /// `Lean.Meta.Sym.Simp.symSimpExtensionMapRef`
                        pub static SYM_SIMP_EXTENSION_MAP_REF: lean_obj::Obj = "l_Lean_Meta_Sym_Simp_symSimpExtensionMapRef";
                    }
                }
                pub mod theorems_lookup {
                    lean_obj::global! {
                        /// `Lean.Meta.Sym.Simp.instInhabitedTheoremsLookupState`
                        pub static INST_INHABITED_THEOREMS_LOOKUP_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::sym::simp::theorems_lookup::TheoremsLookupState> = "l_Lean_Meta_Sym_Simp_instInhabitedTheoremsLookupState";
                        /// `_private.Lean.Meta.Sym.Simp.TheoremsLookup.0.Lean.Meta.Sym.Simp.theoremsLookup`
                        pub static THEOREMS_LOOKUP: lean_types::lean::environment::EnvExtension<lean_types::lean::meta::sym::simp::theorems_lookup::TheoremsLookupState> = "l___private_Lean_Meta_Sym_Simp_TheoremsLookup_0__Lean_Meta_Sym_Simp_theoremsLookup";
                    }
                }
                pub mod variant {
                    lean_obj::global! {
                        /// `Lean.Meta.Sym.Simp.symSimpVariantExtension`
                        pub static SYM_SIMP_VARIANT_EXTENSION: lean_obj::Obj = "l_Lean_Meta_Sym_Simp_symSimpVariantExtension";
                    }
                }
            }
            pub mod sym_m {
                lean_obj::global! {
                    /// `_private.Lean.Meta.Sym.SymM.0.Lean.Meta.Sym.symExtensionsRef`
                    pub static SYM_EXTENSIONS_REF: lean_obj::Obj = "l___private_Lean_Meta_Sym_SymM_0__Lean_Meta_Sym_symExtensionsRef";
                    pub static SYM_DEBUG: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Sym_sym_debug";
                }
            }
            pub mod synth_instance {
                lean_obj::global! {
                    /// `_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.builtinInsts`
                    pub static BUILTIN_INSTS: lean_types::lean_std::data::hash_map::basic::HashMap<lean_types::lean::expr::Expr, lean_types::lean::expr::Expr> = "l___private_Lean_Meta_Sym_SynthInstance_0__Lean_Meta_Sym_builtinInsts";
                    /// `_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.builtinAlgebraicInsts`
                    pub static BUILTIN_ALGEBRAIC_INSTS: lean_types::lean_std::data::hash_map::basic::HashMap<lean_types::lean::expr::Expr, lean_types::Option<lean_types::lean::expr::Expr>> = "l___private_Lean_Meta_Sym_SynthInstance_0__Lean_Meta_Sym_builtinAlgebraicInsts";
                    /// `_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.intSemiring`
                    pub static INT_SEMIRING: lean_types::lean::expr::Expr = "l___private_Lean_Meta_Sym_SynthInstance_0__Lean_Meta_Sym_intSemiring";
                    /// `_private.Lean.Meta.Sym.SynthInstance.0.Lean.Meta.Sym.natSemiring`
                    pub static NAT_SEMIRING: lean_types::lean::expr::Expr = "l___private_Lean_Meta_Sym_SynthInstance_0__Lean_Meta_Sym_natSemiring";
                }
            }
        }
        pub mod synth_instance {
            lean_obj::global! {
                pub static MAX_SIZE: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_synthInstance_maxSize";
                pub static CHECK_CACHE_HITS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_debug_synthInstance_checkCacheHits";
                pub static MAX_HEARTBEATS: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_synthInstance_maxHeartbeats";
                pub static TRACE_META_SYNTH_INSTANCE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_trace_Meta_synthInstance";
                pub static CANON_INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_synthInstance_canonInstances";
            }
        }
        pub mod tactic {
            pub mod aux_lemma {
                lean_obj::global! {
                    /// `Lean.Meta.instInhabitedAuxLemmas`
                    pub static INST_INHABITED_AUX_LEMMAS: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::aux_lemma::AuxLemmas> = "l_Lean_Meta_instInhabitedAuxLemmas";
                    /// `Lean.Meta.auxLemmasExt`
                    pub static AUX_LEMMAS_EXT: lean_types::lean::environment::EnvExtension<lean_types::lean::meta::tactic::aux_lemma::AuxLemmas> = "l_Lean_Meta_auxLemmasExt";
                }
            }
            pub mod bv_decide {
                pub mod attr {
                    lean_obj::global! {
                        /// `Lean.Meta.Tactic.BVDecide.bvNormalizeExt`
                        pub static BV_NORMALIZE_EXT: lean_obj::Obj = "l_Lean_Meta_Tactic_BVDecide_bvNormalizeExt";
                        /// `Lean.Meta.Tactic.BVDecide.symIntToBitVecExt`
                        pub static SYM_INT_TO_BIT_VEC_EXT: lean_obj::Obj = "l_Lean_Meta_Tactic_BVDecide_symIntToBitVecExt";
                        pub static SOLVER: lean_types::lean::data::options::Option<lean_obj::LString> = "l_Lean_Meta_Tactic_BVDecide_sat_solver";
                    }
                }
                pub mod normalize {
                    pub mod enums {
                        lean_obj::global! {
                            /// `Lean.Meta.Tactic.BVDecide.Normalize.enumsPass`
                            pub static ENUMS_PASS: lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_enumsPass";
                        }
                    }
                    pub mod int_to_bit_vec {
                        lean_obj::global! {
                            /// `Lean.Meta.Tactic.BVDecide.Normalize.intToBitVecPass`
                            pub static INT_TO_BIT_VEC_PASS: lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_intToBitVecPass";
                        }
                    }
                    pub mod structures {
                        lean_obj::global! {
                            /// `Lean.Meta.Tactic.BVDecide.Normalize.structuresPass`
                            pub static STRUCTURES_PASS: lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_structuresPass";
                        }
                    }
                    pub mod type_analysis {
                        lean_obj::global! {
                            /// `Lean.Meta.Tactic.BVDecide.Normalize.typeAnalysisPass`
                            pub static TYPE_ANALYSIS_PASS: lean_types::lean::meta::tactic::bv_decide::normalize::basic::Pass = "l_Lean_Meta_Tactic_BVDecide_Normalize_typeAnalysisPass";
                        }
                    }
                }
                pub mod prover {
                    pub mod cegar {
                        pub mod basic {
                            lean_obj::global! {
                                /// `Lean.Meta.Tactic.BVDecide.CegarCert.solvedWithPreProcessing`
                                pub static SOLVED_WITH_PRE_PROCESSING: lean_types::lean::meta::tactic::bv_decide::prover::cegar::basic::CegarCert = "l_Lean_Meta_Tactic_BVDecide_CegarCert_solvedWithPreProcessing";
                            }
                        }
                    }
                }
            }
            pub mod cbv {
                pub mod cbv_eval_ext {
                    lean_obj::global! {
                        /// `Lean.Meta.Tactic.Cbv.cbvEvalExt`
                        pub static CBV_EVAL_EXT: lean_obj::Obj = "l_Lean_Meta_Tactic_Cbv_cbvEvalExt";
                        /// `Lean.Meta.Tactic.Cbv.instInhabitedCbvEvalState`
                        pub static INST_INHABITED_CBV_EVAL_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::cbv::cbv_eval_ext::CbvEvalState> = "l_Lean_Meta_Tactic_Cbv_instInhabitedCbvEvalState";
                    }
                }
                pub mod cbv_simproc {
                    lean_obj::global! {
                        /// `Lean.Meta.Tactic.Cbv.builtinCbvSimprocsRef`
                        pub static BUILTIN_CBV_SIMPROCS_REF: lean_obj::Obj = "l_Lean_Meta_Tactic_Cbv_builtinCbvSimprocsRef";
                        /// `Lean.Meta.Tactic.Cbv.builtinCbvSimprocDeclsRef`
                        pub static BUILTIN_CBV_SIMPROC_DECLS_REF: lean_obj::Obj = "l_Lean_Meta_Tactic_Cbv_builtinCbvSimprocDeclsRef";
                        /// `Lean.Meta.Tactic.Cbv.cbvSimprocDeclExt`
                        pub static CBV_SIMPROC_DECL_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocDecl, lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocDecl, lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocDeclExtState> = "l_Lean_Meta_Tactic_Cbv_cbvSimprocDeclExt";
                        /// `Lean.Meta.Tactic.Cbv.instBEqCbvSimprocEntry`
                        pub static INST_B_EQ_CBV_SIMPROC_ENTRY: lean_types::init::prelude::BEq<lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocEntry> = "l_Lean_Meta_Tactic_Cbv_instBEqCbvSimprocEntry";
                        /// `Lean.Meta.Tactic.Cbv.cbvSimprocExtension`
                        pub static CBV_SIMPROC_EXTENSION: lean_types::lean::scoped_env_extension::ScopedEnvExtension<lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocOLeanEntry, lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocEntry, lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocs> = "l_Lean_Meta_Tactic_Cbv_cbvSimprocExtension";
                        /// `Lean.Meta.Tactic.Cbv.instInhabitedCbvSimprocDeclExtState`
                        pub static INST_INHABITED_CBV_SIMPROC_DECL_EXT_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocDeclExtState> = "l_Lean_Meta_Tactic_Cbv_instInhabitedCbvSimprocDeclExtState";
                        /// `Lean.Meta.Tactic.Cbv.instInhabitedCbvSimprocs`
                        pub static INST_INHABITED_CBV_SIMPROCS: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::cbv::cbv_simproc::CbvSimprocs> = "l_Lean_Meta_Tactic_Cbv_instInhabitedCbvSimprocs";
                    }
                }
                pub mod main {
                    lean_obj::global! {
                        pub static WARNING: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Tactic_Cbv_cbv_warning";
                        pub static MAX_STEPS: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_Tactic_Cbv_cbv_maxSteps";
                    }
                }
                pub mod opaque {
                    lean_obj::global! {
                        /// `Lean.Meta.Tactic.Cbv.cbvOpaqueExt`
                        pub static CBV_OPAQUE_EXT: lean_obj::Obj = "l_Lean_Meta_Tactic_Cbv_cbvOpaqueExt";
                    }
                }
            }
            pub mod elim_info {
                lean_obj::global! {
                    /// `Lean.Meta.instInhabitedCustomEliminators.default`
                    pub static INST_INHABITED_CUSTOM_ELIMINATORS_DEFAULT: lean_types::lean::meta::tactic::elim_info::CustomEliminators = "l_Lean_Meta_instInhabitedCustomEliminators_default";
                    /// `Lean.Meta.customEliminatorExt`
                    pub static CUSTOM_ELIMINATOR_EXT: lean_obj::Obj = "l_Lean_Meta_customEliminatorExt";
                }
            }
            pub mod ext {
                lean_obj::global! {
                    /// `Lean.Meta.Ext.extExtension`
                    pub static EXT_EXTENSION: lean_obj::Obj = "l_Lean_Meta_Ext_extExtension";
                    /// `Lean.Meta.Ext.instInhabitedExtTheorems`
                    pub static INST_INHABITED_EXT_THEOREMS: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::ext::ExtTheorems> = "l_Lean_Meta_Ext_instInhabitedExtTheorems";
                    /// `Lean.Meta.Ext.instBEqExtTheorem`
                    pub static INST_B_EQ_EXT_THEOREM: lean_types::init::prelude::BEq<lean_types::lean::meta::tactic::ext::ExtTheorem> = "l_Lean_Meta_Ext_instBEqExtTheorem";
                }
            }
            pub mod fun_ind_collect {
                lean_obj::global! {
                    /// `Lean.Meta.FunInd.instEmptyCollectionSeenCalls`
                    pub static INST_EMPTY_COLLECTION_SEEN_CALLS: lean_types::init::core::EmptyCollection<lean_types::lean::meta::tactic::fun_ind_collect::SeenCalls> = "l_Lean_Meta_FunInd_instEmptyCollectionSeenCalls";
                }
            }
            pub mod fun_ind_info {
                lean_obj::global! {
                    /// `Lean.Meta.instInhabitedFunIndInfo.default`
                    pub static INST_INHABITED_FUN_IND_INFO_DEFAULT: lean_types::lean::meta::tactic::fun_ind_info::FunIndInfo = "l_Lean_Meta_instInhabitedFunIndInfo_default";
                }
            }
            pub mod grind {
                pub mod ac {
                    pub mod types {
                        lean_obj::global! {
                            /// `Lean.Meta.Grind.AC.acExt`
                            pub static AC_EXT: lean_types::lean::meta::tactic::grind::types::SolverExtension<lean_types::lean::meta::tactic::grind::ac::types::State> = "l_Lean_Meta_Grind_AC_acExt";
                        }
                    }
                }
                pub mod anchor {
                    lean_obj::global! {
                        /// `Lean.Meta.Grind.instHasAnchorExprWithAnchor`
                        pub static INST_HAS_ANCHOR_EXPR_WITH_ANCHOR: lean_types::lean::meta::tactic::grind::anchor::HasAnchor<lean_types::lean::meta::tactic::grind::anchor::ExprWithAnchor> = "l_Lean_Meta_Grind_instHasAnchorExprWithAnchor";
                    }
                }
                pub mod arith {
                    pub mod comm_ring {
                        pub mod types {
                            lean_obj::global! {
                                /// `Lean.Meta.Grind.Arith.CommRing.ringExt`
                                pub static RING_EXT: lean_types::lean::meta::tactic::grind::types::SolverExtension<lean_types::lean::meta::tactic::grind::arith::comm_ring::types::State> = "l_Lean_Meta_Grind_Arith_CommRing_ringExt";
                            }
                        }
                    }
                    pub mod cutsat {
                        pub mod proof {
                            lean_obj::global! {
                                /// `Lean.Meta.Grind.Arith.Cutsat.instHashableExpr_lean`
                                pub static INST_HASHABLE_EXPR_LEAN: lean_types::init::prelude::Hashable<lean_types::init::data::int::linear::Expr> = "l_Lean_Meta_Grind_Arith_Cutsat_instHashableExpr__lean";
                            }
                        }
                        pub mod types {
                            lean_obj::global! {
                                /// `Lean.Meta.Grind.Arith.Cutsat.instHashablePoly_lean`
                                pub static INST_HASHABLE_POLY_LEAN: lean_types::init::prelude::Hashable<lean_types::init::data::int::linear::Poly> = "l_Lean_Meta_Grind_Arith_Cutsat_instHashablePoly__lean";
                                /// `Lean.Meta.Grind.Arith.Cutsat.cutsatExt`
                                pub static CUTSAT_EXT: lean_types::lean::meta::tactic::grind::types::SolverExtension<lean_types::lean::meta::tactic::grind::arith::cutsat::types::State> = "l_Lean_Meta_Grind_Arith_Cutsat_cutsatExt";
                            }
                        }
                    }
                    pub mod linear {
                        pub mod types {
                            lean_obj::global! {
                                /// `Lean.Meta.Grind.Arith.Linear.linearExt`
                                pub static LINEAR_EXT: lean_types::lean::meta::tactic::grind::types::SolverExtension<lean_types::lean::meta::tactic::grind::arith::linear::types::State> = "l_Lean_Meta_Grind_Arith_Linear_linearExt";
                            }
                        }
                    }
                }
                pub mod attr {
                    lean_obj::global! {
                        /// `Lean.Meta.Grind.grindExt`
                        pub static GRIND_EXT: lean_obj::Obj = "l_Lean_Meta_Grind_grindExt";
                        /// `Lean.Meta.Grind.normExt`
                        pub static NORM_EXT: lean_obj::Obj = "l_Lean_Meta_Grind_normExt";
                        /// `Lean.Meta.Grind.normSymExt`
                        pub static NORM_SYM_EXT: lean_obj::Obj = "l_Lean_Meta_Grind_normSymExt";
                        /// `Lean.Meta.Grind.extensionMapRef`
                        pub static EXTENSION_MAP_REF: lean_obj::Obj = "l_Lean_Meta_Grind_extensionMapRef";
                        /// `Lean.Meta.Grind.liaExt`
                        pub static LIA_EXT: lean_obj::Obj = "l_Lean_Meta_Grind_liaExt";
                    }
                }
                pub mod e_match_theorem {
                    lean_obj::global! {
                        pub static CODE_ACTION: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_grind_param_codeAction";
                        /// `_private.Lean.Meta.Tactic.Grind.EMatchTheorem.0.Lean.Meta.Grind.symbolPrioExt`
                        pub static SYMBOL_PRIO_EXT: lean_obj::Obj = "l___private_Lean_Meta_Tactic_Grind_EMatchTheorem_0__Lean_Meta_Grind_symbolPrioExt";
                        pub static INFER_PATTERN: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_backward_grind_inferPattern";
                        pub static CHECK_INFER_PATTERN_DISCREPANCY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_backward_grind_checkInferPatternDiscrepancy";
                    }
                }
                pub mod extension {
                    lean_obj::global! {
                        /// `Lean.Meta.Grind.instTheoremLikeEMatchTheorem`
                        pub static INST_THEOREM_LIKE_E_MATCH_THEOREM: lean_types::lean::meta::tactic::grind::theorems::TheoremLike<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem> = "l_Lean_Meta_Grind_instTheoremLikeEMatchTheorem";
                        /// `Lean.Meta.Grind.instInhabitedEMatchTheorem`
                        pub static INST_INHABITED_E_MATCH_THEOREM: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::grind::extension::EMatchTheorem> = "l_Lean_Meta_Grind_instInhabitedEMatchTheorem";
                        /// `Lean.Meta.Grind.instTheoremLikeInjectiveTheorem`
                        pub static INST_THEOREM_LIKE_INJECTIVE_THEOREM: lean_types::lean::meta::tactic::grind::theorems::TheoremLike<lean_types::lean::meta::tactic::grind::extension::InjectiveTheorem> = "l_Lean_Meta_Grind_instTheoremLikeInjectiveTheorem";
                        /// `Lean.Meta.Grind.instInhabitedExtensionState`
                        pub static INST_INHABITED_EXTENSION_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::grind::extension::ExtensionState> = "l_Lean_Meta_Grind_instInhabitedExtensionState";
                        /// `Lean.Meta.Grind.instInhabitedSymbolPriorities.default`
                        pub static INST_INHABITED_SYMBOL_PRIORITIES_DEFAULT: lean_types::lean::meta::tactic::grind::extension::SymbolPriorities = "l_Lean_Meta_Grind_instInhabitedSymbolPriorities_default";
                        /// `Lean.Meta.Grind.instInhabitedExtensionState.default`
                        pub static INST_INHABITED_EXTENSION_STATE_DEFAULT: lean_types::lean::meta::tactic::grind::extension::ExtensionState = "l_Lean_Meta_Grind_instInhabitedExtensionState_default";
                        /// `Lean.Meta.Grind.instInhabitedSymbolPriorities`
                        pub static INST_INHABITED_SYMBOL_PRIORITIES: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::grind::extension::SymbolPriorities> = "l_Lean_Meta_Grind_instInhabitedSymbolPriorities";
                        /// `Lean.Meta.Grind.instInhabitedCasesTypes.default`
                        pub static INST_INHABITED_CASES_TYPES_DEFAULT: lean_types::lean::meta::tactic::grind::extension::CasesTypes = "l_Lean_Meta_Grind_instInhabitedCasesTypes_default";
                    }
                }
                pub mod finish {
                    lean_obj::global! {
                        /// `Lean.Meta.Grind.Action.maxIterationsDefault`
                        pub static MAX_ITERATIONS_DEFAULT: lean_obj::Nat = "l_Lean_Meta_Grind_Action_maxIterationsDefault";
                    }
                }
                pub mod homo {
                    lean_obj::global! {
                        /// `Lean.Meta.Grind.homoPredExt`
                        pub static HOMO_PRED_EXT: lean_obj::Obj = "l_Lean_Meta_Grind_homoPredExt";
                        /// `Lean.Meta.Grind.homoExt`
                        pub static HOMO_EXT: lean_obj::Obj = "l_Lean_Meta_Grind_homoExt";
                        /// `Lean.Meta.Grind.homoSourceTypesExt`
                        pub static HOMO_SOURCE_TYPES_EXT: lean_obj::Obj = "l_Lean_Meta_Grind_homoSourceTypesExt";
                    }
                }
                pub mod homomorphism {
                    lean_obj::global! {
                        /// `Lean.Meta.Grind.Homo.homExt`
                        pub static HOM_EXT: lean_types::lean::meta::tactic::grind::types::SolverExtension<lean_types::lean::meta::tactic::grind::homomorphism::State> = "l_Lean_Meta_Grind_Homo_homExt";
                    }
                }
                pub mod order {
                    pub mod types {
                        lean_obj::global! {
                            /// `Lean.Meta.Grind.Order.orderExt`
                            pub static ORDER_EXT: lean_types::lean::meta::tactic::grind::types::SolverExtension<lean_types::lean::meta::tactic::grind::order::types::State> = "l_Lean_Meta_Grind_Order_orderExt";
                        }
                    }
                }
                pub mod propagator_attr {
                    lean_obj::global! {
                        /// `Lean.Meta.Grind.builtinPropagatorsRef`
                        pub static BUILTIN_PROPAGATORS_REF: lean_obj::Obj = "l_Lean_Meta_Grind_builtinPropagatorsRef";
                    }
                }
                pub mod types {
                    lean_obj::global! {
                        pub static PROOFS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_grind_debug_proofs";
                        pub static BAD_ANCHORS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_grind_debug_badAnchors";
                        pub static DROP_PARAMS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_grind_debug_dropParams";
                        pub static DROP_STEPS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_grind_debug_dropSteps";
                        pub static DEBUG: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_grind_debug";
                        pub static COST_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_Grind_grind_ematch_diagnostics_costThreshold";
                        pub static DIAGNOSTICS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_grind_ematch_diagnostics";
                        pub static NORMALIZER: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_backward_grind_normalizer";
                        pub static BRANCH_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_Grind_grind_ematch_diagnostics_branchThreshold";
                        pub static UNUSED_LEMMA_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_Grind_grind_unusedLemmaThreshold";
                        /// `_private.Lean.Meta.Tactic.Grind.Types.0.Lean.Meta.Grind.solverExtensionsRef`
                        pub static SOLVER_EXTENSIONS_REF: lean_obj::Obj = "l___private_Lean_Meta_Tactic_Grind_Types_0__Lean_Meta_Grind_solverExtensionsRef";
                        pub static GRIND_WARNING: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Grind_grind_warning";
                    }
                }
            }
            pub mod intro {
                lean_obj::global! {
                    pub static TACTIC_HYGIENIC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_tactic_hygienic";
                }
            }
            pub mod library_search {
                lean_obj::global! {
                    /// `_private.Lean.Meta.Tactic.LibrarySearch.0.Lean.Meta.LibrarySearch.abortSpeculationId`
                    pub static ABORT_SPECULATION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l___private_Lean_Meta_Tactic_LibrarySearch_0__Lean_Meta_LibrarySearch_abortSpeculationId";
                }
            }
            pub mod norm_cast {
                lean_obj::global! {
                    /// `Lean.Meta.NormCast.pushCastExt`
                    pub static PUSH_CAST_EXT: lean_obj::Obj = "l_Lean_Meta_NormCast_pushCastExt";
                    /// `Lean.Meta.NormCast.normCastExt`
                    pub static NORM_CAST_EXT: lean_types::lean::meta::tactic::norm_cast::NormCastExtension = "l_Lean_Meta_NormCast_normCastExt";
                }
            }
            pub mod rfl {
                lean_obj::global! {
                    /// `Lean.Meta.Rfl.reflExt`
                    pub static REFL_EXT: lean_obj::Obj = "l_Lean_Meta_Rfl_reflExt";
                }
            }
            pub mod simp {
                pub mod attr {
                    lean_obj::global! {
                        /// `Lean.Meta.sevalSimpExtension`
                        pub static SEVAL_SIMP_EXTENSION: lean_obj::Obj = "l_Lean_Meta_sevalSimpExtension";
                        /// `Lean.Meta.simpExtension`
                        pub static SIMP_EXTENSION: lean_obj::Obj = "l_Lean_Meta_simpExtension";
                    }
                }
                pub mod loop_protection {
                    lean_obj::global! {
                        pub static LOOPING_SIMP_ARGS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Simp_linter_loopingSimpArgs";
                    }
                }
                pub mod main {
                    lean_obj::global! {
                        pub static PROOFS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Simp_backward_dsimp_proofs";
                        /// `Lean.Meta.Simp.debug.simp.check.have`
                        pub static CHECK_HAVE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Simp_debug_simp_check_have";
                    }
                }
                pub mod simp_congr_theorems {
                    lean_obj::global! {
                        /// `Lean.Meta.instInhabitedSimpCongrTheorems`
                        pub static INST_INHABITED_SIMP_CONGR_THEOREMS: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems> = "l_Lean_Meta_instInhabitedSimpCongrTheorems";
                        /// `Lean.Meta.instInhabitedSimpCongrTheorems.default`
                        pub static INST_INHABITED_SIMP_CONGR_THEOREMS_DEFAULT: lean_types::lean::meta::tactic::simp::simp_congr_theorems::SimpCongrTheorems = "l_Lean_Meta_instInhabitedSimpCongrTheorems_default";
                        /// `Lean.Meta.congrExtension`
                        pub static CONGR_EXTENSION: lean_obj::Obj = "l_Lean_Meta_congrExtension";
                    }
                }
                pub mod simp_theorems {
                    lean_obj::global! {
                        /// `Lean.Meta.instInhabitedSimpTheorems.default`
                        pub static INST_INHABITED_SIMP_THEOREMS_DEFAULT: lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems = "l_Lean_Meta_instInhabitedSimpTheorems_default";
                        /// `Lean.Meta.instHashableOrigin`
                        pub static INST_HASHABLE_ORIGIN: lean_types::init::prelude::Hashable<lean_types::lean::meta::tactic::simp::simp_theorems::Origin> = "l_Lean_Meta_instHashableOrigin";
                        /// `Lean.Meta.instBEqOrigin`
                        pub static INST_B_EQ_ORIGIN: lean_types::init::prelude::BEq<lean_types::lean::meta::tactic::simp::simp_theorems::Origin> = "l_Lean_Meta_instBEqOrigin";
                        pub static CHECK_TRANSPARENCY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_simp_rfl_checkTransparency";
                        pub static CHECK_DEF_EQ_ATTR: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_debug_tactic_simp_checkDefEqAttr";
                        pub static USE_DEF_EQ_ATTR: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_dsimp_useDefEqAttr";
                        /// `Lean.Meta.simpGlobalConfig`
                        pub static SIMP_GLOBAL_CONFIG: lean_types::lean::meta::basic::ConfigWithKey = "l_Lean_Meta_simpGlobalConfig";
                        pub static OTHER_HEAD: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_warning_simp_otherHead";
                        /// `Lean.Meta.instInhabitedSimpTheorems`
                        pub static INST_INHABITED_SIMP_THEOREMS: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::simp::simp_theorems::SimpTheorems> = "l_Lean_Meta_instInhabitedSimpTheorems";
                        pub static VAR_HEAD: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_warning_simp_varHead";
                        /// `Lean.Meta.simpExtensionMapRef`
                        pub static SIMP_EXTENSION_MAP_REF: lean_obj::Obj = "l_Lean_Meta_simpExtensionMapRef";
                    }
                }
                pub mod simproc {
                    lean_obj::global! {
                        /// `Lean.Meta.Simp.instInhabitedSimprocDeclExtState`
                        pub static INST_INHABITED_SIMPROC_DECL_EXT_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::simp::simproc::SimprocDeclExtState> = "l_Lean_Meta_Simp_instInhabitedSimprocDeclExtState";
                        /// `Lean.Meta.Simp.instInhabitedSimprocDeclExtState.default`
                        pub static INST_INHABITED_SIMPROC_DECL_EXT_STATE_DEFAULT: lean_types::lean::meta::tactic::simp::simproc::SimprocDeclExtState = "l_Lean_Meta_Simp_instInhabitedSimprocDeclExtState_default";
                        pub static SIMPROCS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Simp_simprocs";
                        /// `Lean.Meta.Simp.builtinSimprocsRef`
                        pub static BUILTIN_SIMPROCS_REF: lean_obj::Obj = "l_Lean_Meta_Simp_builtinSimprocsRef";
                        /// `Lean.Meta.Simp.instBEqSimprocEntry`
                        pub static INST_B_EQ_SIMPROC_ENTRY: lean_types::init::prelude::BEq<lean_types::lean::meta::tactic::simp::types::SimprocEntry> = "l_Lean_Meta_Simp_instBEqSimprocEntry";
                        /// `Lean.Meta.Simp.builtinSimprocDeclsRef`
                        pub static BUILTIN_SIMPROC_DECLS_REF: lean_obj::Obj = "l_Lean_Meta_Simp_builtinSimprocDeclsRef";
                        /// `Lean.Meta.Simp.simprocExtensionMapRef`
                        pub static SIMPROC_EXTENSION_MAP_REF: lean_obj::Obj = "l_Lean_Meta_Simp_simprocExtensionMapRef";
                        /// `Lean.Meta.Simp.simprocSEvalExtension`
                        pub static SIMPROC_S_EVAL_EXTENSION: lean_types::lean::scoped_env_extension::ScopedEnvExtension<lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry, lean_types::lean::meta::tactic::simp::types::SimprocEntry, lean_types::lean::meta::tactic::simp::types::Simprocs> = "l_Lean_Meta_Simp_simprocSEvalExtension";
                        /// `Lean.Meta.Simp.builtinSEvalprocsRef`
                        pub static BUILTIN_S_EVALPROCS_REF: lean_obj::Obj = "l_Lean_Meta_Simp_builtinSEvalprocsRef";
                        /// `Lean.Meta.Simp.simprocDeclExt`
                        pub static SIMPROC_DECL_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::lean::meta::tactic::simp::simproc::SimprocDecl, lean_types::lean::meta::tactic::simp::simproc::SimprocDecl, lean_types::lean::meta::tactic::simp::simproc::SimprocDeclExtState> = "l_Lean_Meta_Simp_simprocDeclExt";
                        /// `Lean.Meta.Simp.simprocExtension`
                        pub static SIMPROC_EXTENSION: lean_types::lean::scoped_env_extension::ScopedEnvExtension<lean_types::lean::meta::tactic::simp::types::SimprocOLeanEntry, lean_types::lean::meta::tactic::simp::types::SimprocEntry, lean_types::lean::meta::tactic::simp::types::Simprocs> = "l_Lean_Meta_Simp_simprocExtension";
                    }
                }
                pub mod types {
                    lean_obj::global! {
                        pub static INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_Simp_backward_dsimp_instances";
                        /// `Lean.Meta.Simp.instInhabitedStats.default`
                        pub static INST_INHABITED_STATS_DEFAULT: lean_types::lean::meta::tactic::simp::types::Stats = "l_Lean_Meta_Simp_instInhabitedStats_default";
                        /// `Lean.Meta.Simp.instInhabitedUsedSimps.default`
                        pub static INST_INHABITED_USED_SIMPS_DEFAULT: lean_types::lean::meta::tactic::simp::types::UsedSimps = "l_Lean_Meta_Simp_instInhabitedUsedSimps_default";
                        /// `Lean.Meta.Simp.instInhabitedSimprocs.default`
                        pub static INST_INHABITED_SIMPROCS_DEFAULT: lean_types::lean::meta::tactic::simp::types::Simprocs = "l_Lean_Meta_Simp_instInhabitedSimprocs_default";
                        /// `Lean.Meta.Simp.instInhabitedSimprocs`
                        pub static INST_INHABITED_SIMPROCS: lean_types::init::prelude::Inhabited<lean_types::lean::meta::tactic::simp::types::Simprocs> = "l_Lean_Meta_Simp_instInhabitedSimprocs";
                        /// `Lean.Meta.Simp.instInhabitedDiagnostics.default`
                        pub static INST_INHABITED_DIAGNOSTICS_DEFAULT: lean_types::lean::meta::tactic::simp::types::Diagnostics = "l_Lean_Meta_Simp_instInhabitedDiagnostics_default";
                    }
                }
            }
            pub mod split {
                lean_obj::global! {
                    /// `Lean.Meta.Split.discrGenExId`
                    pub static DISCR_GEN_EX_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_Meta_Split_discrGenExId";
                }
            }
            pub mod split_if {
                lean_obj::global! {
                    pub static BACKWARD_SPLIT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_split";
                }
            }
            pub mod symm {
                lean_obj::global! {
                    /// `Lean.Meta.Symm.symmExt`
                    pub static SYMM_EXT: lean_obj::Obj = "l_Lean_Meta_Symm_symmExt";
                }
            }
            pub mod util {
                lean_obj::global! {
                    pub static SKIP_ASSIGNED_INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_tactic_skipAssignedInstances";
                    pub static DEBUG_TERMINAL_TACTICS_AS_SORRY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_debug_terminalTacticsAsSorry";
                }
            }
        }
        pub mod try_this {
            lean_obj::global! {
                pub static FORMAT_INPUT_WIDTH: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Meta_Tactic_TryThis_format_inputWidth";
            }
        }
        pub mod unification_hint {
            lean_obj::global! {
                /// `Lean.Meta.unificationHintExtension`
                pub static UNIFICATION_HINT_EXTENSION: lean_obj::Obj = "l_Lean_Meta_unificationHintExtension";
                /// `_private.Lean.Meta.UnificationHint.0.Lean.Meta.config`
                pub static CONFIG: lean_types::lean::meta::basic::ConfigWithKey = "l___private_Lean_Meta_UnificationHint_0__Lean_Meta_config";
            }
        }
        pub mod whnf {
            lean_obj::global! {
                pub static SMART_UNFOLDING: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_smartUnfolding";
                pub static REDUCIBLE_CLASS_FIELD: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_whnf_reducibleClassField";
                /// `Lean.Meta.structuralRecArgPosExt`
                pub static STRUCTURAL_REC_ARG_POS_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_obj::Obj> = "l_Lean_Meta_structuralRecArgPosExt";
            }
        }
        pub mod wrap_instance {
            lean_obj::global! {
                pub static BACKWARD_INFER_INSTANCE_AS_WRAP: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_inferInstanceAs_wrap";
                pub static BACKWARD_INFER_INSTANCE_AS_WRAP_DATA: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_inferInstanceAs_wrap_data";
                pub static BACKWARD_INFER_INSTANCE_AS_WRAP_INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_inferInstanceAs_wrap_instances";
                pub static BACKWARD_INFER_INSTANCE_AS_WRAP_REUSE_SUB_INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Meta_backward_inferInstanceAs_wrap_reuseSubInstances";
            }
        }
    }
    pub mod metavar_context {
        lean_obj::global! {
            /// `Lean.instInhabitedMetavarContext`
            pub static INST_INHABITED_METAVAR_CONTEXT: lean_types::init::prelude::Inhabited<lean_types::lean::metavar_context::MetavarContext> = "l_Lean_instInhabitedMetavarContext";
        }
    }
    pub mod modifiers {
        lean_obj::global! {
            /// `Lean.protectedExt`
            pub static PROTECTED_EXT: lean_obj::Obj = "l_Lean_protectedExt";
        }
    }
    pub mod namespace {
        lean_obj::global! {
            /// `_private.Lean.Namespace.0.Lean.namespacesExt`
            pub static NAMESPACES_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::init::prelude::Name, lean_types::init::prelude::Name, lean_types::lean::data::s_map::SMap<lean_types::init::prelude::Name, lean_types::Boxed<lean_types::lean::environment::Visibility>>> = "l___private_Lean_Namespace_0__Lean_namespacesExt";
        }
    }
    pub mod original_const_kind {
        lean_obj::global! {
            /// `_private.Lean.OriginalConstKind.0.Lean.privateConstKindsExt`
            pub static PRIVATE_CONST_KINDS_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::Boxed<lean_types::lean::environment::ConstantKind>> = "l___private_Lean_OriginalConstKind_0__Lean_privateConstKindsExt";
        }
    }
    pub mod parser {
        pub mod attr {
            lean_obj::global! {
                /// `Lean.Parser.Attr.externEntry`
                pub static EXTERN_ENTRY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Attr_externEntry";
            }
        }
        pub mod basic {
            lean_obj::global! {
                /// `Lean.Parser.pushNone`
                pub static PUSH_NONE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_pushNone";
                /// `Lean.Parser.nameLitNoAntiquot`
                pub static NAME_LIT_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_nameLitNoAntiquot";
                /// `Lean.Parser.hexnumNoAntiquot`
                pub static HEXNUM_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_hexnumNoAntiquot";
                /// `Lean.Parser.fieldIdx`
                pub static FIELD_IDX: lean_types::lean::parser::types::Parser = "l_Lean_Parser_fieldIdx";
                /// `Lean.Parser.categoryParserFnExtension`
                pub static CATEGORY_PARSER_FN_EXTENSION: lean_types::lean::environment::EnvExtension<lean_obj::Obj> = "l_Lean_Parser_categoryParserFnExtension";
                /// `Lean.Parser.epsilonInfo`
                pub static EPSILON_INFO: lean_types::lean::parser::types::ParserInfo = "l_Lean_Parser_epsilonInfo";
                /// `Lean.Parser.hygieneInfoNoAntiquot`
                pub static HYGIENE_INFO_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_hygieneInfoNoAntiquot";
                /// `Lean.Parser.charLitNoAntiquot`
                pub static CHAR_LIT_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_charLitNoAntiquot";
                /// `Lean.Parser.rawIdentNoAntiquot`
                pub static RAW_IDENT_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_rawIdentNoAntiquot";
                /// `Lean.Parser.checkNoImmediateColon`
                pub static CHECK_NO_IMMEDIATE_COLON: lean_types::lean::parser::types::Parser = "l_Lean_Parser_checkNoImmediateColon";
                /// `Lean.Parser.numLitNoAntiquot`
                pub static NUM_LIT_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_numLitNoAntiquot";
                /// `Lean.Parser.antiquotNestedExpr`
                pub static ANTIQUOT_NESTED_EXPR: lean_types::lean::parser::types::Parser = "l_Lean_Parser_antiquotNestedExpr";
                /// `Lean.Parser.skip`
                pub static SKIP: lean_types::lean::parser::types::Parser = "l_Lean_Parser_skip";
                /// `Lean.Parser.scientificLitNoAntiquot`
                pub static SCIENTIFIC_LIT_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_scientificLitNoAntiquot";
                /// `Lean.Parser.strLitNoAntiquot`
                pub static STR_LIT_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_strLitNoAntiquot";
                /// `Lean.Parser.antiquotExpr`
                pub static ANTIQUOT_EXPR: lean_types::lean::parser::types::Parser = "l_Lean_Parser_antiquotExpr";
                /// `Lean.Parser.identNoAntiquot`
                pub static IDENT_NO_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_identNoAntiquot";
                /// `Lean.Parser.categoryParserFnRef`
                pub static CATEGORY_PARSER_FN_REF: lean_obj::Obj = "l_Lean_Parser_categoryParserFnRef";
            }
        }
        pub mod command {
            lean_obj::global! {
                /// `Lean.Parser.Command.openRenamingItem`
                pub static OPEN_RENAMING_ITEM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_openRenamingItem";
                /// `Lean.Parser.Command.structImplicitBinder`
                pub static STRUCT_IMPLICIT_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structImplicitBinder";
                /// `_private.Lean.Parser.Command.0.Lean.Parser.Command.skipUntilWsOrDelim`
                pub static SKIP_UNTIL_WS_OR_DELIM: lean_types::lean::parser::types::Parser = "l___private_Lean_Parser_Command_0__Lean_Parser_Command_skipUntilWsOrDelim";
                /// `Lean.Parser.Command.initializeKeyword`
                pub static INITIALIZE_KEYWORD: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_initializeKeyword";
                /// `Lean.Parser.Command.classTk`
                pub static CLASS_TK: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_classTk";
                /// `Lean.Parser.Command.declId`
                pub static DECL_ID: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_declId";
                /// `Lean.Parser.Command.extends`
                pub static EXTENDS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_extends";
                /// `Lean.Parser.Command.ctor`
                pub static CTOR: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_ctor";
                /// `Lean.Parser.Command.declValEqns`
                pub static DECL_VAL_EQNS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_declValEqns";
                /// `Lean.Parser.Command.classInductive`
                pub static CLASS_INDUCTIVE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_classInductive";
                /// `Lean.Parser.Command.optDefDeriving`
                pub static OPT_DEF_DERIVING: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_optDefDeriving";
                /// `Lean.Parser.Command.theorem`
                pub static THEOREM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_theorem";
                /// `Lean.Parser.Command.inductive`
                pub static INDUCTIVE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_inductive";
                /// `Lean.Parser.Command.declVal`
                pub static DECL_VAL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_declVal";
                /// `Lean.Parser.Command.structure`
                pub static STRUCTURE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structure";
                /// `Lean.Parser.Command.meta`
                pub static META: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_meta";
                /// `Lean.Parser.Command.openSimple`
                pub static OPEN_SIMPLE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_openSimple";
                /// `Lean.Parser.Command.structInstBinder`
                pub static STRUCT_INST_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structInstBinder";
                /// `Lean.Parser.Command.optDeclSig`
                pub static OPT_DECL_SIG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_optDeclSig";
                /// `Lean.Parser.Command.monotonicityBy`
                pub static MONOTONICITY_BY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_monotonicityBy";
                /// `Lean.Parser.Term.quot`
                pub static TERM_QUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_quot";
                /// `Lean.Parser.Command.declSig`
                pub static DECL_SIG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_declSig";
                /// `Lean.Parser.Command.structFields`
                pub static STRUCT_FIELDS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structFields";
                /// `Lean.Parser.Command.axiom`
                pub static AXIOM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_axiom";
                /// `Lean.Parser.Command.requiresClause`
                pub static REQUIRES_CLAUSE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_requiresClause";
                /// `Lean.Parser.Command.computedFields`
                pub static COMPUTED_FIELDS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_computedFields";
                /// `Lean.Parser.Command.derivingClasses`
                pub static DERIVING_CLASSES: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_derivingClasses";
                /// `Lean.Parser.Command.abbrev`
                pub static ABBREV: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_abbrev";
                /// `Lean.Parser.Command.opaque`
                pub static OPAQUE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_opaque";
                /// `Lean.Parser.Command.computedField`
                pub static COMPUTED_FIELD: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_computedField";
                /// `Lean.Parser.Command.whereStructInst`
                pub static WHERE_STRUCT_INST: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_whereStructInst";
                /// `Lean.Parser.Command.openDecl`
                pub static OPEN_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_openDecl";
                /// `Lean.Parser.Command.openOnly`
                pub static OPEN_ONLY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_openOnly";
                /// `Lean.Parser.Command.structCtor`
                pub static STRUCT_CTOR: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structCtor";
                /// `Lean.Parser.Command.declBody`
                pub static DECL_BODY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_declBody";
                /// `Lean.Parser.Command.declModifiersF`
                pub static DECL_MODIFIERS_F: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_declModifiersF";
                /// `Lean.Parser.Command.openScoped`
                pub static OPEN_SCOPED: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_openScoped";
                /// `Lean.Parser.Command.sectionHeader`
                pub static SECTION_HEADER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_sectionHeader";
                /// `Lean.Parser.Command.definition`
                pub static DEFINITION: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_definition";
                /// `Lean.Parser.Command.defTypeSpec`
                pub static DEF_TYPE_SPEC: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_defTypeSpec";
                /// `Lean.Parser.Command.structExplicitBinder`
                pub static STRUCT_EXPLICIT_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structExplicitBinder";
                /// `Lean.Parser.Command.declModifiersT`
                pub static DECL_MODIFIERS_T: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_declModifiersT";
                /// `Lean.Parser.Command.optNamedPrio`
                pub static OPT_NAMED_PRIO: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_optNamedPrio";
                /// `Lean.Parser.Command.private`
                pub static PRIVATE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_private";
                /// `Lean.Parser.Command.unsafe`
                pub static R_UNSAFE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_unsafe";
                /// `Lean.Parser.Command.public`
                pub static PUBLIC: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_public";
                /// `Lean.Parser.Command.noncomputable`
                pub static NONCOMPUTABLE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_noncomputable";
                /// `Lean.Parser.Command.instance`
                pub static INSTANCE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_instance";
                /// `Lean.Parser.Command.throwsClause`
                pub static THROWS_CLAUSE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_throwsClause";
                /// `Lean.Parser.Command.coinductive`
                pub static COINDUCTIVE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_coinductive";
                /// `Lean.Parser.Command.nonrec`
                pub static NONREC: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_nonrec";
                /// `Lean.Parser.Command.contractDeclVal`
                pub static CONTRACT_DECL_VAL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_contractDeclVal";
                /// `Lean.Parser.Command.namedPrio`
                pub static NAMED_PRIO: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_namedPrio";
                /// `Lean.Parser.Command.declValSimple`
                pub static DECL_VAL_SIMPLE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_declValSimple";
                /// `Lean.Parser.Command.openRenaming`
                pub static OPEN_RENAMING: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_openRenaming";
                /// `Lean.Parser.Command.eraseAttr`
                pub static ERASE_ATTR: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_eraseAttr";
                /// `Lean.Parser.Command.structParent`
                pub static STRUCT_PARENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structParent";
                /// `Lean.Parser.Command.set_option`
                pub static COMMAND_SET_OPTION: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_set__option";
                /// `Lean.Parser.Command.protected`
                pub static PROTECTED: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_protected";
                /// `Lean.Parser.Command.partial`
                pub static PARTIAL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_partial";
                /// `Lean.Parser.Command.optionValue`
                pub static OPTION_VALUE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_optionValue";
                /// `Lean.Parser.Command.structSimpleBinder`
                pub static STRUCT_SIMPLE_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structSimpleBinder";
                /// `Lean.Parser.Command.example`
                pub static EXAMPLE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_example";
                /// `Lean.Parser.Command.ensuresClause`
                pub static ENSURES_CLAUSE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_ensuresClause";
                /// `Lean.Parser.Command.optDeriving`
                pub static OPT_DERIVING: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_optDeriving";
                /// `Lean.Parser.Command.structureTk`
                pub static STRUCTURE_TK: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_structureTk";
                /// `Lean.Parser.Command.givenClause`
                pub static GIVEN_CLAUSE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_givenClause";
                /// `Lean.Parser.Command.derivingClass`
                pub static DERIVING_CLASS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_derivingClass";
                /// `Lean.Parser.Command.visibility`
                pub static VISIBILITY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_visibility";
                /// `Lean.Parser.Command.openHiding`
                pub static OPEN_HIDING: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_openHiding";
            }
        }
        pub mod extension {
            lean_obj::global! {
                /// `Lean.Parser.aliasExtension`
                pub static ALIAS_EXTENSION: lean_types::lean::environment::EnvExtension<lean_obj::Obj> = "l_Lean_Parser_aliasExtension";
                /// `Lean.Parser.builtinTokenTable`
                pub static BUILTIN_TOKEN_TABLE: lean_obj::Obj = "l_Lean_Parser_builtinTokenTable";
                /// `Lean.Parser.ParserExtension.instInhabitedState`
                pub static INST_INHABITED_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::parser::extension::State> = "l_Lean_Parser_ParserExtension_instInhabitedState";
                /// `Lean.Parser.ParserExtension.instInhabitedState.default`
                pub static INST_INHABITED_STATE_DEFAULT: lean_types::lean::parser::extension::State = "l_Lean_Parser_ParserExtension_instInhabitedState_default";
                /// `Lean.Parser.builtinParserCategoriesRef`
                pub static BUILTIN_PARSER_CATEGORIES_REF: lean_obj::Obj = "l_Lean_Parser_builtinParserCategoriesRef";
                /// `Lean.Parser.builtinSyntaxNodeKindSetRef`
                pub static BUILTIN_SYNTAX_NODE_KIND_SET_REF: lean_obj::Obj = "l_Lean_Parser_builtinSyntaxNodeKindSetRef";
                /// `Lean.Parser.parserAlias2kindRef`
                pub static PARSER_ALIAS2KIND_REF: lean_obj::Obj = "l_Lean_Parser_parserAlias2kindRef";
                /// `Lean.Parser.parserExtension`
                pub static PARSER_EXTENSION: lean_types::lean::scoped_env_extension::ScopedEnvExtension<lean_types::lean::parser::extension::OLeanEntry, lean_types::lean::parser::extension::Entry, lean_types::lean::parser::extension::State> = "l_Lean_Parser_parserExtension";
                /// `Lean.Parser.parserAliases2infoRef`
                pub static PARSER_ALIASES2INFO_REF: lean_obj::Obj = "l_Lean_Parser_parserAliases2infoRef";
                /// `Lean.Parser.parserAttributeHooks`
                pub static PARSER_ATTRIBUTE_HOOKS: lean_obj::Obj = "l_Lean_Parser_parserAttributeHooks";
                /// `Lean.Parser.parserAliasesRef`
                pub static PARSER_ALIASES_REF: lean_obj::Obj = "l_Lean_Parser_parserAliasesRef";
                pub static INTERNAL_PARSE_QUOT_WITH_CURRENT_STAGE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_Parser_internal_parseQuotWithCurrentStage";
            }
        }
        pub mod extra {
            lean_obj::global! {
                /// `Lean.Parser.identWithPartialTrailingDot`
                pub static IDENT_WITH_PARTIAL_TRAILING_DOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_identWithPartialTrailingDot";
                /// `Lean.Parser.ppHardLineUnlessUngrouped`
                pub static PP_HARD_LINE_UNLESS_UNGROUPED: lean_types::lean::parser::types::Parser = "l_Lean_Parser_ppHardLineUnlessUngrouped";
                /// `Lean.Parser.strLit`
                pub static STR_LIT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_strLit";
                /// `Lean.Parser.hygieneInfo`
                pub static HYGIENE_INFO: lean_types::lean::parser::types::Parser = "l_Lean_Parser_hygieneInfo";
                /// `Lean.Parser.ppSpace`
                pub static PP_SPACE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_ppSpace";
                /// `Lean.Parser.nameLit`
                pub static NAME_LIT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_nameLit";
                /// `Lean.Parser.ppAllowUngrouped`
                pub static PP_ALLOW_UNGROUPED: lean_types::lean::parser::types::Parser = "l_Lean_Parser_ppAllowUngrouped";
                /// `Lean.Parser.ppHardSpace`
                pub static PP_HARD_SPACE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_ppHardSpace";
                /// `Lean.Parser.charLit`
                pub static CHAR_LIT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_charLit";
                /// `Lean.Parser.rawIdent`
                pub static RAW_IDENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_rawIdent";
                /// `Lean.Parser.scientificLit`
                pub static SCIENTIFIC_LIT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_scientificLit";
                /// `Lean.Parser.ppLine`
                pub static PP_LINE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_ppLine";
                /// `Lean.Parser.hexnum`
                pub static HEXNUM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_hexnum";
                /// `Lean.Parser.ident`
                pub static IDENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_ident";
                /// `Lean.Parser.numLit`
                pub static NUM_LIT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_numLit";
            }
        }
        pub mod module {
            lean_obj::global! {
                /// `Lean.Parser.instInhabitedModuleParserState.default`
                pub static DEFAULT: lean_types::lean::parser::module::ModuleParserState = "l_Lean_Parser_instInhabitedModuleParserState_default";
            }
            pub mod syntax {
                lean_obj::global! {
                    /// `Lean.Parser.Module.import`
                    pub static IMPORT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Module_import";
                    /// `Lean.Parser.Module.all`
                    pub static ALL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Module_all";
                    /// `Lean.Parser.Module.public`
                    pub static PUBLIC: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Module_public";
                    /// `Lean.Parser.Module.header`
                    pub static HEADER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Module_header";
                    /// `Lean.Parser.Module.moduleTk`
                    pub static MODULE_TK: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Module_moduleTk";
                    /// `Lean.Parser.Module.meta`
                    pub static META: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Module_meta";
                    /// `Lean.Parser.Module.prelude`
                    pub static PRELUDE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Module_prelude";
                }
            }
        }
        pub mod r#do {
            lean_obj::global! {
                /// `Lean.Parser.Term.elseIf`
                pub static ELSE_IF: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_elseIf";
                /// `Lean.Parser.Term.optMetaFalse`
                pub static OPT_META_FALSE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_optMetaFalse";
                /// `Lean.Parser.Term.doSeq`
                pub static DO_SEQ: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doSeq";
                /// `Lean.Parser.Term.letIdDeclNoBinders`
                pub static LET_ID_DECL_NO_BINDERS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letIdDeclNoBinders";
                /// `Lean.Parser.Term.doCatch`
                pub static DO_CATCH: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doCatch";
                /// `Lean.Parser.Term.doIfLet`
                pub static DO_IF_LET: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doIfLet";
                /// `Lean.Parser.Term.doSeqItem`
                pub static DO_SEQ_ITEM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doSeqItem";
                /// `Lean.Parser.Term.doCatchMatch`
                pub static DO_CATCH_MATCH: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doCatchMatch";
                /// `Lean.Parser.Term.doIfCond`
                pub static DO_IF_COND: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doIfCond";
                /// `Lean.Parser.Term.doSeqIndent`
                pub static DO_SEQ_INDENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doSeqIndent";
                /// `Lean.Parser.Term.leftArrow`
                pub static LEFT_ARROW: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_leftArrow";
                /// `Lean.Parser.Term.doMatchAlts`
                pub static DO_MATCH_ALTS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doMatchAlts";
                /// `Lean.Parser.Term.dependentParam`
                pub static DEPENDENT_PARAM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_dependentParam";
                /// `Lean.Parser.Term.termBeforeDo`
                pub static TERM_BEFORE_DO: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_termBeforeDo";
                /// `Lean.Parser.Term.notFollowedByRedefinedTermToken`
                pub static NOT_FOLLOWED_BY_REDEFINED_TERM_TOKEN: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_notFollowedByRedefinedTermToken";
                /// `Lean.Parser.Term.doMatchExprAlts`
                pub static DO_MATCH_EXPR_ALTS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doMatchExprAlts";
                /// `Lean.Parser.Term.doForDecl`
                pub static DO_FOR_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doForDecl";
                /// `Lean.Parser.Term.doLoopDecreasing`
                pub static DO_LOOP_DECREASING: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doLoopDecreasing";
                /// `Lean.Parser.Term.doIfProp`
                pub static DO_IF_PROP: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doIfProp";
                /// `Lean.Parser.Term.doSeqBracketed`
                pub static DO_SEQ_BRACKETED: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doSeqBracketed";
                /// `Lean.Parser.Term.doIdDecl`
                pub static DO_ID_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doIdDecl";
                /// `Lean.Parser.Term.doLoopInvariant`
                pub static DO_LOOP_INVARIANT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doLoopInvariant";
                /// `Lean.Parser.Term.doIfLetPure`
                pub static DO_IF_LET_PURE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doIfLetPure";
                /// `Lean.Parser.Term.doIfLetBind`
                pub static DO_IF_LET_BIND: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doIfLetBind";
                /// `Lean.Parser.Term.doPatDecl`
                pub static DO_PAT_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doPatDecl";
                /// `Lean.Parser.Term.doFinally`
                pub static DO_FINALLY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_doFinally";
            }
        }
        pub mod syntax {
            lean_obj::global! {
                /// `Lean.Parser.Command.catBehaviorBoth`
                pub static CAT_BEHAVIOR_BOTH: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_catBehaviorBoth";
                /// `Lean.Parser.Command.postfix`
                pub static POSTFIX: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_postfix";
                /// `Lean.Parser.Command.elabArg`
                pub static ELAB_ARG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_elabArg";
                /// `Lean.Parser.Command.elabTail`
                pub static ELAB_TAIL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_elabTail";
                /// `Lean.Parser.Command.macroTail`
                pub static MACRO_TAIL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_macroTail";
                /// `Lean.Parser.optPrecedence`
                pub static OPT_PRECEDENCE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_optPrecedence";
                /// `Lean.Parser.Command.notationItem`
                pub static NOTATION_ITEM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_notationItem";
                /// `Lean.Parser.Command.catBehavior`
                pub static CAT_BEHAVIOR: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_catBehavior";
                /// `Lean.Parser.Command.macroArg`
                pub static MACRO_ARG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_macroArg";
                /// `Lean.Parser.Syntax.unicodeAtom`
                pub static UNICODE_ATOM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Syntax_unicodeAtom";
                /// `Lean.Parser.Command.identPrec`
                pub static IDENT_PREC: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_identPrec";
                /// `Lean.Parser.Command.infix`
                pub static INFIX: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_infix";
                /// `Lean.Parser.Command.optNamedName`
                pub static OPT_NAMED_NAME: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_optNamedName";
                /// `Lean.Parser.precedence`
                pub static PRECEDENCE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_precedence";
                /// `Lean.Parser.Command.prefix`
                pub static PREFIX: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_prefix";
                /// `Lean.Parser.Command.infixl`
                pub static INFIXL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_infixl";
                /// `Lean.Parser.Command.mixfixKind`
                pub static MIXFIX_KIND: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_mixfixKind";
                /// `Lean.Parser.Command.macroRhs`
                pub static MACRO_RHS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_macroRhs";
                /// `Lean.Parser.Command.catBehaviorSymbol`
                pub static CAT_BEHAVIOR_SYMBOL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_catBehaviorSymbol";
                /// `Lean.Parser.Command.infixr`
                pub static INFIXR: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_infixr";
                /// `Lean.Parser.Command.optKind`
                pub static OPT_KIND: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_optKind";
                /// `Lean.Parser.Command.namedName`
                pub static NAMED_NAME: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_namedName";
            }
        }
        pub mod tactic {
            lean_obj::global! {
                /// `Lean.Parser.Tactic.matchRhs`
                pub static MATCH_RHS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Tactic_matchRhs";
                /// `Lean.Parser.Tactic.matchAlts`
                pub static MATCH_ALTS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Tactic_matchAlts";
            }
            pub mod doc {
                lean_obj::global! {
                    /// `Lean.Parser.Tactic.Doc.knownTacticTagExt`
                    pub static KNOWN_TACTIC_TAG_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_types::Prod<lean_obj::LString, lean_types::Option<lean_obj::LString>>>, lean_types::Prod<lean_types::init::prelude::Name, lean_types::Prod<lean_obj::LString, lean_types::Option<lean_obj::LString>>>, lean_obj::Obj> = "l_Lean_Parser_Tactic_Doc_knownTacticTagExt";
                    /// `Lean.Parser.Tactic.Doc.tacticDocExtExt`
                    pub static TACTIC_DOC_EXT_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_obj::LArray<lean_obj::LString>>, lean_types::Prod<lean_types::init::prelude::Name, lean_obj::LString>, lean_obj::Obj> = "l_Lean_Parser_Tactic_Doc_tacticDocExtExt";
                    /// `Lean.Parser.Tactic.Doc.tacticTagExt`
                    pub static TACTIC_TAG_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_types::init::prelude::Name>, lean_types::Prod<lean_types::init::prelude::Name, lean_types::init::prelude::Name>, lean_obj::Obj> = "l_Lean_Parser_Tactic_Doc_tacticTagExt";
                    /// `Lean.Parser.Tactic.Doc.tacticNameExt`
                    pub static TACTIC_NAME_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_obj::LString>, lean_types::Prod<lean_types::init::prelude::Name, lean_obj::LString>, lean_obj::Obj> = "l_Lean_Parser_Tactic_Doc_tacticNameExt";
                }
            }
        }
        pub mod term {
            lean_obj::global! {
                /// `Lean.Parser.Term.letOptPostponeValue`
                pub static LET_OPT_POSTPONE_VALUE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letOptPostponeValue";
                /// `Lean.Parser.Term.local`
                pub static LOCAL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_local";
                /// `Lean.Parser.Term.letNegOpt`
                pub static LET_NEG_OPT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letNegOpt";
                /// `Lean.Parser.Term.identProjKind`
                pub static IDENT_PROJ_KIND: lean_types::init::prelude::Name = "l_Lean_Parser_Term_identProjKind";
                /// `Lean.Parser.Term.withAnonymousAntiquot`
                pub static WITH_ANONYMOUS_ANTIQUOT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_withAnonymousAntiquot";
                /// `Lean.Parser.Term.whereFinally`
                pub static WHERE_FINALLY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_whereFinally";
                /// `Lean.Parser.Term.byTactic'`
                pub static BY_TACTIC_PRIME: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_byTactic_x27";
                /// `Lean.Parser.Term.showRhs`
                pub static SHOW_RHS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_showRhs";
                /// `Lean.Parser.Term.attributes`
                pub static ATTRIBUTES: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_attributes";
                /// `Lean.Parser.Term.matchExprPat`
                pub static MATCH_EXPR_PAT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_matchExprPat";
                /// `Lean.Parser.Term.letIdLhs`
                pub static LET_ID_LHS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letIdLhs";
                /// `Lean.Parser.Termination.inductiveFixpoint`
                pub static INDUCTIVE_FIXPOINT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Termination_inductiveFixpoint";
                /// `Lean.Parser.Termination.decreasingBy`
                pub static DECREASING_BY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Termination_decreasingBy";
                /// `Lean.Parser.Term.valConfigItem`
                pub static VAL_CONFIG_ITEM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_valConfigItem";
                /// `Lean.Parser.Term.matchAltsWhereDecls`
                pub static MATCH_ALTS_WHERE_DECLS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_matchAltsWhereDecls";
                /// `Lean.Parser.Term.whereDecls`
                pub static WHERE_DECLS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_whereDecls";
                /// `Lean.Parser.Termination.coinductiveFixpoint`
                pub static COINDUCTIVE_FIXPOINT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Termination_coinductiveFixpoint";
                /// `Lean.Parser.Term.macroDollarArg`
                pub static MACRO_DOLLAR_ARG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_macroDollarArg";
                /// `Lean.Parser.Term.funBinder`
                pub static FUN_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_funBinder";
                /// `Lean.Parser.Term.falseVal`
                pub static FALSE_VAL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_falseVal";
                /// `Lean.Parser.Term.letConfigItem`
                pub static LET_CONFIG_ITEM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letConfigItem";
                /// `Lean.Parser.Term.trueVal`
                pub static TRUE_VAL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_trueVal";
                /// `Lean.Parser.Term.posConfigItem`
                pub static POS_CONFIG_ITEM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_posConfigItem";
                /// `Lean.Parser.Term.motive`
                pub static MOTIVE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_motive";
                /// `Lean.Parser.Term.letEqnsDecl`
                pub static LET_EQNS_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letEqnsDecl";
                /// `Lean.Parser.Term.hygienicLParen`
                pub static HYGIENIC_L_PAREN: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_hygienicLParen";
                /// `Lean.Parser.Term.attrInstance`
                pub static ATTR_INSTANCE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_attrInstance";
                /// `Lean.Parser.Term.generalizingParam`
                pub static GENERALIZING_PARAM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_generalizingParam";
                /// `Lean.Parser.Term.negConfigItem`
                pub static NEG_CONFIG_ITEM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_negConfigItem";
                /// `Lean.Parser.Term.paren`
                pub static PAREN: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_paren";
                /// `Lean.Parser.Term.attrKind`
                pub static ATTR_KIND: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_attrKind";
                /// `Lean.Parser.Term.letDecl`
                pub static LET_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letDecl";
                /// `Lean.Parser.Term.macroArg`
                pub static MACRO_ARG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_macroArg";
                /// `Lean.Parser.Termination.suffix`
                pub static SUFFIX: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Termination_suffix";
                /// `Lean.Parser.Term.funStrictImplicitBinder`
                pub static FUN_STRICT_IMPLICIT_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_funStrictImplicitBinder";
                /// `Lean.Parser.Command.docComment`
                pub static DOC_COMMENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_docComment";
                /// `Lean.Parser.Term.letRecDecls`
                pub static LET_REC_DECLS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letRecDecls";
                /// `Lean.Parser.darrow`
                pub static DARROW: lean_types::lean::parser::types::Parser = "l_Lean_Parser_darrow";
                /// `Lean.Parser.Term.matchDiscr`
                pub static MATCH_DISCR: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_matchDiscr";
                /// `Lean.Parser.Term.letOpts`
                pub static LET_OPTS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letOpts";
                /// `Lean.Parser.Command.plainDocComment`
                pub static PLAIN_DOC_COMMENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_plainDocComment";
                /// `Lean.Parser.Term.funImplicitBinder`
                pub static FUN_IMPLICIT_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_funImplicitBinder";
                /// `Lean.Parser.Term.letOptUsedOnly`
                pub static LET_OPT_USED_ONLY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letOptUsedOnly";
                /// `Lean.Parser.Term.letPosOpt`
                pub static LET_POS_OPT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letPosOpt";
                /// `Lean.Parser.Term.optExprPrecedence`
                pub static OPT_EXPR_PRECEDENCE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_optExprPrecedence";
                /// `Lean.Parser.Term.scoped`
                pub static SCOPED: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_scoped";
                /// `Lean.Parser.Term.letIdBinder`
                pub static LET_ID_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letIdBinder";
                /// `Lean.Parser.Term.letOptNondep`
                pub static LET_OPT_NONDEP: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letOptNondep";
                /// `Lean.Parser.Termination.terminationBy`
                pub static TERMINATION_BY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Termination_terminationBy";
                /// `Lean.Parser.Termination.terminationBy?`
                pub static TERMINATION_BY_Q: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Termination_terminationBy_x3f";
                /// `Lean.Parser.Term.explicitUnivSuffix`
                pub static EXPLICIT_UNIV_SUFFIX: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_explicitUnivSuffix";
                /// `Lean.Parser.Term.configItem`
                pub static CONFIG_ITEM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_configItem";
                /// `Lean.Parser.Term.namedArgument`
                pub static NAMED_ARGUMENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_namedArgument";
                /// `Lean.Parser.Term.letId`
                pub static LET_ID: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letId";
                /// `Lean.Parser.Term.letRecDecl`
                pub static LET_REC_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letRecDecl";
                /// `Lean.Parser.Term.sufficesDecl`
                pub static SUFFICES_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_sufficesDecl";
                /// `Lean.Parser.Command.commentBody`
                pub static COMMENT_BODY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_commentBody";
                /// `Lean.Parser.Term.macroLastArg`
                pub static MACRO_LAST_ARG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_macroLastArg";
                /// `Lean.Parser.Term.whereFinallySubsection`
                pub static WHERE_FINALLY_SUBSECTION: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_whereFinallySubsection";
                /// `Lean.Parser.Term.letOptZeta`
                pub static LET_OPT_ZETA: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letOptZeta";
                /// `Lean.Parser.Term.fromTerm`
                pub static FROM_TERM: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_fromTerm";
                /// `Lean.Parser.Term.ident`
                pub static IDENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_ident";
                /// `Lean.Parser.semicolonOrLinebreak`
                pub static SEMICOLON_OR_LINEBREAK: lean_types::lean::parser::types::Parser = "l_Lean_Parser_semicolonOrLinebreak";
                /// `Lean.Parser.Term.letOptGeneralize`
                pub static LET_OPT_GENERALIZE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letOptGeneralize";
                /// `Lean.Parser.Term.argument`
                pub static ARGUMENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_argument";
                /// `Lean.Parser.Term.ellipsis`
                pub static ELLIPSIS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_ellipsis";
                /// `Lean.Parser.Term.basicFun`
                pub static BASIC_FUN: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_basicFun";
                /// `Lean.Parser.Termination.partialFixpoint`
                pub static PARTIAL_FIXPOINT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Termination_partialFixpoint";
                /// `Lean.Parser.Term.optConfig`
                pub static OPT_CONFIG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_optConfig";
                /// `Lean.Parser.Command.versoCommentBody`
                pub static VERSO_COMMENT_BODY: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Command_versoCommentBody";
                /// `Lean.Parser.Term.letIdDecl`
                pub static LET_ID_DECL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letIdDecl";
                /// `Lean.Parser.Term.letConfig`
                pub static LET_CONFIG: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letConfig";
                /// `Lean.Parser.Term.letOptEq`
                pub static LET_OPT_EQ: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_letOptEq";
            }
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Parser.Term.strictImplicitLeftBracket`
                    pub static STRICT_IMPLICIT_LEFT_BRACKET: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_strictImplicitLeftBracket";
                    /// `Lean.Parser.Term.binderDefault`
                    pub static BINDER_DEFAULT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_binderDefault";
                    /// `Lean.Parser.Term.hole`
                    pub static HOLE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_hole";
                    /// `Lean.Parser.Term.typeSpec`
                    pub static TYPE_SPEC: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_typeSpec";
                    /// `Lean.Parser.Term.structInstField`
                    pub static STRUCT_INST_FIELD: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_structInstField";
                    /// `Lean.Parser.Term.binderTactic`
                    pub static BINDER_TACTIC: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_binderTactic";
                    /// `Lean.Parser.Term.binderIdent`
                    pub static BINDER_IDENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_binderIdent";
                    /// `Lean.Parser.Tactic.seq1`
                    pub static SEQ1: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Tactic_seq1";
                    /// `Lean.Parser.Tactic.tacticSeq`
                    pub static TACTIC_SEQ: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Tactic_tacticSeq";
                    /// `Lean.Parser.Term.optIdent`
                    pub static OPT_IDENT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_optIdent";
                    /// `Lean.Parser.Tactic.tacticSeqBracketed`
                    pub static TACTIC_SEQ_BRACKETED: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Tactic_tacticSeqBracketed";
                    /// `Lean.Parser.Term.structInstFieldBinder`
                    pub static STRUCT_INST_FIELD_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_structInstFieldBinder";
                    /// `Lean.Parser.Term.strictImplicitRightBracket`
                    pub static STRICT_IMPLICIT_RIGHT_BRACKET: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_strictImplicitRightBracket";
                    /// `Lean.Parser.Term.optEllipsis`
                    pub static OPT_ELLIPSIS: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_optEllipsis";
                    /// `Lean.Parser.Term.syntheticHole`
                    pub static SYNTHETIC_HOLE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_syntheticHole";
                    /// `Lean.Parser.Term.structInstLVal`
                    pub static STRUCT_INST_L_VAL: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_structInstLVal";
                    /// `Lean.Parser.Term.optTypeForStructInst`
                    pub static OPT_TYPE_FOR_STRUCT_INST: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_optTypeForStructInst";
                    /// `Lean.Parser.Tactic.tacticSeqIndentGt`
                    pub static TACTIC_SEQ_INDENT_GT: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Tactic_tacticSeqIndentGt";
                    /// `Lean.Parser.Term.optType`
                    pub static OPT_TYPE: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_optType";
                    /// `Lean.Parser.Term.instBinder`
                    pub static INST_BINDER: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_instBinder";
                    /// `Lean.Parser.Term.structInstArrayRef`
                    pub static STRUCT_INST_ARRAY_REF: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Term_structInstArrayRef";
                    /// `Lean.Parser.Tactic.tacticSeq1Indented`
                    pub static TACTIC_SEQ1_INDENTED: lean_types::lean::parser::types::Parser = "l_Lean_Parser_Tactic_tacticSeq1Indented";
                }
            }
            pub mod doc {
                lean_obj::global! {
                    /// `Lean.Parser.Term.Doc.recommendedSpellingByNameExt`
                    pub static RECOMMENDED_SPELLING_BY_NAME_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_obj::LArray<lean_types::lean::parser::term::doc::RecommendedSpelling>>, lean_types::Prod<lean_types::lean::parser::term::doc::RecommendedSpelling, lean_obj::LArray<lean_types::init::prelude::Name>>, lean_obj::Obj> = "l_Lean_Parser_Term_Doc_recommendedSpellingByNameExt";
                    /// `Lean.Parser.Term.Doc.recommendedSpellingExt`
                    pub static RECOMMENDED_SPELLING_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::lean::parser::term::doc::RecommendedSpelling, lean_types::lean::parser::term::doc::RecommendedSpelling, lean_obj::LArray<lean_types::lean::parser::term::doc::RecommendedSpelling>> = "l_Lean_Parser_Term_Doc_recommendedSpellingExt";
                }
            }
        }
        pub mod types {
            lean_obj::global! {
                /// `Lean.Parser.argPrec`
                pub static ARG_PREC: lean_obj::Nat = "l_Lean_Parser_argPrec";
                /// `Lean.Parser.maxPrec`
                pub static MAX_PREC: lean_obj::Nat = "l_Lean_Parser_maxPrec";
                /// `Lean.Parser.minPrec`
                pub static MIN_PREC: lean_obj::Nat = "l_Lean_Parser_minPrec";
                /// `Lean.Parser.leadPrec`
                pub static LEAD_PREC: lean_obj::Nat = "l_Lean_Parser_leadPrec";
            }
        }
    }
    pub mod pretty_printer {
        lean_obj::global! {
            pub static PP_EXPR_SIZES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_PrettyPrinter_pp_exprSizes";
        }
        pub mod basic {
            lean_obj::global! {
                /// `Lean.PrettyPrinter.backtrackExceptionId`
                pub static BACKTRACK_EXCEPTION_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_PrettyPrinter_backtrackExceptionId";
            }
        }
        pub mod delaborator {
            pub mod attributes {
                lean_obj::global! {
                    /// `Lean.ppUsingAnonymousConstructorAttr`
                    pub static PP_USING_ANONYMOUS_CONSTRUCTOR_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_ppUsingAnonymousConstructorAttr";
                    /// `Lean.ppNoDotAttr`
                    pub static PP_NO_DOT_ATTR: lean_types::lean::attributes::TagAttribute = "l_Lean_ppNoDotAttr";
                }
            }
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.PrettyPrinter.Delaborator.delabFailureId`
                    pub static DELAB_FAILURE_ID: lean_types::lean::internal_exception_id::InternalExceptionId = "l_Lean_PrettyPrinter_Delaborator_delabFailureId";
                    /// `Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute`
                    pub static APP_UNEXPANDER_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_PrettyPrinter_Delaborator_appUnexpanderAttribute";
                    /// `Lean.PrettyPrinter.Delaborator.delabAttribute`
                    pub static DELAB_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_PrettyPrinter_Delaborator_delabAttribute";
                }
            }
            pub mod options {
                lean_obj::global! {
                    pub static FIELD_NOTATION: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_fieldNotation";
                    pub static MAX_STEPS: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_pp_maxSteps";
                    pub static SORRY_SOURCE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_sorrySource";
                    pub static MVARS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_mvars";
                    pub static NON_CONST: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_motives_nonConst";
                    pub static FULL_NAMES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_fullNames";
                    pub static NOTATION: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_notation";
                    pub static FUN: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_unicode_fun";
                    pub static EXPLICIT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_explicit";
                    pub static BETA: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_beta";
                    pub static GENERALIZED: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_fieldNotation_generalized";
                    pub static DEEP_TERMS_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_pp_deepTerms_threshold";
                    pub static STRUCTURE_INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_structureInstances";
                    pub static PI_BINDER_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_piBinderTypes";
                    pub static R_MATCH: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_match";
                    pub static PP_ALL: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_all";
                    pub static MVARS_WITH_TYPE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_mvars_withType";
                    pub static TAG_APP_FNS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_tagAppFns";
                    pub static DELAYED: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_mvars_delayed";
                    pub static UNIVERSES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_universes";
                    pub static INSTANCE_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_instanceTypes";
                    pub static TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_coercions_types";
                    pub static DEFAULTS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_structureInstances_defaults";
                    pub static NUMERIC_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_numericTypes";
                    pub static PI_BINDER_NAMES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_piBinderNames";
                    pub static INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_instances";
                    pub static STRUCTURE_INSTANCE_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_structureInstanceTypes";
                    pub static DEEP_TERMS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_deepTerms";
                    pub static PI: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_motives_pi";
                    pub static PARENS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_parens";
                    pub static FORALLS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_foralls";
                    pub static PROOFS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_proofs";
                    pub static FUN_BINDER_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_funBinderTypes";
                    pub static COERCIONS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_coercions";
                    pub static MDATA: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_mdata";
                    pub static HYGIENIC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_piBinderNames_hygienic";
                    pub static SAFE_SHADOWING: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_safeShadowing";
                    pub static PROOFS_WITH_TYPE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_proofs_withType";
                    pub static PROOFS_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_pp_proofs_threshold";
                    pub static FVARS_ANONYMOUS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_fvars_anonymous";
                    pub static PRIVATE_NAMES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_privateNames";
                    pub static MOTIVES_ALL: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_motives_all";
                    pub static NAT_LIT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_natLit";
                    pub static LEVELS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_mvars_levels";
                    pub static LET_VAR_TYPES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_letVarTypes";
                    pub static FLATTEN: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_structureInstances_flatten";
                    pub static MVARS_ANONYMOUS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_mvars_anonymous";
                    pub static INSTANTIATE_M_VARS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_instantiateMVars";
                    pub static UNICODE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_unicode";
                }
            }
            pub mod top_down_analyze {
                lean_obj::global! {
                    pub static KNOWS_TYPE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_knowsType";
                    pub static TRUST_SUBST: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_trustSubst";
                    pub static OMIT_MAX: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_omitMax";
                    pub static EXPLICIT_HOLES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_explicitHoles";
                    pub static TRUST_SUBTYPE_MK: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_trustSubtypeMk";
                    pub static TRUST_KNOWN_FO_TYPE2_TYPE_HO_FUNS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_trustKnownFOType2TypeHOFuns";
                    pub static PP_ANALYZE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze";
                    pub static TRUST_ID: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_trustId";
                    pub static TRUST_OF_NAT: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_trustOfNat";
                    pub static CHECK_INSTANCES: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_checkInstances";
                    pub static TYPE_ASCRIPTIONS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_typeAscriptions";
                    pub static TRUST_OF_SCIENTIFIC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_analyze_trustOfScientific";
                }
            }
        }
        pub mod formatter {
            lean_obj::global! {
                /// `Lean.PrettyPrinter.Formatter.formatterAliasesRef`
                pub static FORMATTER_ALIASES_REF: lean_obj::Obj = "l_Lean_PrettyPrinter_Formatter_formatterAliasesRef";
                /// `Lean.PrettyPrinter.combinatorFormatterAttribute`
                pub static COMBINATOR_FORMATTER_ATTRIBUTE: lean_types::lean::parser_compiler::attribute::CombinatorAttribute = "l_Lean_PrettyPrinter_combinatorFormatterAttribute";
                /// `Lean.PrettyPrinter.formatterAttribute`
                pub static FORMATTER_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_PrettyPrinter_formatterAttribute";
                pub static PP_ONELINE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_PrettyPrinter_pp_oneline";
            }
        }
        pub mod parenthesizer {
            lean_obj::global! {
                /// `Lean.PrettyPrinter.categoryParenthesizerAttribute`
                pub static CATEGORY_PARENTHESIZER_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_PrettyPrinter_categoryParenthesizerAttribute";
                /// `Lean.PrettyPrinter.parenthesizerAttribute`
                pub static PARENTHESIZER_ATTRIBUTE: lean_types::lean::keyed_decls_attribute::KeyedDeclsAttribute<lean_obj::Obj> = "l_Lean_PrettyPrinter_parenthesizerAttribute";
                /// `Lean.PrettyPrinter.combinatorParenthesizerAttribute`
                pub static COMBINATOR_PARENTHESIZER_ATTRIBUTE: lean_types::lean::parser_compiler::attribute::CombinatorAttribute = "l_Lean_PrettyPrinter_combinatorParenthesizerAttribute";
                /// `Lean.PrettyPrinter.Parenthesizer.parenthesizerAliasesRef`
                pub static PARENTHESIZER_ALIASES_REF: lean_obj::Obj = "l_Lean_PrettyPrinter_Parenthesizer_parenthesizerAliasesRef";
            }
        }
    }
    pub mod private_name {
        lean_obj::global! {
            /// `Lean.privateHeader`
            pub static PRIVATE_HEADER: lean_types::init::prelude::Name = "l_Lean_privateHeader";
        }
    }
    pub mod proj_fns {
        lean_obj::global! {
            /// `Lean.auxParentProjInfoExt`
            pub static AUX_PARENT_PROJ_INFO_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::proj_fns::AuxParentProjectionInfo> = "l_Lean_auxParentProjInfoExt";
            /// `Lean.projectionFnInfoExt`
            pub static PROJECTION_FN_INFO_EXT: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::lean::proj_fns::ProjectionFunctionInfo> = "l_Lean_projectionFnInfoExt";
            /// `Lean.instInhabitedProjectionFunctionInfo.default`
            pub static INST_INHABITED_PROJECTION_FUNCTION_INFO_DEFAULT: lean_types::lean::proj_fns::ProjectionFunctionInfo = "l_Lean_instInhabitedProjectionFunctionInfo_default";
            /// `Lean.instInhabitedAuxParentProjectionInfo.default`
            pub static INST_INHABITED_AUX_PARENT_PROJECTION_INFO_DEFAULT: lean_types::lean::proj_fns::AuxParentProjectionInfo = "l_Lean_instInhabitedAuxParentProjectionInfo_default";
        }
    }
    pub mod reducibility_attrs {
        lean_obj::global! {
            pub static ALLOW_UNSAFE_REDUCIBILITY: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_allowUnsafeReducibility";
            /// `Lean.reducibilityExtraExt`
            pub static REDUCIBILITY_EXTRA_EXT: lean_obj::Obj = "l_Lean_reducibilityExtraExt";
            /// `Lean.reducibilityCoreExt`
            pub static REDUCIBILITY_CORE_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::Prod<lean_types::init::prelude::Name, lean_types::Boxed<lean_types::lean::reducibility_attrs::ReducibilityStatus>>, lean_types::Prod<lean_types::init::prelude::Name, lean_types::Boxed<lean_types::lean::reducibility_attrs::ReducibilityStatus>>, lean_obj::Obj> = "l_Lean_reducibilityCoreExt";
        }
    }
    pub mod reserved_name_action {
        lean_obj::global! {
            /// `_private.Lean.ReservedNameAction.0.Lean.reservedNameActionsRef`
            pub static RESERVED_NAME_ACTIONS_REF: lean_obj::Obj = "l___private_Lean_ReservedNameAction_0__Lean_reservedNameActionsRef";
        }
    }
    pub mod resolve_name {
        lean_obj::global! {
            /// `Lean.reservedNamePredicatesExt`
            pub static RESERVED_NAME_PREDICATES_EXT: lean_types::lean::environment::EnvExtension<lean_obj::LArray<lean_obj::Obj>> = "l_Lean_reservedNamePredicatesExt";
            pub static PRIVATE_IN_PUBLIC: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_ResolveName_backward_privateInPublic";
            /// `Lean.reservedNamePredicatesRef`
            pub static RESERVED_NAME_PREDICATES_REF: lean_obj::Obj = "l_Lean_reservedNamePredicatesRef";
            /// `_private.Lean.ResolveName.0.Lean.reservedNamePredsRef`
            pub static RESERVED_NAME_PREDS_REF: lean_obj::Obj = "l___private_Lean_ResolveName_0__Lean_reservedNamePredsRef";
            pub static WARN: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_ResolveName_backward_privateInPublic_warn";
            /// `Lean.aliasExtension`
            pub static ALIAS_EXTENSION: lean_obj::Obj = "l_Lean_aliasExtension";
        }
    }
    pub mod runtime {
        lean_obj::global! {
            /// `Lean.usizeSize`
            pub static USIZE_SIZE: lean_obj::Nat = "l_Lean_usizeSize";
            /// `Lean.maxCtorTag`
            pub static MAX_CTOR_TAG: lean_obj::Nat = "l_Lean_maxCtorTag";
            /// `Lean.maxCtorScalarsSize`
            pub static MAX_CTOR_SCALARS_SIZE: lean_obj::Nat = "l_Lean_maxCtorScalarsSize";
            /// `Lean.closureMaxArgs`
            pub static CLOSURE_MAX_ARGS: lean_obj::Nat = "l_Lean_closureMaxArgs";
            /// `Lean.maxCtorNumObjs`
            pub static MAX_CTOR_NUM_OBJS: lean_obj::Nat = "l_Lean_maxCtorNumObjs";
            /// `Lean.maxSmallNat`
            pub static MAX_SMALL_NAT: lean_obj::Nat = "l_Lean_maxSmallNat";
        }
    }
    pub mod scoped_env_extension {
        lean_obj::global! {
            /// `Lean.scopedEnvExtensionsRef`
            pub static SCOPED_ENV_EXTENSIONS_REF: lean_obj::Obj = "l_Lean_scopedEnvExtensionsRef";
        }
    }
    pub mod server {
        pub mod code_actions {
            pub mod attr {
                lean_obj::global! {
                    /// `Lean.CodeAction.builtinCmdCodeActions`
                    pub static BUILTIN_CMD_CODE_ACTIONS: lean_obj::Obj = "l_Lean_CodeAction_builtinCmdCodeActions";
                    /// `Lean.CodeAction.cmdCodeActionExt`
                    pub static CMD_CODE_ACTION_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::lean::server::code_actions::attr::CommandCodeActionEntry, lean_types::Prod<lean_types::lean::server::code_actions::attr::CommandCodeActionEntry, lean_obj::Obj>, lean_types::Prod<lean_obj::LArray<lean_types::lean::server::code_actions::attr::CommandCodeActionEntry>, lean_types::lean::server::code_actions::attr::CommandCodeActions>> = "l_Lean_CodeAction_cmdCodeActionExt";
                    /// `Lean.CodeAction.instInhabitedCommandCodeActions.default`
                    pub static INST_INHABITED_COMMAND_CODE_ACTIONS_DEFAULT: lean_types::lean::server::code_actions::attr::CommandCodeActions = "l_Lean_CodeAction_instInhabitedCommandCodeActions_default";
                    /// `Lean.CodeAction.holeCodeActionExt`
                    pub static HOLE_CODE_ACTION_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::init::prelude::Name, lean_types::Prod<lean_types::init::prelude::Name, lean_obj::Obj>, lean_types::Prod<lean_obj::LArray<lean_types::init::prelude::Name>, lean_obj::LArray<lean_obj::Obj>>> = "l_Lean_CodeAction_holeCodeActionExt";
                }
            }
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Server.instFromJsonCodeActionResolveData`
                    pub static INST_FROM_JSON_CODE_ACTION_RESOLVE_DATA: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::code_actions::basic::CodeActionResolveData> = "l_Lean_Server_instFromJsonCodeActionResolveData";
                    /// `Lean.Server.codeActionProviderExt`
                    pub static CODE_ACTION_PROVIDER_EXT: lean_obj::Obj = "l_Lean_Server_codeActionProviderExt";
                    /// `_private.Lean.Server.CodeActions.Basic.0.Lean.Server.builtinCodeActionProviders`
                    pub static BUILTIN_CODE_ACTION_PROVIDERS: lean_obj::Obj = "l___private_Lean_Server_CodeActions_Basic_0__Lean_Server_builtinCodeActionProviders";
                }
            }
            pub mod unknown_identifier {
                lean_obj::global! {
                    /// `Lean.Server.FileWorker.importAllUnknownIdentifiersProvider`
                    pub static IMPORT_ALL_UNKNOWN_IDENTIFIERS_PROVIDER: lean_types::init::prelude::Name = "l_Lean_Server_FileWorker_importAllUnknownIdentifiersProvider";
                    /// `Lean.Server.FileWorker.importUnknownIdentifiersProvider`
                    pub static IMPORT_UNKNOWN_IDENTIFIERS_PROVIDER: lean_types::init::prelude::Name = "l_Lean_Server_FileWorker_importUnknownIdentifiersProvider";
                }
            }
        }
        pub mod completion {
            pub mod eligible_header_decls {
                lean_obj::global! {
                    /// `Lean.Server.Completion.eligibleHeaderDeclsMutex`
                    pub static ELIGIBLE_HEADER_DECLS_MUTEX: lean_types::lean_std::sync::mutex::Mutex<lean_types::Option<lean_types::lean_std::data::hash_map::basic::HashMap<lean_types::init::prelude::Name, lean_types::lean::server::completion::eligible_header_decls::EligibleDecl>>> = "l_Lean_Server_Completion_eligibleHeaderDeclsMutex";
                }
            }
        }
        pub mod file_source {
            lean_obj::global! {
                /// `Lean.Lsp.instFileSourceRpcReleaseParams`
                pub static INST_FILE_SOURCE_RPC_RELEASE_PARAMS: lean_types::lean::server::file_source::FileSource<lean_types::lean::data::lsp::extra::RpcReleaseParams> = "l_Lean_Lsp_instFileSourceRpcReleaseParams";
                /// `Lean.Lsp.instFileSourceRpcConnectParams`
                pub static INST_FILE_SOURCE_RPC_CONNECT_PARAMS: lean_types::lean::server::file_source::FileSource<lean_types::lean::data::lsp::extra::RpcConnectParams> = "l_Lean_Lsp_instFileSourceRpcConnectParams";
                /// `Lean.Lsp.instFileSourceRpcKeepAliveParams`
                pub static INST_FILE_SOURCE_RPC_KEEP_ALIVE_PARAMS: lean_types::lean::server::file_source::FileSource<lean_types::lean::data::lsp::extra::RpcKeepAliveParams> = "l_Lean_Lsp_instFileSourceRpcKeepAliveParams";
            }
        }
        pub mod file_worker {
            lean_obj::global! {
                /// `Lean.Server.FileWorker.instTypeNameMemorizedInteractiveDiagnostics`
                pub static INST_TYPE_NAME_MEMORIZED_INTERACTIVE_DIAGNOSTICS: lean_types::init::dynamic::TypeName<lean_types::lean::server::file_worker::MemorizedInteractiveDiagnostics> = "l_Lean_Server_FileWorker_instTypeNameMemorizedInteractiveDiagnostics";
                /// `Lean.Server.FileWorker.instInhabitedOutputMessage`
                pub static INST_INHABITED_OUTPUT_MESSAGE: lean_types::init::prelude::Inhabited<lean_types::lean::server::file_worker::OutputMessage> = "l_Lean_Server_FileWorker_instInhabitedOutputMessage";
                /// `_private.Lean.Server.FileWorker.0.Lean.Server.FileWorker.importsLoadedRef`
                pub static IMPORTS_LOADED_REF: lean_obj::Obj = "l___private_Lean_Server_FileWorker_0__Lean_Server_FileWorker_importsLoadedRef";
                pub static SERVER_REPORT_DELAY_MS: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_Server_FileWorker_server_reportDelayMs";
            }
            pub mod semantic_highlighting {
                lean_obj::global! {
                    /// `Lean.Server.FileWorker.keywordSemanticTokenMap`
                    pub static KEYWORD_SEMANTIC_TOKEN_MAP: lean_types::lean_std::data::tree_map::basic::TreeMap<lean_obj::LString, lean_types::Boxed<lean_types::lean::data::lsp::language_features::SemanticTokenType>> = "l_Lean_Server_FileWorker_keywordSemanticTokenMap";
                    /// `Lean.Server.FileWorker.noHighlightKinds`
                    pub static NO_HIGHLIGHT_KINDS: lean_obj::LArray<lean_types::init::prelude::Name> = "l_Lean_Server_FileWorker_noHighlightKinds";
                    /// `Lean.Server.FileWorker.docKinds`
                    pub static DOC_KINDS: lean_obj::LArray<lean_types::init::prelude::Name> = "l_Lean_Server_FileWorker_docKinds";
                }
            }
            pub mod widget_requests {
                lean_obj::global! {
                    /// `Lean.Widget.instFromJsonGetInteractiveDiagnosticsParams`
                    pub static INST_FROM_JSON_GET_INTERACTIVE_DIAGNOSTICS_PARAMS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::file_worker::widget_requests::GetInteractiveDiagnosticsParams> = "l_Lean_Widget_instFromJsonGetInteractiveDiagnosticsParams";
                    /// `Lean.Widget.instToJsonGetInteractiveDiagnosticsParams`
                    pub static INST_TO_JSON_GET_INTERACTIVE_DIAGNOSTICS_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::file_worker::widget_requests::GetInteractiveDiagnosticsParams> = "l_Lean_Widget_instToJsonGetInteractiveDiagnosticsParams";
                }
            }
        }
        pub mod logging {
            lean_obj::global! {
                /// `Lean.Server.Logging.instInhabitedMessageMethod`
                pub static INST_INHABITED_MESSAGE_METHOD: lean_types::init::prelude::Inhabited<lean_types::lean::server::logging::MessageMethod> = "l_Lean_Server_Logging_instInhabitedMessageMethod";
            }
        }
        pub mod references {
            lean_obj::global! {
                /// `Lean.Lsp.RefInfo.empty`
                pub static REF_INFO_EMPTY: lean_types::lean::data::lsp::internal::RefInfo = "l_Lean_Lsp_RefInfo_empty";
                /// `Lean.Server.instInhabitedModuleImport`
                pub static INST_INHABITED_MODULE_IMPORT: lean_types::init::prelude::Inhabited<lean_types::lean::server::references::ModuleImport> = "l_Lean_Server_instInhabitedModuleImport";
                /// `Lean.Server.instFromJsonIlean`
                pub static INST_FROM_JSON_ILEAN: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::references::Ilean> = "l_Lean_Server_instFromJsonIlean";
                /// `Lean.Server.RefInfo.empty`
                pub static REF_INFO_EMPTY_: lean_types::lean::server::references::RefInfo = "l_Lean_Server_RefInfo_empty";
                /// `Lean.Server.instInhabitedModuleImport.default`
                pub static INST_INHABITED_MODULE_IMPORT_DEFAULT: lean_types::lean::server::references::ModuleImport = "l_Lean_Server_instInhabitedModuleImport_default";
                /// `Lean.Server.instToJsonIlean`
                pub static INST_TO_JSON_ILEAN: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::references::Ilean> = "l_Lean_Server_instToJsonIlean";
            }
        }
        pub mod requests {
            lean_obj::global! {
                /// `Lean.Server.requestHandlers`
                pub static REQUEST_HANDLERS: lean_obj::Obj = "l_Lean_Server_requestHandlers";
                /// `Lean.Server.statefulRequestHandlers`
                pub static STATEFUL_REQUEST_HANDLERS: lean_obj::Obj = "l_Lean_Server_statefulRequestHandlers";
                /// `Lean.Server.RequestError.rpcNeedsReconnect`
                pub static RPC_NEEDS_RECONNECT: lean_types::lean::server::requests::RequestError = "l_Lean_Server_RequestError_rpcNeedsReconnect";
                /// `Lean.Server.RequestError.requestCancelled`
                pub static REQUEST_CANCELLED: lean_types::lean::server::requests::RequestError = "l_Lean_Server_RequestError_requestCancelled";
            }
        }
        pub mod rpc {
            pub mod basic {
                lean_obj::global! {
                    /// `Lean.Server.freshWithRpcRefId`
                    pub static FRESH_WITH_RPC_REF_ID: lean_obj::Obj = "l_Lean_Server_freshWithRpcRefId";
                    /// `Lean.Lsp.instBEqRpcRef`
                    pub static INST_B_EQ_RPC_REF: lean_types::init::prelude::BEq<lean_types::Boxed<usize>> = "l_Lean_Lsp_instBEqRpcRef";
                    /// `Lean.Lsp.instHashableRpcRef`
                    pub static INST_HASHABLE_RPC_REF: lean_types::init::prelude::Hashable<lean_types::Boxed<usize>> = "l_Lean_Lsp_instHashableRpcRef";
                    /// `Lean.Lsp.instToJsonRpcWireFormat`
                    pub static INST_TO_JSON_RPC_WIRE_FORMAT: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<lean_types::lean::server::rpc::basic::RpcWireFormat>> = "l_Lean_Lsp_instToJsonRpcWireFormat";
                }
            }
            pub mod request_handling {
                lean_obj::global! {
                    /// `_private.Lean.Server.Rpc.RequestHandling.0.Lean.Server.builtinRpcProcedures`
                    pub static BUILTIN_RPC_PROCEDURES: lean_obj::Obj = "l___private_Lean_Server_Rpc_RequestHandling_0__Lean_Server_builtinRpcProcedures";
                    /// `Lean.Server.userRpcProcedures`
                    pub static USER_RPC_PROCEDURES: lean_types::lean::env_extension::MapDeclarationExtension<lean_types::init::prelude::Name> = "l_Lean_Server_userRpcProcedures";
                }
            }
        }
        pub mod test {
            pub mod cancel {
                lean_obj::global! {
                    /// `Lean.Server.Test.Cancel.syncPromisesRef`
                    pub static SYNC_PROMISES_REF: lean_obj::Obj = "l_Lean_Server_Test_Cancel_syncPromisesRef";
                    /// `Lean.Server.Test.Cancel.testTasksRef`
                    pub static TEST_TASKS_REF: lean_obj::Obj = "l_Lean_Server_Test_Cancel_testTasksRef";
                }
            }
            pub mod runner {
                lean_obj::global! {
                    /// `Lean.Server.Test.Runner.Client.instToJsonMsgEmbed`
                    pub static INST_TO_JSON_MSG_EMBED: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::test::runner::MsgEmbed> = "l_Lean_Server_Test_Runner_Client_instToJsonMsgEmbed";
                    /// `Lean.Server.Test.Runner.Client.instToJsonInteractiveTermGoal`
                    pub static INST_TO_JSON_INTERACTIVE_TERM_GOAL: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::test::runner::InteractiveTermGoal> = "l_Lean_Server_Test_Runner_Client_instToJsonInteractiveTermGoal";
                    /// `Lean.Server.Test.Runner.Client.instToJsonInfoPopup`
                    pub static INST_TO_JSON_INFO_POPUP: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::test::runner::InfoPopup> = "l_Lean_Server_Test_Runner_Client_instToJsonInfoPopup";
                    /// `Lean.Server.Test.Runner.Client.instToJsonInteractiveGoals`
                    pub static INST_TO_JSON_INTERACTIVE_GOALS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::test::runner::InteractiveGoals> = "l_Lean_Server_Test_Runner_Client_instToJsonInteractiveGoals";
                    /// `Lean.Server.Test.Runner.Client.instToJsonHighlightMatchesParams`
                    pub static INST_TO_JSON_HIGHLIGHT_MATCHES_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::test::runner::HighlightMatchesParams> = "l_Lean_Server_Test_Runner_Client_instToJsonHighlightMatchesParams";
                    /// `Lean.Server.Test.Runner.Client.instToJsonHighlightedMsgEmbed`
                    pub static INST_TO_JSON_HIGHLIGHTED_MSG_EMBED: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::test::runner::HighlightedMsgEmbed> = "l_Lean_Server_Test_Runner_Client_instToJsonHighlightedMsgEmbed";
                    /// `Lean.Server.Test.Runner.Client.instToJsonGetGoToLocationParams`
                    pub static INST_TO_JSON_GET_GO_TO_LOCATION_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::test::runner::GetGoToLocationParams> = "l_Lean_Server_Test_Runner_Client_instToJsonGetGoToLocationParams";
                    /// `Lean.Server.Test.Runner.Client.instFromJsonInteractiveGoals`
                    pub static INST_FROM_JSON_INTERACTIVE_GOALS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::test::runner::InteractiveGoals> = "l_Lean_Server_Test_Runner_Client_instFromJsonInteractiveGoals";
                    /// `Lean.Server.Test.Runner.Client.instFromJsonHighlightedMsgEmbed`
                    pub static INST_FROM_JSON_HIGHLIGHTED_MSG_EMBED: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::test::runner::HighlightedMsgEmbed> = "l_Lean_Server_Test_Runner_Client_instFromJsonHighlightedMsgEmbed";
                    /// `Lean.Server.Test.Runner.Client.instFromJsonInteractiveTermGoal`
                    pub static INST_FROM_JSON_INTERACTIVE_TERM_GOAL: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::test::runner::InteractiveTermGoal> = "l_Lean_Server_Test_Runner_Client_instFromJsonInteractiveTermGoal";
                    /// `Lean.Server.Test.Runner.Client.instFromJsonInfoPopup`
                    pub static INST_FROM_JSON_INFO_POPUP: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::test::runner::InfoPopup> = "l_Lean_Server_Test_Runner_Client_instFromJsonInfoPopup";
                    /// `Lean.Server.Test.Runner.instFromJsonGetWidgetsResponse`
                    pub static INST_FROM_JSON_GET_WIDGETS_RESPONSE: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::widget::user_widget::GetWidgetsResponse> = "l_Lean_Server_Test_Runner_instFromJsonGetWidgetsResponse";
                    /// `Lean.Server.Test.Runner.Client.instFromJsonMsgEmbed`
                    pub static INST_FROM_JSON_MSG_EMBED: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::test::runner::MsgEmbed> = "l_Lean_Server_Test_Runner_Client_instFromJsonMsgEmbed";
                    /// `Lean.Server.Test.Runner.Client.instToJsonRpcRef`
                    pub static INST_TO_JSON_RPC_REF: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::Boxed<usize>> = "l_Lean_Server_Test_Runner_Client_instToJsonRpcRef";
                }
            }
        }
        pub mod watchdog {
            lean_obj::global! {
                /// `Lean.Server.Watchdog.mkLeanServerCapabilities`
                pub static MK_LEAN_SERVER_CAPABILITIES: lean_types::lean::data::lsp::capabilities::ServerCapabilities = "l_Lean_Server_Watchdog_mkLeanServerCapabilities";
                /// `Lean.Server.Watchdog.instInhabitedLogMsg`
                pub static INST_INHABITED_LOG_MSG: lean_types::init::prelude::Inhabited<lean_types::lean::server::watchdog::LogMsg> = "l_Lean_Server_Watchdog_instInhabitedLogMsg";
                /// `Lean.Server.Watchdog.instFromJsonCallHierarchyItemData`
                pub static INST_FROM_JSON_CALL_HIERARCHY_ITEM_DATA: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::server::watchdog::CallHierarchyItemData> = "l_Lean_Server_Watchdog_instFromJsonCallHierarchyItemData";
                /// `Lean.Server.Watchdog.instToJsonCallHierarchyItemData`
                pub static INST_TO_JSON_CALL_HIERARCHY_ITEM_DATA: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::server::watchdog::CallHierarchyItemData> = "l_Lean_Server_Watchdog_instToJsonCallHierarchyItemData";
            }
        }
    }
    pub mod setup {
        lean_obj::global! {
            /// `Lean.instFromJsonModuleArtifacts`
            pub static INST_FROM_JSON_MODULE_ARTIFACTS: lean_types::lean::data::json::from_to_json::basic::FromJson<lean_types::lean::setup::ModuleArtifacts> = "l_Lean_instFromJsonModuleArtifacts";
            /// `Lean.instToJsonModuleArtifacts`
            pub static INST_TO_JSON_MODULE_ARTIFACTS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::setup::ModuleArtifacts> = "l_Lean_instToJsonModuleArtifacts";
        }
    }
    pub mod structure {
        lean_obj::global! {
            /// `Lean.instInhabitedStructureState.default`
            pub static INST_INHABITED_STRUCTURE_STATE_DEFAULT: lean_types::lean::structure::StructureState = "l_Lean_instInhabitedStructureState_default";
            /// `_private.Lean.Structure.0.Lean.structureExt`
            pub static STRUCTURE_EXT: lean_types::lean::environment::PersistentEnvExtension<lean_types::lean::structure::StructureInfo, lean_types::lean::structure::StructureInfo, lean_types::Prod<lean_obj::Obj, lean_types::lean::structure::StructureState>> = "l___private_Lean_Structure_0__Lean_structureExt";
            /// `Lean.structureResolutionExt`
            pub static STRUCTURE_RESOLUTION_EXT: lean_types::lean::environment::EnvExtension<lean_types::lean::structure::StructureResolutionState> = "l_Lean_structureResolutionExt";
        }
    }
    pub mod sub_expr {
        lean_obj::global! {
            /// `Lean.SubExpr.Pos.typeCoord`
            pub static TYPE_COORD: lean_obj::Nat = "l_Lean_SubExpr_Pos_typeCoord";
        }
    }
    pub mod to_expr {
        lean_obj::global! {
            /// `Lean.instToExprBool`
            pub static INST_TO_EXPR_BOOL: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<bool>> = "l_Lean_instToExprBool";
            /// `Lean.instToExprUInt8`
            pub static INST_TO_EXPR_U_INT8: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u8>> = "l_Lean_instToExprUInt8";
            /// `Lean.instToExprString`
            pub static INST_TO_EXPR_STRING: lean_types::lean::to_expr::ToExpr<lean_obj::LString> = "l_Lean_instToExprString";
            /// `Lean.instToExprInt8`
            pub static INST_TO_EXPR_INT8: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u8>> = "l_Lean_instToExprInt8";
            /// `Lean.instToExprUInt64`
            pub static INST_TO_EXPR_U_INT64: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u64>> = "l_Lean_instToExprUInt64";
            /// `Lean.instToExprChar`
            pub static INST_TO_EXPR_CHAR: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u32>> = "l_Lean_instToExprChar";
            /// `Lean.instToExprName`
            pub static INST_TO_EXPR_NAME: lean_types::lean::to_expr::ToExpr<lean_types::init::prelude::Name> = "l_Lean_instToExprName";
            /// `Lean.instToExprPreresolved`
            pub static INST_TO_EXPR_PRERESOLVED: lean_types::lean::to_expr::ToExpr<lean_types::init::prelude::Preresolved> = "l_Lean_instToExprPreresolved";
            /// `Lean.instToExprInt64`
            pub static INST_TO_EXPR_INT64: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u64>> = "l_Lean_instToExprInt64";
            /// `Lean.instToExprNat`
            pub static INST_TO_EXPR_NAT: lean_types::lean::to_expr::ToExpr<lean_obj::Nat> = "l_Lean_instToExprNat";
            /// `Lean.instToExprInt`
            pub static INST_TO_EXPR_INT: lean_types::lean::to_expr::ToExpr<lean_obj::Int> = "l_Lean_instToExprInt";
            /// `Lean.instToExprInt32`
            pub static INST_TO_EXPR_INT32: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u32>> = "l_Lean_instToExprInt32";
            /// `Lean.instToExprInt16`
            pub static INST_TO_EXPR_INT16: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u16>> = "l_Lean_instToExprInt16";
            /// `Lean.instToExprUInt16`
            pub static INST_TO_EXPR_U_INT16: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u16>> = "l_Lean_instToExprUInt16";
            /// `Lean.instToExprUInt32`
            pub static INST_TO_EXPR_U_INT32: lean_types::lean::to_expr::ToExpr<lean_types::Boxed<u32>> = "l_Lean_instToExprUInt32";
        }
    }
    pub mod util {
        pub mod collect_f_vars {
            lean_obj::global! {
                /// `Lean.CollectFVars.instInhabitedState`
                pub static INST_INHABITED_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::util::collect_f_vars::State> = "l_Lean_CollectFVars_instInhabitedState";
            }
        }
        pub mod collect_level_m_vars {
            lean_obj::global! {
                /// `Lean.CollectLevelMVars.instInhabitedState`
                pub static INST_INHABITED_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::util::collect_level_m_vars::State> = "l_Lean_CollectLevelMVars_instInhabitedState";
            }
        }
        pub mod collect_level_params {
            lean_obj::global! {
                /// `Lean.CollectLevelParams.instInhabitedState`
                pub static INST_INHABITED_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::util::collect_level_params::State> = "l_Lean_CollectLevelParams_instInhabitedState";
            }
        }
        pub mod collect_m_vars {
            lean_obj::global! {
                /// `Lean.CollectMVars.instInhabitedState`
                pub static INST_INHABITED_STATE: lean_types::init::prelude::Inhabited<lean_types::lean::util::collect_m_vars::State> = "l_Lean_CollectMVars_instInhabitedState";
            }
        }
        pub mod path {
            lean_obj::global! {
                /// `_private.Lean.Util.Path.0.Lean.oleanRootCacheRef`
                pub static OLEAN_ROOT_CACHE_REF: lean_obj::Obj = "l___private_Lean_Util_Path_0__Lean_oleanRootCacheRef";
                /// `Lean.searchPathRef`
                pub static SEARCH_PATH_REF: lean_obj::Obj = "l_Lean_searchPathRef";
            }
        }
        pub mod pp_ext {
            lean_obj::global! {
                /// `Lean.ppExt`
                pub static PP_EXT: lean_types::lean::environment::EnvExtension<lean_types::lean::util::pp_ext::PPFns> = "l_Lean_ppExt";
                /// `Lean.ppFnsRef`
                pub static PP_FNS_REF: lean_obj::Obj = "l_Lean_ppFnsRef";
                /// `Lean.instInhabitedPPFns`
                pub static INST_INHABITED_PP_FNS: lean_types::init::prelude::Inhabited<lean_types::lean::util::pp_ext::PPFns> = "l_Lean_instInhabitedPPFns";
                pub static PP_RAW: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_raw";
                pub static PP_RAW_ON_ERROR: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_rawOnError";
                pub static PP_RAW_MAX_DEPTH: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_pp_raw_maxDepth";
                pub static PP_RAW_SHOW_INFO: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_pp_raw_showInfo";
            }
        }
        pub mod profile {
            lean_obj::global! {
                pub static PROFILER: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_profiler";
                pub static PROFILER_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_profiler_threshold";
            }
        }
        pub mod rec_depth {
            lean_obj::global! {
                pub static MAX_REC_DEPTH: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_maxRecDepth";
            }
        }
        pub mod safe_exponentiation {
            lean_obj::global! {
                pub static THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_exponentiation_threshold";
                pub static SHIFT_LEFT_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_shiftLeft_threshold";
            }
        }
        pub mod share_common {
            lean_obj::global! {
                /// `Lean.ShareCommon.objectFactory`
                pub static OBJECT_FACTORY: lean_obj::Obj = "l_Lean_ShareCommon_objectFactory";
            }
        }
        pub mod trace {
            lean_obj::global! {
                pub static SERVE: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_trace_profiler_serve";
                /// `Lean.checkEmoji`
                pub static CHECK_EMOJI: lean_obj::LString = "l_Lean_checkEmoji";
                /// `Lean.inheritedTraceOptions`
                pub static INHERITED_TRACE_OPTIONS: lean_obj::Obj = "l_Lean_inheritedTraceOptions";
                /// `Lean.crossEmoji`
                pub static CROSS_EMOJI: lean_obj::LString = "l_Lean_crossEmoji";
                pub static OUTPUT: lean_types::lean::data::options::Option<lean_obj::LString> = "l_Lean_trace_profiler_output";
                /// `Lean.instInhabitedTraceState.default`
                pub static INST_INHABITED_TRACE_STATE_DEFAULT: lean_types::lean::util::trace::TraceState = "l_Lean_instInhabitedTraceState_default";
                pub static TRACE_PROFILER: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_trace_profiler";
                pub static TRACE_PROFILER_OUTPUT_PP: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_trace_profiler_output_pp";
                pub static TRACE_PROFILER_THRESHOLD: lean_types::lean::data::options::Option<lean_obj::Nat> = "l_Lean_trace_profiler_threshold";
                pub static TRACE_PROFILER_USE_HEARTBEATS: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l_Lean_trace_profiler_useHeartbeats";
            }
        }
    }
    pub mod widget {
        pub mod diff {
            lean_obj::global! {
                pub static SHOW_TACTIC_DIFF: lean_types::lean::data::options::Option<lean_types::Boxed<bool>> = "l___private_Lean_Widget_Diff_0__Lean_Widget_showTacticDiff";
            }
        }
        pub mod interactive_code {
            lean_obj::global! {
                /// `Lean.Widget.instRpcEncodableSubexprInfo`
                pub static INST_RPC_ENCODABLE_SUBEXPR_INFO: lean_types::lean::server::rpc::basic::RpcEncodable<lean_types::lean::widget::interactive_code::SubexprInfo> = "l_Lean_Widget_instRpcEncodableSubexprInfo";
            }
        }
        pub mod interactive_diagnostic {
            lean_obj::global! {
                /// `Lean.Widget.instRpcEncodableMsgEmbed`
                pub static INST_RPC_ENCODABLE_MSG_EMBED: lean_types::lean::server::rpc::basic::RpcEncodable<lean_types::lean::widget::interactive_diagnostic::MsgEmbed> = "l_Lean_Widget_instRpcEncodableMsgEmbed";
            }
        }
        pub mod user_widget {
            lean_obj::global! {
                /// `Lean.Widget.instToJsonGetWidgetSourceParams`
                pub static INST_TO_JSON_GET_WIDGET_SOURCE_PARAMS: lean_types::lean::data::json::from_to_json::basic::ToJson<lean_types::lean::widget::user_widget::GetWidgetSourceParams> = "l_Lean_Widget_instToJsonGetWidgetSourceParams";
                /// `_private.Lean.Widget.UserWidget.0.Lean.Widget.builtinModulesRef`
                pub static BUILTIN_MODULES_REF: lean_obj::Obj = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_builtinModulesRef";
                /// `_private.Lean.Widget.UserWidget.0.Lean.Widget.moduleRegistry`
                pub static MODULE_REGISTRY: lean_obj::Obj = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_moduleRegistry";
                /// `_private.Lean.Widget.UserWidget.0.Lean.Widget.panelWidgetsExt`
                pub static PANEL_WIDGETS_EXT: lean_obj::Obj = "l___private_Lean_Widget_UserWidget_0__Lean_Widget_panelWidgetsExt";
            }
        }
    }
}
