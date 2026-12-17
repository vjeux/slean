//! Port of the option readers of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/Options.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on lean-obj's safe API: `getPPAll` and the other
//! `getPP*` functions the delaborator consults at every step. Names and defaults come from the
//! registered options themselves.

#![forbid(unsafe_code)]

use crate::lean_globals::lean::pretty_printer::delaborator::options as o;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::{Option as LeanOption, OptionApi, Options};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};

/// `opts.get name defValue` at `Bool`.
pub fn get_bool(opts: &Options, n: &Name, def: bool) -> bool {
    match crate::data::data::options::find_q(opts, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => def,
        },
        None => def,
    }
}

/// `opts.get name defValue` at `Nat`.
pub fn get_nat(opts: &Options, n: &Name, def: &Nat) -> Nat {
    match crate::data::data::options::find_q(opts, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfNat { v } => v.clone(),
            _ => def.clone(),
        },
        None => def.clone(),
    }
}

fn b(opt: &LeanOption<Boxed<bool>>, opts: &Options, def: bool) -> bool {
    get_bool(opts, opt.name(), def)
}

fn dv(opt: &LeanOption<Boxed<bool>>) -> bool {
    opt.def_value().get()
}

fn n(opt: &LeanOption<Nat>, opts: &Options) -> Nat {
    get_nat(opts, opt.name(), opt.def_value())
}

macro_rules! bool_getters {
    ($($(#[$doc:meta])* $name:ident($opts:ident) = $opt:ident, $def:expr;)*) => {
        $( $(#[$doc])* pub fn $name($opts: &Options) -> bool { b(o::$opt.get(), $opts, $def) } )*
    };
}

/// `getPPMaxSteps`.
#[lean_obj::lean_export("Lean.getPPMaxSteps", boxed)]
pub fn get_pp_max_steps(opts: &Options) -> Nat {
    n(
        crate::lean_globals::lean::pretty_printer::delaborator::options::MAX_STEPS.get(),
        opts,
    )
}
/// `getPPProofsThreshold`.
#[lean_obj::lean_export("Lean.getPPProofsThreshold", boxed)]
pub fn get_pp_proofs_threshold(opts: &Options) -> Nat {
    n(
        crate::lean_globals::lean::pretty_printer::delaborator::options::PROOFS_THRESHOLD.get(),
        opts,
    )
}
/// `getPPDeepTermsThreshold`.
#[lean_obj::lean_export("Lean.getPPDeepTermsThreshold", boxed)]
pub fn get_pp_deep_terms_threshold(opts: &Options) -> Nat {
    n(
        crate::lean_globals::lean::pretty_printer::delaborator::options::DEEP_TERMS_THRESHOLD.get(),
        opts,
    )
}

bool_getters! {
    /// `getPPAll`.
    #[lean_obj::lean_export("Lean.getPPAll", boxed)] get_pp_all(x) = PP_ALL, false;
    /// `getPPFunBinderTypes`.
    #[lean_obj::lean_export("Lean.getPPFunBinderTypes", boxed)] get_pp_fun_binder_types(x) = FUN_BINDER_TYPES, get_pp_all(x);
    /// `getPPPiBinderTypes`.
    #[lean_obj::lean_export("Lean.getPPPiBinderTypes", boxed)] get_pp_pi_binder_types(x) = PI_BINDER_TYPES, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::PI_BINDER_TYPES.get());
    /// `getPPPiBinderNames`.
    #[lean_obj::lean_export("Lean.getPPPiBinderNames", boxed)] get_pp_pi_binder_names(x) = PI_BINDER_NAMES, get_pp_all(x);
    /// `getPPPiBinderNamesHygienic`.
    #[lean_obj::lean_export("Lean.getPPPiBinderNamesHygienic", boxed)] get_pp_pi_binder_names_hygienic(x) = HYGIENIC, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::HYGIENIC.get());
    /// `getPPLetVarTypes`.
    #[lean_obj::lean_export("Lean.getPPLetVarTypes", boxed)] get_pp_let_var_types(x) = LET_VAR_TYPES, get_pp_all(x);
    /// `getPPNumericTypes`.
    #[lean_obj::lean_export("Lean.getPPNumericTypes", boxed)] get_pp_numeric_types(x) = NUMERIC_TYPES, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::NUMERIC_TYPES.get());
    /// `getPPNatLit`.
    #[lean_obj::lean_export("Lean.getPPNatLit", boxed)] get_pp_nat_lit(x) = NAT_LIT, get_pp_numeric_types(x) && !get_pp_all(x);
    /// `getPPCoercions`.
    #[lean_obj::lean_export("Lean.getPPCoercions", boxed)] get_pp_coercions(x) = COERCIONS, !get_pp_all(x);
    /// `getPPCoercionsTypes`.
    #[lean_obj::lean_export("Lean.getPPCoercionsTypes", boxed)] get_pp_coercions_types(x) = TYPES, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::TYPES.get());
    /// `getPPExplicit`.
    #[lean_obj::lean_export("Lean.getPPExplicit", boxed)] get_pp_explicit(x) = EXPLICIT, get_pp_all(x);
    /// `getPPForalls`.
    #[lean_obj::lean_export("Lean.getPPForalls", boxed)] get_pp_foralls(x) = FORALLS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::FORALLS.get());
    /// `getPPNotation`.
    #[lean_obj::lean_export("Lean.getPPNotation", boxed)] get_pp_notation(x) = NOTATION, !get_pp_all(x);
    /// `getPPParens`.
    #[lean_obj::lean_export("Lean.getPPParens", boxed)] get_pp_parens(x) = PARENS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::PARENS.get());
    /// `getPPUnicode`.
    #[lean_obj::lean_export("Lean.getPPUnicode", boxed)] get_pp_unicode(x) = UNICODE, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::UNICODE.get());
    /// `getPPUnicodeFun`.
    #[lean_obj::lean_export("Lean.getPPUnicodeFun", boxed)] get_pp_unicode_fun(x) = FUN, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::FUN.get());
    /// `getPPMatch`.
    #[lean_obj::lean_export("Lean.getPPMatch", boxed)] get_pp_match(x) = R_MATCH, !get_pp_all(x);
    /// `getPPSorrySource`.
    #[lean_obj::lean_export("Lean.getPPSorrySource", boxed)] get_pp_sorry_source(x) = SORRY_SOURCE, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::SORRY_SOURCE.get());
    /// `getPPFieldNotation`.
    #[lean_obj::lean_export("Lean.getPPFieldNotation", boxed)] get_pp_field_notation(x) = FIELD_NOTATION, !get_pp_all(x);
    /// `getPPFieldNotationGeneralized`.
    #[lean_obj::lean_export("Lean.getPPFieldNotationGeneralized", boxed)] get_pp_field_notation_generalized(x) = GENERALIZED, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::GENERALIZED.get());
    /// `getPPStructureInstances`.
    #[lean_obj::lean_export("Lean.getPPStructureInstances", boxed)] get_pp_structure_instances(x) = STRUCTURE_INSTANCES, !get_pp_all(x);
    /// `getPPStructureInstancesFlatten`.
    #[lean_obj::lean_export("Lean.getPPStructureInstancesFlatten", boxed)] get_pp_structure_instances_flatten(x) = FLATTEN, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::FLATTEN.get());
    /// `getPPStructureInstancesDefaults`.
    #[lean_obj::lean_export("Lean.getPPStructureInstancesDefaults", boxed)] get_pp_structure_instances_defaults(x) = DEFAULTS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::DEFAULTS.get());
    /// `getPPStructureInstanceType`.
    #[lean_obj::lean_export("Lean.getPPStructureInstanceType", boxed)] get_pp_structure_instance_type(x) = STRUCTURE_INSTANCE_TYPES, get_pp_all(x);
    /// `getPPTagAppFns`.
    #[lean_obj::lean_export("Lean.getPPTagAppFns", boxed)] get_pp_tag_app_fns(x) = TAG_APP_FNS, get_pp_all(x);
    /// `getPPUniverses`.
    #[lean_obj::lean_export("Lean.getPPUniverses", boxed)] get_pp_universes(x) = UNIVERSES, get_pp_all(x);
    /// `getPPFullNames`.
    #[lean_obj::lean_export("Lean.getPPFullNames", boxed)] get_pp_full_names(x) = FULL_NAMES, get_pp_all(x);
    /// `getPPPrivateNames`.
    #[lean_obj::lean_export("Lean.getPPPrivateNames", boxed)] get_pp_private_names(x) = PRIVATE_NAMES, get_pp_all(x);
    /// `getPPMData`.
    #[lean_obj::lean_export("Lean.getPPMData", boxed)] get_pp_mdata(x) = MDATA, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::MDATA.get());
    /// `getPPInstantiateMVars`.
    #[lean_obj::lean_export("Lean.getPPInstantiateMVars", boxed)] get_pp_instantiate_mvars(x) = INSTANTIATE_M_VARS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::INSTANTIATE_M_VARS.get());
    /// `getPPMVars`.
    #[lean_obj::lean_export("Lean.getPPMVars", boxed)] get_pp_mvars(x) = MVARS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::MVARS.get());
    /// `getPPMVarsAnonymous`.
    #[lean_obj::lean_export("Lean.getPPMVarsAnonymous", boxed)] get_pp_mvars_anonymous(x) = MVARS_ANONYMOUS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::MVARS_ANONYMOUS.get()) && get_pp_mvars(x);
    /// `getPPMVarsLevels`.
    #[lean_obj::lean_export("Lean.getPPMVarsLevels", boxed)] get_pp_mvars_levels(x) = LEVELS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::LEVELS.get()) && get_pp_mvars_anonymous(x);
    /// `getPPMVarsWithType`.
    #[lean_obj::lean_export("Lean.getPPMVarsWithType", boxed)] get_pp_mvars_with_type(x) = MVARS_WITH_TYPE, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::MVARS_WITH_TYPE.get());
    /// `getPPMVarsDelayed`.
    #[lean_obj::lean_export("Lean.getPPMVarsDelayed", boxed)] get_pp_mvars_delayed(x) = DELAYED, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::DELAYED.get()) || get_pp_all(x);
    /// `getPPFVarsAnonymous`.
    #[lean_obj::lean_export("Lean.getPPFVarsAnonymous", boxed)] get_pp_fvars_anonymous(x) = FVARS_ANONYMOUS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::FVARS_ANONYMOUS.get());
    /// `getPPBeta`.
    #[lean_obj::lean_export("Lean.getPPBeta", boxed)] get_pp_beta(x) = BETA, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::BETA.get());
    /// `getPPSafeShadowing`.
    #[lean_obj::lean_export("Lean.getPPSafeShadowing", boxed)] get_pp_safe_shadowing(x) = SAFE_SHADOWING, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::SAFE_SHADOWING.get());
    /// `getPPProofs`.
    #[lean_obj::lean_export("Lean.getPPProofs", boxed)] get_pp_proofs(x) = PROOFS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::PROOFS.get()) || get_pp_all(x);
    /// `getPPProofsWithType`.
    #[lean_obj::lean_export("Lean.getPPProofsWithType", boxed)] get_pp_proofs_with_type(x) = PROOFS_WITH_TYPE, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::PROOFS_WITH_TYPE.get());
    /// `getPPMotivesPi`.
    #[lean_obj::lean_export("Lean.getPPMotivesPi", boxed)] get_pp_motives_pi(x) = PI, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::PI.get());
    /// `getPPMotivesNonConst`.
    #[lean_obj::lean_export("Lean.getPPMotivesNonConst", boxed)] get_pp_motives_non_const(x) = NON_CONST, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::NON_CONST.get());
    /// `getPPMotivesAll`.
    #[lean_obj::lean_export("Lean.getPPMotivesAll", boxed)] get_pp_motives_all(x) = MOTIVES_ALL, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::MOTIVES_ALL.get());
    /// `getPPInstances`.
    #[lean_obj::lean_export("Lean.getPPInstances", boxed)] get_pp_instances(x) = INSTANCES, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::INSTANCES.get());
    /// `getPPInstanceTypes`.
    #[lean_obj::lean_export("Lean.getPPInstanceTypes", boxed)] get_pp_instance_types(x) = INSTANCE_TYPES, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::INSTANCE_TYPES.get());
    /// `getPPDeepTerms`.
    #[lean_obj::lean_export("Lean.getPPDeepTerms", boxed)] get_pp_deep_terms(x) = DEEP_TERMS, dv(crate::lean_globals::lean::pretty_printer::delaborator::options::DEEP_TERMS.get()) || get_pp_all(x);
}

// ---------------------------------------------------------------------------------------------
// The analysis options of `Lean/PrettyPrinter/Delaborator/TopDownAnalyze.lean`

use crate::lean_globals::lean::pretty_printer::delaborator::top_down_analyze as tda;

macro_rules! analyze_getters {
    ($($(#[$doc:meta])* $name:ident = $opt:ident;)*) => {
        $( $(#[$doc])* pub fn $name(x: &Options) -> bool { let o = tda::$opt.get(); b(o, x, dv(o)) } )*
    };
}

analyze_getters! {
    /// `getPPAnalyze`.
    #[lean_obj::lean_export("Lean.getPPAnalyze", boxed)] get_pp_analyze = PP_ANALYZE;
    /// `getPPAnalyzeCheckInstances`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeCheckInstances", boxed)] get_pp_analyze_check_instances = CHECK_INSTANCES;
    /// `getPPAnalyzeTypeAscriptions`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeTypeAscriptions", boxed)] get_pp_analyze_type_ascriptions = TYPE_ASCRIPTIONS;
    /// `getPPAnalyzeTrustSubst`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeTrustSubst", boxed)] get_pp_analyze_trust_subst = TRUST_SUBST;
    /// `getPPAnalyzeTrustOfNat`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeTrustOfNat", boxed)] get_pp_analyze_trust_of_nat = TRUST_OF_NAT;
    /// `getPPAnalyzeTrustOfScientific`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeTrustOfScientific", boxed)] get_pp_analyze_trust_of_scientific = TRUST_OF_SCIENTIFIC;
    /// `getPPAnalyzeTrustId`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeTrustId", boxed)] get_pp_analyze_trust_id = TRUST_ID;
    /// `getPPAnalyzeTrustSubtypeMk`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeTrustSubtypeMk", boxed)] get_pp_analyze_trust_subtype_mk = TRUST_SUBTYPE_MK;
    /// `getPPAnalyzeTrustKnownFOType2TypeHOFuns`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeTrustKnownFOType2TypeHOFuns", boxed)] get_pp_analyze_trust_known_fo_type2_type_ho_funs = TRUST_KNOWN_FO_TYPE2_TYPE_HO_FUNS;
    /// `getPPAnalyzeOmitMax`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeOmitMax", boxed)] get_pp_analyze_omit_max = OMIT_MAX;
    /// `getPPAnalyzeKnowsType`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeKnowsType", boxed)] get_pp_analyze_knows_type = KNOWS_TYPE;
    /// `getPPAnalyzeExplicitHoles`.
    #[lean_obj::lean_export("Lean.getPPAnalyzeExplicitHoles", boxed)] get_pp_analyze_explicit_holes = EXPLICIT_HOLES;
}

fn analysis(x: &Options, last: &str) -> bool {
    use lean_types::init::prelude::NameApi;
    let n = ["pp", "analysis", last]
        .iter()
        .fold(Name::anonymous(), |p, s| {
            Name::str(p, lean_obj::LString::new(s))
        });
    get_bool(x, &n, false)
}

/// `getPPAnalysisSkip`.
#[lean_obj::lean_export("Lean.getPPAnalysisSkip", boxed)]
pub fn get_pp_analysis_skip(x: &Options) -> bool {
    analysis(x, "skip")
}
/// `getPPAnalysisHole`.
#[lean_obj::lean_export("Lean.getPPAnalysisHole", boxed)]
pub fn get_pp_analysis_hole(x: &Options) -> bool {
    analysis(x, "hole")
}
/// `getPPAnalysisNamedArg`.
#[lean_obj::lean_export("Lean.getPPAnalysisNamedArg", boxed)]
pub fn get_pp_analysis_named_arg(x: &Options) -> bool {
    analysis(x, "namedArg")
}
/// `getPPAnalysisLetVarType`.
#[lean_obj::lean_export("Lean.getPPAnalysisLetVarType", boxed)]
pub fn get_pp_analysis_let_var_type(x: &Options) -> bool {
    analysis(x, "letVarType")
}
/// `getPPAnalysisNeedsType`.
#[lean_obj::lean_export("Lean.getPPAnalysisNeedsType", boxed)]
pub fn get_pp_analysis_needs_type(x: &Options) -> bool {
    analysis(x, "needsType")
}
/// `getPPAnalysisBlockImplicit`.
#[lean_obj::lean_export("Lean.getPPAnalysisBlockImplicit", boxed)]
pub fn get_pp_analysis_block_implicit(x: &Options) -> bool {
    analysis(x, "blockImplicit")
}
/// `getPPAnalysisNoDot`.
#[lean_obj::lean_export("Lean.getPPAnalysisNoDot", boxed)]
pub fn get_pp_analysis_no_dot(x: &Options) -> bool {
    analysis(x, "noDot")
}

// Startup code of `Lean/PrettyPrinter/Delaborator/TopDownAnalyze.lean`: the analysis options'
// `register_builtin_option` blocks (each `initFn` registers the option and returns it; `ref :=
// decl_name%`, the option's `Lean.pp.analyze…` constant) and `analyzeFailureId`.

macro_rules! analyze_options {
    ($($(#[$doc:meta])* $init:ident = [$($part:literal),*], $def:literal, $descr:literal;)*) => {$(
        $(#[$doc])*
        pub fn $init() -> Result<LeanOption<lean_obj::Obj>, lean_types::init::system::io_error::Error> {
            crate::data::data::options::register_builtin_bool_option(
                crate::core::rt::names::name(&["pp", "analyze" $(, $part)*]),
                $def,
                $descr,
                crate::core::rt::names::name(&["Lean", "pp", "analyze" $(, $part)*]),
            )
        }
    )*};
}

analyze_options! {
    /// `register_builtin_option pp.analyze : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.4187059859._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze = [], false,
        "(pretty printer analyzer) try to determine annotations sufficient to ensure round-tripping";
    /// `register_builtin_option pp.analyze.checkInstances : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.412378933._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_check_instances = ["checkInstances"], false,
        "(pretty printer analyzer) confirm that instances can be re-synthesized";
    /// `register_builtin_option pp.analyze.typeAscriptions : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.1112195661._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_type_ascriptions = ["typeAscriptions"], true,
        "(pretty printer analyzer) add type ascriptions when deemed necessary";
    /// `register_builtin_option pp.analyze.trustSubst : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.857132795._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_trust_subst = ["trustSubst"], false,
        "(pretty printer analyzer) always 'pretend' applications that can delab to ▸ are 'regular'";
    /// `register_builtin_option pp.analyze.trustOfNat : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.563016277._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_trust_of_nat = ["trustOfNat"], true,
        "(pretty printer analyzer) always 'pretend' `OfNat.ofNat` applications can elab bottom-up";
    /// `register_builtin_option pp.analyze.trustOfScientific : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.671733626._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_trust_of_scientific = ["trustOfScientific"], true,
        "(pretty printer analyzer) always 'pretend' `OfScientific.ofScientific` applications can elab bottom-up";
    /// `register_builtin_option pp.analyze.trustSubtypeMk : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.2484951916._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_trust_subtype_mk = ["trustSubtypeMk"], true,
        "(pretty printer analyzer) assume the implicit arguments of Subtype.mk can be inferred";
    /// `register_builtin_option pp.analyze.trustId : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.2449300229._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_trust_id = ["trustId"], true,
        "(pretty printer analyzer) always assume an implicit `fun x => x` can be inferred";
    /// `register_builtin_option pp.analyze.trustKnownFOType2TypeHOFuns : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.3262915106._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_trust_known_fo_type2_type_ho_funs = ["trustKnownFOType2TypeHOFuns"], true,
        "(pretty printer analyzer) omit higher-order functions whose values seem to be knownType2Type";
    /// `register_builtin_option pp.analyze.omitMax : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.1201310447._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_omit_max = ["omitMax"], true,
        "(pretty printer analyzer) omit universe `max` annotations (these constraints can actually hurt)";
    /// `register_builtin_option pp.analyze.knowsType : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.4125211731._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_knows_type = ["knowsType"], true,
        "(pretty printer analyzer) assume the type of the original expression is known";
    /// `register_builtin_option pp.analyze.explicitHoles : Bool`.
    #[lean_obj::lean_export("_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.3687531986._hygCtx._hyg.4", io, boxed)] init_fn_pp_analyze_explicit_holes = ["explicitHoles"], false,
        "(pretty printer analyzer) use `_` for explicit arguments that can be inferred";
}

/// `builtin_initialize analyzeFailureId : InternalExceptionId ← registerInternalExceptionId
/// `analyzeFailure`: its `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.198108741._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_analyze_failure_id() -> Result<
    lean_types::lean::internal_exception_id::InternalExceptionId,
    lean_types::init::system::io_error::Error,
> {
    crate::env::internal_exception_id::register_internal_exception_id(
        lean_obj::Shared::new(crate::core::rt::names::name(&["analyzeFailure"])).into_inner(),
    )
}

/// `builtin_initialize registerTraceClass `pp.analyze; registerTraceClass `pp.analyze.annotate
/// (inherited := true); registerTraceClass `pp.analyze.tryUnify (inherited := true);
/// registerTraceClass `pp.analyze.error (inherited := true)`
/// (src/Lean/PrettyPrinter/Delaborator/TopDownAnalyze.lean): its `initFn`, each class registered
/// under the initFn's own name (`decl_name%`).
#[lean_obj::lean_export(
    "_private.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.0.Lean.PrettyPrinter.Delaborator.initFn._@.Lean.PrettyPrinter.Delaborator.TopDownAnalyze.1007913277._hygCtx._hyg.2",
    io,
    boxed
)]
pub fn init_fn_pp_analyze_trace_classes() -> Result<(), lean_types::init::system::io_error::Error> {
    let r = crate::core::rt::names::hygienic_private_name(
        &["Lean", "PrettyPrinter", "Delaborator", "TopDownAnalyze"],
        &["Lean", "PrettyPrinter", "Delaborator", "initFn"],
        1007913277,
        2,
    );
    let classes: [(&[&str], bool); 4] = [
        (&["pp", "analyze"], false),
        (&["pp", "analyze", "annotate"], true),
        (&["pp", "analyze", "tryUnify"], true),
        (&["pp", "analyze", "error"], true),
    ];
    for (n, inherited) in classes {
        crate::data::util::trace::register_trace_class(
            lean_obj::Shared::new(crate::core::rt::names::name(n)).into_inner(),
            inherited,
            r.clone(),
        )?;
    }
    Ok(())
}

/// This module's closed constants (spec 016 FR70): compiled Rust, each computed once, on first
/// use, and kept persistent.
pub mod lean_consts {
    use lean_obj::cst::obj;
    lean_obj::import! {
        pap fn p_l_lean_prettyprinter_delaborator_topdownanalyze_instmonadreaderofsubexpranalyzem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_Delaborator_TopDownAnalyze_instMonadReaderOfSubExprAnalyzeM___lam__0___boxed" / 7;
        pap fn p_l_lean_prettyprinter_delaborator_topdownanalyze_instmonadwithreaderofsubexpranalyzem_lam_0_boxed_0() -> lean_obj::closure::Closure = "l_Lean_PrettyPrinter_Delaborator_TopDownAnalyze_instMonadWithReaderOfSubExprAnalyzeM___lam__0___boxed" / 10;
    }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.instMonadReaderOfSubExprAnalyzeM", module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze")] pub c_l_lean_prettyprinter_delaborator_topdownanalyze_instmonadreaderofsubexpranalyzem "Lean.PrettyPrinter.Delaborator.TopDownAnalyze.instMonadReaderOfSubExprAnalyzeM" = {
        obj(p_l_lean_prettyprinter_delaborator_topdownanalyze_instmonadreaderofsubexpranalyzem_lam_0_boxed_0())
    } }
    lean_obj::lean_const! { #[lean_obj::lean_export("Lean.PrettyPrinter.Delaborator.TopDownAnalyze.instMonadWithReaderOfSubExprAnalyzeM", module = "Lean.PrettyPrinter.Delaborator.TopDownAnalyze")] pub c_l_lean_prettyprinter_delaborator_topdownanalyze_instmonadwithreaderofsubexpranalyzem "Lean.PrettyPrinter.Delaborator.TopDownAnalyze.instMonadWithReaderOfSubExprAnalyzeM" = {
        obj(p_l_lean_prettyprinter_delaborator_topdownanalyze_instmonadwithreaderofsubexpranalyzem_lam_0_boxed_0())
    } }
}
