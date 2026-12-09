//! Port of the option readers of Lean v4.36.0's `src/Lean/PrettyPrinter/Delaborator/Options.lean`
//! (Copyright Microsoft Corporation, Apache 2.0) on lean-obj's safe API: `getPPAll` and the other
//! `getPP*` functions the delaborator consults at every step. Names and defaults come from the
//! registered options themselves.

#![forbid(unsafe_code)]

use lean_calls::lean::pretty_printer::delaborator::options as o;
use lean_obj::Nat;
use lean_types::init::prelude::Name;
use lean_types::lean::data::kv_map::DataValueView;
use lean_types::lean::data::options::{Option as LeanOption, OptionApi, Options};
use lean_types::prelude::*;
use lean_types::{Boxed, BoxedApi};

/// `opts.get name defValue` at `Bool`.
pub fn get_bool(opts: &Options, n: &Name, def: bool) -> bool {
    match lean_calls::lean::data::options::find_q(opts, n).get() {
        Some(v) => match v.view() {
            DataValueView::OfBool { v } => v,
            _ => def,
        },
        None => def,
    }
}

/// `opts.get name defValue` at `Nat`.
pub fn get_nat(opts: &Options, n: &Name, def: &Nat) -> Nat {
    match lean_calls::lean::data::options::find_q(opts, n).get() {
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
pub fn get_pp_max_steps(opts: &Options) -> Nat {
    n(o::MAX_STEPS.get(), opts)
}
/// `getPPProofsThreshold`.
pub fn get_pp_proofs_threshold(opts: &Options) -> Nat {
    n(o::PROOFS_THRESHOLD.get(), opts)
}
/// `getPPDeepTermsThreshold`.
pub fn get_pp_deep_terms_threshold(opts: &Options) -> Nat {
    n(o::DEEP_TERMS_THRESHOLD.get(), opts)
}

bool_getters! {
    /// `getPPAll`.
    get_pp_all(x) = PP_ALL, false;
    /// `getPPFunBinderTypes`.
    get_pp_fun_binder_types(x) = FUN_BINDER_TYPES, get_pp_all(x);
    /// `getPPPiBinderTypes`.
    get_pp_pi_binder_types(x) = PI_BINDER_TYPES, dv(o::PI_BINDER_TYPES.get());
    /// `getPPPiBinderNames`.
    get_pp_pi_binder_names(x) = PI_BINDER_NAMES, get_pp_all(x);
    /// `getPPPiBinderNamesHygienic`.
    get_pp_pi_binder_names_hygienic(x) = HYGIENIC, dv(o::HYGIENIC.get());
    /// `getPPLetVarTypes`.
    get_pp_let_var_types(x) = LET_VAR_TYPES, get_pp_all(x);
    /// `getPPNumericTypes`.
    get_pp_numeric_types(x) = NUMERIC_TYPES, dv(o::NUMERIC_TYPES.get());
    /// `getPPNatLit`.
    get_pp_nat_lit(x) = NAT_LIT, get_pp_numeric_types(x) && !get_pp_all(x);
    /// `getPPCoercions`.
    get_pp_coercions(x) = COERCIONS, !get_pp_all(x);
    /// `getPPCoercionsTypes`.
    get_pp_coercions_types(x) = TYPES, dv(o::TYPES.get());
    /// `getPPExplicit`.
    get_pp_explicit(x) = EXPLICIT, get_pp_all(x);
    /// `getPPForalls`.
    get_pp_foralls(x) = FORALLS, dv(o::FORALLS.get());
    /// `getPPNotation`.
    get_pp_notation(x) = NOTATION, !get_pp_all(x);
    /// `getPPParens`.
    get_pp_parens(x) = PARENS, dv(o::PARENS.get());
    /// `getPPUnicode`.
    get_pp_unicode(x) = UNICODE, dv(o::UNICODE.get());
    /// `getPPUnicodeFun`.
    get_pp_unicode_fun(x) = FUN, dv(o::FUN.get());
    /// `getPPMatch`.
    get_pp_match(x) = R_MATCH, !get_pp_all(x);
    /// `getPPSorrySource`.
    get_pp_sorry_source(x) = SORRY_SOURCE, dv(o::SORRY_SOURCE.get());
    /// `getPPFieldNotation`.
    get_pp_field_notation(x) = FIELD_NOTATION, !get_pp_all(x);
    /// `getPPFieldNotationGeneralized`.
    get_pp_field_notation_generalized(x) = GENERALIZED, dv(o::GENERALIZED.get());
    /// `getPPStructureInstances`.
    get_pp_structure_instances(x) = STRUCTURE_INSTANCES, !get_pp_all(x);
    /// `getPPStructureInstancesFlatten`.
    get_pp_structure_instances_flatten(x) = FLATTEN, dv(o::FLATTEN.get());
    /// `getPPStructureInstancesDefaults`.
    get_pp_structure_instances_defaults(x) = DEFAULTS, dv(o::DEFAULTS.get());
    /// `getPPStructureInstanceType`.
    get_pp_structure_instance_type(x) = STRUCTURE_INSTANCE_TYPES, get_pp_all(x);
    /// `getPPTagAppFns`.
    get_pp_tag_app_fns(x) = TAG_APP_FNS, get_pp_all(x);
    /// `getPPUniverses`.
    get_pp_universes(x) = UNIVERSES, get_pp_all(x);
    /// `getPPFullNames`.
    get_pp_full_names(x) = FULL_NAMES, get_pp_all(x);
    /// `getPPPrivateNames`.
    get_pp_private_names(x) = PRIVATE_NAMES, get_pp_all(x);
    /// `getPPMData`.
    get_pp_mdata(x) = MDATA, dv(o::MDATA.get());
    /// `getPPInstantiateMVars`.
    get_pp_instantiate_mvars(x) = INSTANTIATE_M_VARS, dv(o::INSTANTIATE_M_VARS.get());
    /// `getPPMVars`.
    get_pp_mvars(x) = MVARS, dv(o::MVARS.get());
    /// `getPPMVarsAnonymous`.
    get_pp_mvars_anonymous(x) = MVARS_ANONYMOUS, dv(o::MVARS_ANONYMOUS.get()) && get_pp_mvars(x);
    /// `getPPMVarsLevels`.
    get_pp_mvars_levels(x) = LEVELS, dv(o::LEVELS.get()) && get_pp_mvars_anonymous(x);
    /// `getPPMVarsWithType`.
    get_pp_mvars_with_type(x) = MVARS_WITH_TYPE, dv(o::MVARS_WITH_TYPE.get());
    /// `getPPMVarsDelayed`.
    get_pp_mvars_delayed(x) = DELAYED, dv(o::DELAYED.get()) || get_pp_all(x);
    /// `getPPFVarsAnonymous`.
    get_pp_fvars_anonymous(x) = FVARS_ANONYMOUS, dv(o::FVARS_ANONYMOUS.get());
    /// `getPPBeta`.
    get_pp_beta(x) = BETA, dv(o::BETA.get());
    /// `getPPSafeShadowing`.
    get_pp_safe_shadowing(x) = SAFE_SHADOWING, dv(o::SAFE_SHADOWING.get());
    /// `getPPProofs`.
    get_pp_proofs(x) = PROOFS, dv(o::PROOFS.get()) || get_pp_all(x);
    /// `getPPProofsWithType`.
    get_pp_proofs_with_type(x) = PROOFS_WITH_TYPE, dv(o::PROOFS_WITH_TYPE.get());
    /// `getPPMotivesPi`.
    get_pp_motives_pi(x) = PI, dv(o::PI.get());
    /// `getPPMotivesNonConst`.
    get_pp_motives_non_const(x) = NON_CONST, dv(o::NON_CONST.get());
    /// `getPPMotivesAll`.
    get_pp_motives_all(x) = MOTIVES_ALL, dv(o::MOTIVES_ALL.get());
    /// `getPPInstances`.
    get_pp_instances(x) = INSTANCES, dv(o::INSTANCES.get());
    /// `getPPInstanceTypes`.
    get_pp_instance_types(x) = INSTANCE_TYPES, dv(o::INSTANCE_TYPES.get());
    /// `getPPDeepTerms`.
    get_pp_deep_terms(x) = DEEP_TERMS, dv(o::DEEP_TERMS.get()) || get_pp_all(x);
}
