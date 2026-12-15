//! The derived `Inhabited` instances of the PreDefinition modules' structures that the all-Rust
//! link lacked (refscan --calls, Dec 11): `deriving Inhabited` in Lean v4.36.0's
//! src/Lean/Elab/PreDefinition/{PartialFixpoint,Structural,WF}/Eqns.lean and WF/GuessLex.lean
//! (Copyright Lean FRO, LLC, Apache 2.0): each field's `default`, as the compiled closed terms build
//! them.

use lean_obj::{LArray, Nat};
use lean_types::List;
use lean_types::init::prelude::Name;
use lean_types::lean::expr::Expr;
use lean_types::prelude::*;

/// `default : Expr` (`.const `_inhabitedExprDummy []`).
fn expr_default() -> Expr {
    slean_data::lean_globals::lean::expr::INST_INHABITED_EXPR
        .get()
        .default()
        .clone()
}

fn fixed_param_perms_default()
-> lean_types::lean::elab::pre_definition::fixed_params::FixedParamPerms {
    slean_meta::lean_globals::lean::elab::pre_definition::fixed_params::INST_INHABITED_FIXED_PARAM_PERMS
        .get()
        .default()
        .clone()
}

/// `PartialFixpoint.instInhabitedEqnInfo.default`.
pub fn partial_fixpoint_eqn_info_default()
-> lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo {
    use lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::{
        EqnInfo, EqnInfoApi as _,
    };
    slean_version::if_else_ge_4_36!({
        EqnInfo::mk(
            Name::anonymous(),
            List::nil(),
            expr_default(),
            expr_default(),
            LArray::new(),
            Name::anonymous(),
            fixed_param_perms_default(),
            LArray::new(),
            lean_types::Option::none(),
        )
    } else {
        EqnInfo::mk(
            Name::anonymous(),
            List::nil(),
            expr_default(),
            expr_default(),
            LArray::new(),
            Name::anonymous(),
            fixed_param_perms_default(),
            LArray::new(),
        )
    })
}

/// `PartialFixpoint.instInhabitedEqnInfo`.
pub fn partial_fixpoint_inst_inhabited_eqn_info()
-> lean_types::lean::elab::pre_definition::partial_fixpoint::eqns::EqnInfo {
    partial_fixpoint_eqn_info_default()
}

/// `Structural.instInhabitedEqnInfo.default`.
pub fn structural_eqn_info_default()
-> lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo {
    use lean_types::lean::elab::pre_definition::structural::eqns::{EqnInfo, EqnInfoApi as _};
    EqnInfo::mk(
        Name::anonymous(),
        List::nil(),
        expr_default(),
        expr_default(),
        Nat::from_u64(0),
        LArray::new(),
        fixed_param_perms_default(),
    )
}

/// `Structural.instInhabitedEqnInfo`.
pub fn structural_inst_inhabited_eqn_info()
-> lean_types::lean::elab::pre_definition::structural::eqns::EqnInfo {
    structural_eqn_info_default()
}

/// `WF.instInhabitedEqnInfo.default`.
pub fn wf_eqn_info_default() -> lean_types::lean::elab::pre_definition::wf::eqns::EqnInfo {
    use lean_types::lean::elab::pre_definition::wf::eqns::{EqnInfo, EqnInfoApi as _};
    EqnInfo::mk(
        Name::anonymous(),
        List::nil(),
        expr_default(),
        expr_default(),
        LArray::new(),
        Name::anonymous(),
        ARGS_PACKER_DEFAULT.get().clone(),
        fixed_param_perms_default(),
    )
}

/// `WF.instInhabitedEqnInfo`.
pub fn wf_inst_inhabited_eqn_info() -> lean_types::lean::elab::pre_definition::wf::eqns::EqnInfo {
    wf_eqn_info_default()
}

/// `WF.GuessLex.instInhabitedBasicMeasure.default`.
pub fn guess_lex_basic_measure_default()
-> lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure {
    use lean_types::lean::elab::pre_definition::wf::guess_lex::{
        BasicMeasure, BasicMeasureApi as _,
    };
    BasicMeasure::mk(
        crate::lean_globals::lean::elab::pre_definition::termination_measure::INST_INHABITED_TERMINATION_MEASURE
            .get()
            .default()
            .clone(),
        expr_default(),
    )
}

/// `WF.GuessLex.instInhabitedBasicMeasure`.
pub fn guess_lex_inst_inhabited_basic_measure()
-> lean_types::lean::elab::pre_definition::wf::guess_lex::BasicMeasure {
    guess_lex_basic_measure_default()
}

lean_obj::global! {
    pub static ARGS_PACKER_DEFAULT: lean_types::lean::meta::args_packer::basic::ArgsPacker =
        "l_Lean_Meta_instInhabitedArgsPacker_default";
}
