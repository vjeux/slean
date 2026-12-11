//! Port of `TerminationMeasure.structuralArg` from Lean v4.36.0's
//! `src/Lean/Elab/PreDefinition/TerminationMeasure.lean` (Copyright (c) 2024 Lean FRO, LLC,
//! Apache 2.0): the parameter a structural termination measure picks. `TerminationMeasure.elab`
//! and `delab` stay compiled.

use crate::elab::pre_definition::structural::b_rec_on::lambda_telescope;
use crate::elab::pre_definition::util::Res;
use lean_obj::Nat;
use lean_types::lean::elab::pre_definition::termination_measure::{
    TerminationMeasure, TerminationMeasureApi,
};
use lean_types::monad::MetaM;
use lean_types::prelude::*;

const DECL: &str = "PANIC at Lean.Elab.TerminationMeasure.structuralArg Lean.Elab.PreDefinition.TerminationMeasure";

/// `measure.structuralArg`: the index of the parameter the measure's body is.
pub fn structural_arg(m: &mut MetaM<'_>, measure: &TerminationMeasure) -> Res<Nat> {
    if !measure.structural() {
        crate::sym_m::lean_panic(&format!(
            "{DECL}:90:2: assertion violation: measure.structural\n  "
        ));
    }
    lambda_telescope(m, measure.r#fn().clone(), |_, ys, e| {
        match ys.iter().position(|y| lean_calls::lean::expr::eqv(y, &e)) {
            Some(i) => Ok(Nat::from_u64(i as u64)),
            None => {
                crate::sym_m::lean_panic(&format!(
                    "{DECL}:93:8: TerminationMeasure.structuralArg: body not one of the parameters"
                ));
                Err(lean_calls::lean::exception::INST_INHABITED_EXCEPTION
                    .get()
                    .default()
                    .clone())
            }
        }
    })
}

/// `measure.structuralArg`.
pub fn entry_structural_arg(m: &mut MetaM<'_>, measure: TerminationMeasure) -> Res<Nat> {
    structural_arg(m, &measure)
}
