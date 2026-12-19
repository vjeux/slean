//! Port of Lean v4.36.0's `src/Lean/Elab/Tactic/Grind/SimprocDSL.lean` and `DSimprocDSL.lean`
//! (Copyright Amazon.com, Inc. or its affiliates, Apache 2.0): the `Sym.simp` simproc,
//! discharger and `Sym.dsimp` dsimproc elaborators, dispatched on the syntax kind through their
//! `KeyedDeclsAttribute`s.
//!
//! Stay Lean's: the attributes' registration (`builtin_initialize`).
//!
//! Safe code over lean-types handles; entries from export!.

use crate::core::rt::core_m::CoreOps;
use crate::core::rt::message::{of_name, of_text};
use crate::m;
use crate::tactic_meta::grind_elab::basic::try_catch_restore;
use crate::tactic_meta::grind_elab::runtime::{Res, core, stx_kind, throw_error_at};
use lean_obj::{Obj, Value};
use lean_types::init::prelude::{Name, Syntax};
use lean_types::lean::exception::Exception;
use lean_types::lean::keyed_decls_attribute::{AttributeEntryApi, KeyedDeclsAttribute};
use lean_types::monad::GrindTacticM;
use lean_types::prelude::*;

/// The first elaborator for `stx`'s kind that accepts it (one throwing the unsupported-syntax
/// exception passes, with the state restored), else the `unsupported ... syntax` error.
fn elab_with_attribute(
    t: &mut GrindTacticM<'_>,
    attr: &KeyedDeclsAttribute<Obj>,
    stx: &Syntax,
    prefix: &str,
) -> Res<Obj> {
    let k: Name = stx_kind(stx);
    let env = core(t).env();
    let elab_fns = crate::env::keyed_decls_attribute::get_entries(attr, env, &k);
    for elab_fn in elab_fns.iter() {
        let f = lean_obj::closure::Closure::from_obj(elab_fn.value().clone());
        let stx2 = stx.clone();
        let r = try_catch_restore(
            t,
            move |t| {
                f.call(t, vec![stx2.into_obj()])
                    .map(Some)
                    .map_err(Exception::from_obj)
            },
            |_, ex| {
                if crate::elab::exception::is_unsupported_syntax_exception(&ex) {
                    Ok(None)
                } else {
                    Err(ex)
                }
            },
        )?;
        if let Some(v) = r {
            return Ok(v);
        }
    }
    throw_error_at(t, stx, m!(of_text(prefix), of_name(&k), "`"))
}

/// `elabSymSimproc stx`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.elabSymSimproc", boxed)]
pub fn elab_sym_simproc(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    let attr =
        crate::lean_globals::lean::elab::tactic::grind::simproc_dsl::SYM_SIMPROC_ELAB_ATTRIBUTE
            .get()
            .clone();
    elab_with_attribute(t, &attr, stx, "unsupported sym_simproc syntax `")
}

/// `elabSymDischarger stx`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.elabSymDischarger", boxed)]
pub fn elab_sym_discharger(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    let attr =
        crate::lean_globals::lean::elab::tactic::grind::simproc_dsl::SYM_DISCHARGER_ELAB_ATTRIBUTE
            .get()
            .clone();
    elab_with_attribute(t, &attr, stx, "unsupported sym_discharger syntax `")
}

/// `elabSymDSimproc stx`.
#[lean_obj::lean_export("Lean.Elab.Tactic.Grind.elabSymDSimproc", boxed)]
pub fn elab_sym_d_simproc(t: &mut GrindTacticM<'_>, stx: Syntax) -> Res<Obj> {
    let stx = &stx;
    let attr =
        crate::lean_globals::lean::elab::tactic::grind::d_simproc_dsl::SYM_D_SIMPROC_ELAB_ATTRIBUTE
            .get()
            .clone();
    elab_with_attribute(t, &attr, stx, "unsupported sym_dsimproc syntax `")
}
