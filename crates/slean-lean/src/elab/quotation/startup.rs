//! Startup code of `Lean.Elab.Quotation` (`src/Lean/Elab/Quotation.lean`) and
//! `Lean.Elab.Quotation.Precheck` (`src/Lean/Elab/Quotation/Precheck.lean`): the five
//! `elab_stx_quot` registrations of `elabQuot` in `termElabAttribute` and Precheck's two
//! `register_builtin_option`s (`precheckAttribute` is compiler-ir's, in `trace_startup`). Ported by
//! kernel perf (the all-Rust finish line's init steps).

use crate::core::rt::names::name;
use lean_obj::closure::Closure;
use lean_obj::{LString, Nat, Obj, Value as _};
use lean_types::init::prelude::{Name, NameApi as _};

type IoResult<T> = Result<T, lean_types::init::system::io_error::Error>;

/// `Lean.Elab.Term.Quotation.elabQuot._@.Lean.Elab.Quotation.<ctx>._hygCtx._hyg.3`: the
/// hygienic name of one `elab_stx_quot` expansion's `elabQuot`.
fn elab_quot_name(ctx: u64) -> Name {
    let s = |p: Name, x: &str| Name::str(p, LString::new(x));
    let n = name(&[
        "Lean",
        "Elab",
        "Term",
        "Quotation",
        "elabQuot",
        "_@",
        "Lean",
        "Elab",
        "Quotation",
    ]);
    let n = Name::num(n, Nat::from_u64(ctx));
    let n = s(s(n, "_hygCtx"), "_hyg");
    Name::num(n, Nat::small(3))
}

lean_obj::import! {
    pap fn elab_quot_term_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_3282600398____hygCtx___hyg_3____boxed" / 9;
    pap fn elab_quot_tactic_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_3453465178____hygCtx___hyg_3____boxed" / 9;
    pap fn elab_quot_tactic_seq_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_2128791227____hygCtx___hyg_3____boxed" / 9;
    pap fn elab_quot_dynamic_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_1964439861____hygCtx___hyg_3____boxed" / 9;
    pap fn elab_quot_command_pap() -> Closure = "l_Lean_Elab_Term_Quotation_elabQuot_00___x40_Lean_Elab_Quotation_360195806____hygCtx___hyg_3____boxed" / 9;
}

/// `@[builtin_term_elab kind] def elabQuot`'s registration: `addBuiltin termElabAttribute kind
/// elabQuot (elabQuot)`.
fn reg_elab_quot(kind: &[&str], ctx: u64, value: Closure) -> IoResult<Obj> {
    crate::env::keyed_decls_attribute::add_builtin(
        crate::lean_globals::lean::elab::term::term_elab_m::TERM_ELAB_ATTRIBUTE.get(),
        name(kind),
        elab_quot_name(ctx),
        value.into_obj(),
    )?;
    Ok(Obj::boxed(0))
}

/// `elab_stx_quot Parser.Term.quot`: its `_regBuiltin` `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.elabQuot._regBuiltin.Lean.Elab.Term.Quotation.elabQuot_1._@.Lean.Elab.Quotation.3282600398._hygCtx._hyg.3",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_reg_elab_quot_term() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Term", "quot"],
        3282600398,
        elab_quot_term_pap(),
    )
}
/// `elab_stx_quot Parser.Tactic.quot`: its `_regBuiltin` `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.elabQuot._regBuiltin.Lean.Elab.Term.Quotation.elabQuot_1._@.Lean.Elab.Quotation.3453465178._hygCtx._hyg.3",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_reg_elab_quot_tactic() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Tactic", "quot"],
        3453465178,
        elab_quot_tactic_pap(),
    )
}
/// `elab_stx_quot Parser.Tactic.quotSeq`: its `_regBuiltin` `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.elabQuot._regBuiltin.Lean.Elab.Term.Quotation.elabQuot_1._@.Lean.Elab.Quotation.2128791227._hygCtx._hyg.3",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_reg_elab_quot_tactic_seq() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Tactic", "quotSeq"],
        2128791227,
        elab_quot_tactic_seq_pap(),
    )
}
/// `elab_stx_quot Parser.Term.dynamicQuot`: its `_regBuiltin` `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.elabQuot._regBuiltin.Lean.Elab.Term.Quotation.elabQuot_1._@.Lean.Elab.Quotation.1964439861._hygCtx._hyg.3",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_reg_elab_quot_dynamic() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Term", "dynamicQuot"],
        1964439861,
        elab_quot_dynamic_pap(),
    )
}
/// `elab_stx_quot Parser.Command.quot`: its `_regBuiltin` `initFn`.
#[lean_obj::lean_export(
    "_private.Lean.Elab.Quotation.0.Lean.Elab.Term.Quotation.elabQuot._regBuiltin.Lean.Elab.Term.Quotation.elabQuot_1._@.Lean.Elab.Quotation.360195806._hygCtx._hyg.3",
    io,
    boxed,
    types(ret = "()")
)]
pub fn init_fn_reg_elab_quot_command() -> IoResult<Obj> {
    reg_elab_quot(
        &["Lean", "Parser", "Command", "quot"],
        360195806,
        elab_quot_command_pap(),
    )
}

// ----- Lean.Elab.Quotation.Precheck -----

crate::builtin_options! {
    namespace "Lean.Elab.Term.Quotation";
    #[lean_obj::lean_export("_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.initFn._@.Lean.Elab.Quotation.Precheck.1586858797._hygCtx._hyg.4", io, boxed)] init_fn_quot_precheck = "quotPrecheck": Bool = true,
        "Enable eager name analysis on notations in order to find unbound identifiers early.\nNote that type-sensitive syntax (\"elaborators\") needs special support for this kind of check, so it might need to be turned off when using such syntax.";
    #[lean_obj::lean_export("_private.Lean.Elab.Quotation.Precheck.0.Lean.Elab.Term.Quotation.initFn._@.Lean.Elab.Quotation.Precheck.1009736623._hygCtx._hyg.4", io, boxed)] init_fn_quot_precheck_allow_section_vars = "quotPrecheck.allowSectionVars": Bool = false,
        "Allow occurrences of section variables in checked quotations, it is useful when declaring local notation.";
}
